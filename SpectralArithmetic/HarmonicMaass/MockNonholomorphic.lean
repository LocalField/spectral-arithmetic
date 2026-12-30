import SpectralArithmetic.HarmonicMaass.HarmonicMaassForm
import SpectralArithmetic.HarmonicMaass.IncompleteGammaNat

/-! # The non-holomorphic part `F⁻` of a mock modular form, and its convergence

`F⁻` is built from the elementary incomplete Γ (`upperGammaNat`). For a mock modular form of weight `k` whose
shadow has `q`-coefficients `b(n)`,
```
F⁻(τ)  =  ∑_{n≥1} b(n) · Γ(m, 4πny) · q^{-n},      m := 1 − k,   q = e^{2πiτ},   y = Im τ,
```
the non-holomorphic Eichler integral in closed form. (Normalizing powers of `n` are absorbed into
`b` here; `ShadowRecovery.lean` fixes the constant.)

**The coefficients are a parameter.** `b : ℕ+ → ℂ` and the order `m` are arbitrary. The only hypothesis
convergence needs is **polynomial growth of `b`**, `‖b n‖ ≤ C·nᵖ`. For example, the coefficients of `Δ`
(`m = 11`, weight `k = −10`) satisfy it.

**The convergence mechanism** (`summable_mockNonholo`). Each term is a *growing* `q^{-n}`
(`‖q^{-n}‖ = e^{2πny}`) times a *decaying* incomplete Γ, so this is **not** a `q`-power series and
`norm_tsum_qpow_le` does not apply. Instead the term norm is `‖b n‖·Γ(m,4πny)·e^{2πny}`, and the
closed form of Γ gives `Γ(m,4πny)·e^{2πny} = (m-1)!·(∑_{j<m}(4πy)ʲnʲ/j!)·e^{-2πny}` — a *polynomial
in `n`* times `(e^{-2πy})ⁿ`. With `e^{-2πy} < 1` (`y > 0`), summability follows from
`summable_pow_mul_geometric_of_norm_lt_one`. -/

namespace SpectralArithmetic.HarmonicMaass

open Finset Real Complex UpperHalfPlane

noncomputable section

/-- **The `F⁻` summand** for shadow coefficient `b n`, order `m`, at `τ`:
`b(n)·Γ(m, 4πny)·q^{-n}` with `q = e^{2πiτ}`, `y = Im τ`. -/
def mockTerm (b : ℕ+ → ℂ) (m : ℕ) (τ : ℍ) (n : ℕ+) : ℂ :=
  b n * (upperGammaNat m (4 * π * (n : ℝ) * τ.im) : ℂ) *
    Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ)))

/-- **The non-holomorphic Eichler part `F⁻`** = `∑_{n≥1} b(n)·Γ(m,4πny)·q^{-n}`. Converges for
polynomially-bounded `b` (`summable_mockNonholo`); as a `tsum` it is defined unconditionally. -/
def mockNonholo (b : ℕ+ → ℂ) (m : ℕ) (τ : ℍ) : ℂ := ∑' n : ℕ+, mockTerm b m τ n

/-- **The incomplete-Γ decay bound**: `Γ(m,4πny)·e^{2πny} ≤ (m-1)!·(∑_{j<m}(4πy)ʲ/j!)·n^{m-1}·(e^{-2πy})ⁿ`.
The closed form's `e^{-4πny}` beats the `e^{2πny}` from `q^{-n}`, leaving a `polynomial·geometric`. -/
theorem gammaTerm_bound (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy : 0 < y) (n : ℕ+) :
    upperGammaNat m (4 * π * (n : ℝ) * y) * Real.exp (2 * π * (n : ℝ) * y)
      ≤ (Nat.factorial (m - 1) : ℝ) * (∑ j ∈ Finset.range m, (4 * π * y) ^ j / (Nat.factorial j : ℝ))
          * (n : ℝ) ^ (m - 1) * (Real.exp (-(2 * π * y))) ^ (n : ℕ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.one_le
  rw [upperGammaNat]
  have hexp : Real.exp (-(4 * π * (n : ℝ) * y)) * Real.exp (2 * π * (n : ℝ) * y)
      = (Real.exp (-(2 * π * y))) ^ (n : ℕ) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  calc (Nat.factorial (m - 1) : ℝ) * (Real.exp (-(4 * π * (n : ℝ) * y))
          * ∑ j ∈ range m, (4 * π * (n : ℝ) * y) ^ j / (Nat.factorial j : ℝ)) * Real.exp (2 * π * (n : ℝ) * y)
      = (Nat.factorial (m - 1) : ℝ) * (∑ j ∈ range m, (4 * π * (n : ℝ) * y) ^ j / (Nat.factorial j : ℝ))
          * ((Real.exp (-(2 * π * y))) ^ (n : ℕ)) := by rw [← hexp]; ring
    _ ≤ (Nat.factorial (m - 1) : ℝ) * ((n : ℝ) ^ (m - 1) * ∑ j ∈ range m, (4 * π * y) ^ j / (Nat.factorial j : ℝ))
          * (Real.exp (-(2 * π * y))) ^ (n : ℕ) := by
        gcongr (Nat.factorial (m - 1) : ℝ) * ?_ * _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [show (4 * π * (n : ℝ) * y) ^ j = (n : ℝ) ^ j * (4 * π * y) ^ j from by ring, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
    _ = _ := by ring

/-- The `F⁻`-summand norm in real closed form: `‖b(n)·Γ(m,4πny)·q^{-n}‖ = ‖b n‖·Γ(m,4πny)·e^{2πny}`
(the incomplete Γ is positive on `4πny > 0`, and `‖q^{-n}‖ = e^{2πny}`). -/
theorem mockTerm_norm (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : ℍ) (n : ℕ+) :
    ‖mockTerm b m τ n‖
      = ‖b n‖ * upperGammaNat m (4 * π * (n : ℝ) * τ.im) * Real.exp (2 * π * (n : ℝ) * τ.im) := by
  have hy : 0 < τ.im := τ.im_pos
  rw [mockTerm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (upperGammaNat_pos hm (by positivity)).le]
  congr 2
  simp only [neg_re]
  rw [show (2 * (π : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ))
      = (2 * (π : ℂ) * (n : ℂ)) * (Complex.I * (τ : ℂ)) from by ring, Complex.mul_re]
  simp [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]

/-- **`F⁻` converges.** For polynomially bounded shadow coefficients `‖b n‖ ≤ C·nᵖ`, the
Eichler series `∑ₙ b(n)·Γ(m,4πny)·q^{-n}` is summable on `ℍ` (`m ≥ 1`). Bound each term's norm by
`(C·(m-1)!·K)·n^{p+m-1}·(e^{-2πy})ⁿ` (via `gammaTerm_bound`) and compare to the summable
`polynomial·geometric` majorant `summable_pow_mul_geometric_of_norm_lt_one`. -/
theorem summable_mockNonholo (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : ℍ) {C : ℝ} {p : ℕ}
    (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    Summable (mockTerm b m τ) := by
  have hy : 0 < τ.im := τ.im_pos
  have hs_lt : ‖Real.exp (-(2 * π * τ.im))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hmaj : Summable (fun n : ℕ+ =>
      (C * (Nat.factorial (m - 1) : ℝ) * (∑ j ∈ range m, (4 * π * τ.im) ^ j / (Nat.factorial j : ℝ))) *
        ((n : ℝ) ^ (p + m - 1) * (Real.exp (-(2 * π * τ.im))) ^ (n : ℕ))) := by
    have hbase : Summable
        (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (p + m - 1) * (Real.exp (-(2 * π * τ.im))) ^ (n : ℕ)) := by
      exact
        (summable_pow_mul_geometric_of_norm_lt_one (p + m - 1) hs_lt).comp_injective PNat.coe_injective
    exact hbase.mul_left _
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hmaj
  rw [mockTerm_norm b m hm τ n]
  have hCn : (0 : ℝ) ≤ C * (n : ℝ) ^ p := le_trans (norm_nonneg _) (hb n)
  calc ‖b n‖ * upperGammaNat m (4 * π * (n : ℝ) * τ.im) * Real.exp (2 * π * (n : ℝ) * τ.im)
      ≤ (C * (n : ℝ) ^ p) * (upperGammaNat m (4 * π * (n : ℝ) * τ.im) * Real.exp (2 * π * (n : ℝ) * τ.im)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb n)
          (mul_nonneg (upperGammaNat_pos hm (by positivity)).le (Real.exp_pos _).le)
    _ ≤ (C * (n : ℝ) ^ p) * ((Nat.factorial (m - 1) : ℝ) *
          (∑ j ∈ range m, (4 * π * τ.im) ^ j / (Nat.factorial j : ℝ)) * (n : ℝ) ^ (m - 1) *
          (Real.exp (-(2 * π * τ.im))) ^ (n : ℕ)) :=
        mul_le_mul_of_nonneg_left (gammaTerm_bound m hm τ.im hy n) hCn
    _ = _ := by rw [show p + m - 1 = p + (m - 1) from by omega, pow_add]; ring

end

end SpectralArithmetic.HarmonicMaass
