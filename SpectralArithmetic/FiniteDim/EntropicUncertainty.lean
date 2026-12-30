import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Finite

/-! # EntropicUncertainty — `H(|x|²) + H(|Ux|²) ≥ −2 log max|U_kj|`, by Thorin's method at `p = 2`

For a unitary matrix `U` with entries bounded by `m`, and a unit vector `x`, the Shannon entropies of the two
probability vectors `|x|²` and `|Ux|²` satisfy

  `H(|x|²) + H(|Ux|²) ≥ −2 log m`.

For the unitary discrete Fourier transform on `ZMod N`, `m = N^{−1/2}` and the bound is **`log N`**: the finite
(Maassen–Uffink / Dembo–Cover–Thomas) entropic uncertainty principle. Its archimedean counterpart is
Babenko–Beckner / Białynicki-Birula–Mycielski (`log(e/2)` on `ℝ`, Gaussian minimizers); Özaydın–Przebinda
Thm 1.5 is the common statement for `ℝⁿ × B`.

## The proof (Thorin's interpolation, specialised to the derivative at `p = 2`)

No general Riesz–Thorin is needed. One analytic function does it:

  `F(z) = ∑ₖ ∑ⱼ U_kj · sgn(xⱼ)|xⱼ|^{2−z} · sgn(ȳₖ)|yₖ|^{2−z}`,   `y = Ux`.

* On `Re z = 0`: `|F| ≤ ∑ |U_kj| |xⱼ|²|yₖ|² ≤ m` (entrywise bound).
* On `Re z = 1`: `|F| ≤ ‖U a‖₂ ‖b‖₂ = 1` (Cauchy–Schwarz and unitarity).
* Hadamard three-lines (Mathlib): `|F(θ)| ≤ m^{1−θ}` on `[0, 1]`, and `F(1) = ‖y‖² = 1`.
* `F'(1) = −∑ |xⱼ|² log|xⱼ| − ∑ |yₖ|² log|yₖ| = ½ (H(|x|²) + H(|y|²))` (uses `U*y = x`).
* The one-sided slope at `θ = 1` gives `F'(1) ≥ (d/dθ) m^{1−θ}|_{θ=1} = −log m`.

## Also here (§7): finite Riesz–Thorin and Hausdorff–Young

With a free second vector in place of `ȳ`, the same three-lines argument gives, for `1 ≤ p ≤ 2`, the bilinear bound
`|∑ U_kj aⱼ bₖ| ≤ m^{2/p−1}` (`riesz_thorin_bilinear`), then `‖U a‖_q ≤ m^{2/p−1}‖a‖_p` by duality
(`hausdorff_young`), and `‖𝓕 a‖_q ≤ N^{1/q}` for `ZMod.dft` (`hausdorff_young_dft`). Scope: one operator class
(unitaries with entries bounded by `m`) and the endpoints `(1, ∞)`, `(2, 2)`; not Riesz–Thorin for general operators
or measure spaces, and not the sharp (Babenko–Beckner) constant.

## Also here (§8): the bound `log N` is attained

Every normalized subgroup indicator of `ZMod N`, moved by translation, modulation and a phase, gives equality
(`entropic_uncertainty_dft_eq`); so `log N` is the minimum (`isLeast_entropy_sum_dft`). This is the "if" half of
Özaydın–Przebinda Thm 1.5(b) at the finite level; the "only if" half is not proved.
-/

namespace SpectralArithmetic.FiniteDim

open Complex Matrix Filter Topology
open Complex.HadamardThreeLines

/-! ## §1 The phase-power `sgn(a)|a|^{2−z}` -/

/-- `sgn(a) · |a|^{2−z}`, and `0` at `a = 0`. -/
noncomputable def phasePow (a : ℂ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else (a / (‖a‖ : ℂ)) * ((‖a‖ : ℂ) ^ (2 - z))

theorem phasePow_one (a : ℂ) : phasePow a 1 = a := by
  unfold phasePow
  split_ifs with h
  · exact h.symm
  · have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
    field_simp

theorem norm_phasePow_of_ne {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    ‖phasePow a z‖ = ‖a‖ ^ (2 - z.re) := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  unfold phasePow
  rw [if_neg ha, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_self hpos.ne', one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

theorem norm_phasePow_re_zero (a : ℂ) {z : ℂ} (hz : z.re = 0) : ‖phasePow a z‖ = ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [phasePow, ha]
  · rw [norm_phasePow_of_ne ha, hz, sub_zero]
    exact_mod_cast Real.rpow_natCast ‖a‖ 2

theorem norm_phasePow_re_one (a : ℂ) {z : ℂ} (hz : z.re = 1) : ‖phasePow a z‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [phasePow, ha]
  · rw [norm_phasePow_of_ne ha, hz]
    norm_num

/-- On the closed strip, `|phasePow a z| ≤ |a| + |a|²`. -/
theorem norm_phasePow_le (a : ℂ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖phasePow a z‖ ≤ ‖a‖ + ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [phasePow, ha]
  rw [norm_phasePow_of_ne ha]
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rcases le_total ‖a‖ 1 with h1 | h1
  · have : ‖a‖ ^ (2 - z.re) ≤ ‖a‖ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hpos h1 (by linarith)
    rw [Real.rpow_one] at this
    nlinarith [sq_nonneg ‖a‖]
  · have : ‖a‖ ^ (2 - z.re) ≤ ‖a‖ ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.rpow_two] at this
    linarith

theorem hasDerivAt_phasePow (a z : ℂ) :
    HasDerivAt (phasePow a) (-((Real.log ‖a‖ : ℝ) : ℂ) * phasePow a z) z := by
  by_cases ha : a = 0
  · have : phasePow a = fun _ => 0 := by funext w; simp [phasePow, ha]
    rw [this]
    simpa [phasePow, ha] using hasDerivAt_const z (0 : ℂ)
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hc : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlin : HasDerivAt (fun w : ℂ => 2 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 2
  have hpow : HasDerivAt (fun w : ℂ => ((‖a‖ : ℝ) : ℂ) ^ (2 - w))
      (((‖a‖ : ℝ) : ℂ) ^ (2 - z) * Complex.log ((‖a‖ : ℝ) : ℂ) * (-1)) z :=
    hlin.const_cpow (Or.inl hc)
  have hfun : phasePow a = fun w => (a / (‖a‖ : ℂ)) * (((‖a‖ : ℝ) : ℂ) ^ (2 - w)) := by
    funext w
    simp [phasePow, ha]
  rw [hfun]
  convert hpow.const_mul (a / (‖a‖ : ℂ)) using 1
  rw [← Complex.ofReal_log hpos.le]
  ring

theorem differentiable_phasePow (a : ℂ) : Differentiable ℂ (phasePow a) :=
  fun z => (hasDerivAt_phasePow a z).differentiableAt

/-! ## §2 Unitarity in coordinates -/

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `∑ |vᵢ|²` as the Hermitian square `star v ⬝ᵥ v`. -/
theorem star_dotProduct_self_eq (v : n → ℂ) :
    star v ⬝ᵥ v = (((∑ i, ‖v i‖ ^ 2 : ℝ)) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']

/-- A unitary (`U*U = 1`) preserves `∑ |vᵢ|²`. -/
theorem sum_norm_sq_mulVec {U : Matrix n n ℂ} (hU : star U * U = 1) (v : n → ℂ) :
    ∑ k, ‖(U *ᵥ v) k‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU, one_mulVec]
  rw [star_dotProduct_self_eq, star_dotProduct_self_eq] at h
  exact_mod_cast h

theorem star_mulVec_mulVec {U : Matrix n n ℂ} (hU : star U * U = 1) (v : n → ℂ) :
    (star U) *ᵥ (U *ᵥ v) = v := by
  rw [mulVec_mulVec, hU, one_mulVec]

/-! ## §3 The interpolating function -/

/-- Thorin's function for the pair `(x, Ux)` at the `(1,∞) ↔ (2,2)` endpoints. -/
noncomputable def thorinF (U : Matrix n n ℂ) (x : n → ℂ) (z : ℂ) : ℂ :=
  ∑ k, ∑ j, U k j * phasePow (x j) z * phasePow (star ((U *ᵥ x) k)) z

omit [DecidableEq n] in
theorem thorinF_eq (U : Matrix n n ℂ) (x : n → ℂ) (z : ℂ) :
    thorinF U x z = ∑ k, (U *ᵥ fun j => phasePow (x j) z) k * phasePow (star ((U *ᵥ x) k)) z := by
  unfold thorinF
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]

theorem thorinF_one {U : Matrix n n ℂ} (hU : star U * U = 1) {x : n → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) : thorinF U x 1 = 1 := by
  rw [thorinF_eq]
  simp only [phasePow_one]
  have : ∑ k, (U *ᵥ x) k * star ((U *ᵥ x) k) = (((∑ k, ‖(U *ᵥ x) k‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hfun : (U *ᵥ fun j => x j) = U *ᵥ x := rfl
  rw [hfun, this, sum_norm_sq_mulVec hU, hx, Complex.ofReal_one]

omit [DecidableEq n] in
theorem differentiable_thorinF (U : Matrix n n ℂ) (x : n → ℂ) : Differentiable ℂ (thorinF U x) := by
  unfold thorinF
  intro z
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((differentiableAt_const _).mul ((differentiable_phasePow _) z)).mul
    ((differentiable_phasePow _) z)

theorem norm_thorinF_re_zero {U : Matrix n n ℂ} (hU : star U * U = 1) {m : ℝ}
    (hUm : ∀ k j, ‖U k j‖ ≤ m) {x : n → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) {z : ℂ} (hz : z.re = 0) :
    ‖thorinF U x z‖ ≤ m := by
  have hy : ∑ k, ‖(U *ᵥ x) k‖ ^ 2 = 1 := by rw [sum_norm_sq_mulVec hU, hx]
  unfold thorinF
  calc ‖∑ k, ∑ j, U k j * phasePow (x j) z * phasePow (star ((U *ᵥ x) k)) z‖
      ≤ ∑ k, ∑ j, ‖U k j * phasePow (x j) z * phasePow (star ((U *ᵥ x) k)) z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ = ∑ k, ∑ j, ‖U k j‖ * ‖x j‖ ^ 2 * ‖(U *ᵥ x) k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_mul, norm_phasePow_re_zero _ hz, norm_phasePow_re_zero _ hz, norm_star]
    _ ≤ ∑ k, ∑ j, m * ‖x j‖ ^ 2 * ‖(U *ᵥ x) k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
        gcongr
        exact hUm k j
    _ = m * (∑ j, ‖x j‖ ^ 2) * (∑ k, ‖(U *ᵥ x) k‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = m := by rw [hx, hy, mul_one, mul_one]

theorem norm_thorinF_re_one {U : Matrix n n ℂ} (hU : star U * U = 1) {x : n → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) {z : ℂ} (hz : z.re = 1) : ‖thorinF U x z‖ ≤ 1 := by
  set a : n → ℂ := fun j => phasePow (x j) z
  set b : n → ℂ := fun k => phasePow (star ((U *ᵥ x) k)) z
  have ha : ∑ j, ‖a j‖ ^ 2 = 1 := by
    simp only [a, norm_phasePow_re_one _ hz]
    exact hx
  have hb : ∑ k, ‖b k‖ ^ 2 = 1 := by
    simp only [b, norm_phasePow_re_one _ hz, norm_star]
    rw [sum_norm_sq_mulVec hU, hx]
  have hUa : ∑ k, ‖(U *ᵥ a) k‖ ^ 2 = 1 := by rw [sum_norm_sq_mulVec hU, ha]
  rw [thorinF_eq]
  calc ‖∑ k, (U *ᵥ a) k * b k‖ ≤ ∑ k, ‖(U *ᵥ a) k‖ * ‖b k‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
    _ ≤ Real.sqrt (∑ k, ‖(U *ᵥ a) k‖ ^ 2) * Real.sqrt (∑ k, ‖b k‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = 1 := by rw [hUa, hb, Real.sqrt_one, mul_one]

omit [DecidableEq n] in
theorem bddAbove_thorinF (U : Matrix n n ℂ) (x : n → ℂ) :
    BddAbove ((norm ∘ thorinF U x) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ k, ∑ j, ‖U k j‖ * (‖x j‖ + ‖x j‖ ^ 2) *
      (‖(U *ᵥ x) k‖ + ‖(U *ᵥ x) k‖ ^ 2), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz0, hz1⟩ := hz
  simp only [Function.comp_apply, thorinF]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_mul]
  have h1 := norm_phasePow_le (x j) hz0 hz1
  have h2 := norm_phasePow_le (star ((U *ᵥ x) k)) hz0 hz1
  rw [norm_star] at h2
  gcongr

/-! ## §4 The derivative at `z = 1` -/

/-- `−∑ |xⱼ|² log|xⱼ| − ∑ |yₖ|² log|yₖ|`, which is `½ (H(|x|²) + H(|y|²))`. -/
noncomputable def halfEntropySum (U : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  -(∑ j, ‖x j‖ ^ 2 * Real.log ‖x j‖) - ∑ k, ‖(U *ᵥ x) k‖ ^ 2 * Real.log ‖(U *ᵥ x) k‖

theorem hasDerivAt_thorinF_one {U : Matrix n n ℂ} (hU : star U * U = 1) (x : n → ℂ) :
    HasDerivAt (thorinF U x) ((halfEntropySum U x : ℝ) : ℂ) 1 := by
  set y := U *ᵥ x with hydef
  have hd : HasDerivAt (thorinF U x)
      (∑ k, ∑ j, (U k j * (-((Real.log ‖x j‖ : ℝ) : ℂ) * phasePow (x j) 1)
          * phasePow (star (y k)) 1
        + U k j * phasePow (x j) 1
          * (-((Real.log ‖star (y k)‖ : ℝ) : ℂ) * phasePow (star (y k)) 1))) 1 := by
    unfold thorinF
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hasDerivAt_phasePow (x j) 1).const_mul (U k j)).mul (hasDerivAt_phasePow _ 1)
  convert hd using 1
  simp only [phasePow_one, norm_star]
  -- the two pieces, using `U* y = x`
  have hcol : ∀ j, ∑ k, U k j * star (y k) = star (x j) := by
    intro j
    have := congrFun (star_mulVec_mulVec hU x) j
    rw [← hydef] at this
    rw [← this]
    simp [mulVec, dotProduct, star_sum, Matrix.star_apply, mul_comm]
  have hrow : ∀ k, ∑ j, U k j * x j = y k := fun k => rfl
  rw [halfEntropySum]
  push_cast
  have e1 : ∑ k, ∑ j, U k j * (-((Real.log ‖x j‖ : ℝ) : ℂ) * x j) * star (y k)
      = -∑ j, ((‖x j‖ : ℂ) ^ 2 * (Real.log ‖x j‖ : ℂ)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, U k j * (-((Real.log ‖x j‖ : ℝ) : ℂ) * x j) * star (y k)
        = (-((Real.log ‖x j‖ : ℝ) : ℂ) * x j) * ∑ k, U k j * star (y k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, hcol, RCLike.star_def, mul_assoc, Complex.mul_conj']
    ring
  have e2 : ∑ k, ∑ j, U k j * x j * (-((Real.log ‖y k‖ : ℝ) : ℂ) * star (y k))
      = -∑ k, ((‖y k‖ : ℂ) ^ 2 * (Real.log ‖y k‖ : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ j, U k j * x j * (-((Real.log ‖y k‖ : ℝ) : ℂ) * star (y k))
        = (∑ j, U k j * x j) * (-((Real.log ‖y k‖ : ℝ) : ℂ) * star (y k)) := by
      rw [Finset.sum_mul]
    rw [this, hrow, RCLike.star_def]
    have h' : y k * (-((Real.log ‖y k‖ : ℝ) : ℂ) * (starRingEnd ℂ) (y k))
        = -((Real.log ‖y k‖ : ℝ) : ℂ) * (y k * (starRingEnd ℂ) (y k)) := by ring
    rw [h', Complex.mul_conj']
    ring
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2]
  ring

/-! ## §5 The theorem -/

/-- **Entropic uncertainty for a unitary with bounded entries.** If `U*U = 1`, `|U_kj| ≤ m` and
`∑ |xⱼ|² = 1`, then `H(|x|²) + H(|Ux|²) ≥ −2 log m` (Shannon entropies in nats). -/
theorem entropic_uncertainty {U : Matrix n n ℂ} (hU : star U * U = 1) {m : ℝ} (hm : 0 < m)
    (hUm : ∀ k j, ‖U k j‖ ≤ m) {x : n → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    -2 * Real.log m
      ≤ ∑ j, Real.negMulLog (‖x j‖ ^ 2) + ∑ k, Real.negMulLog (‖(U *ᵥ x) k‖ ^ 2) := by
  -- the entropy sum is twice `halfEntropySum`
  have hxe : ∑ j, Real.negMulLog (‖x j‖ ^ 2) = -2 * ∑ j, ‖x j‖ ^ 2 * Real.log ‖x j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.negMulLog, Real.log_pow]
    push_cast
    ring
  have hye : ∑ k, Real.negMulLog (‖(U *ᵥ x) k‖ ^ 2)
      = -2 * ∑ k, ‖(U *ᵥ x) k‖ ^ 2 * Real.log ‖(U *ᵥ x) k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.negMulLog, Real.log_pow]
    push_cast
    ring
  have hH : ∑ j, Real.negMulLog (‖x j‖ ^ 2) + ∑ k, Real.negMulLog (‖(U *ᵥ x) k‖ ^ 2)
      = 2 * halfEntropySum U x := by
    rw [hxe, hye, halfEntropySum]
    ring
  rw [hH]
  -- three lines on `[0,1]`
  set G : ℝ → ℝ := fun θ => (thorinF U x θ).re
  set g : ℝ → ℝ := fun θ => m ^ (1 - θ)
  have hbound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, G θ ≤ g θ := by
    intro θ hθ
    have hmem : ((θ : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
      simpa [verticalClosedStrip] using hθ
    have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' (thorinF U x) hmem
      (differentiable_thorinF U x).diffContOnCl (bddAbove_thorinF U x)
      (fun z hz => norm_thorinF_re_zero hU hUm hx hz)
      (fun z hz => norm_thorinF_re_one hU hx hz)
    simp only [Complex.ofReal_re, Real.one_rpow, mul_one] at h3
    exact (Complex.re_le_norm _).trans h3
  have hG1 : G 1 = 1 := by
    simp only [G, Complex.ofReal_one, thorinF_one hU hx, Complex.one_re]
  have hg1 : g 1 = 1 := by simp [g]
  -- derivatives at 1
  have hGd : HasDerivAt G (halfEntropySum U x) 1 := by
    have := (hasDerivAt_thorinF_one hU x).real_of_complex
    simpa using this
  have hgd : HasDerivAt g (-Real.log m) 1 := by
    have h1 : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    have h2 := (Real.hasStrictDerivAt_const_rpow hm (1 - 1)).hasDerivAt.comp 1 h1
    simpa [g, Function.comp_def] using h2
  -- the slope of `g − G` from the left is `≤ 0`
  have hdiff : HasDerivAt (fun θ => g θ - G θ) (-Real.log m - halfEntropySum U x) 1 :=
    hgd.sub hGd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff
  have hle : -Real.log m - halfEntropySum U x ≤ 0 := by
    refine le_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    rw [slope_def_field, hg1, hG1, sub_self, sub_zero]
    have hnum : 0 ≤ g θ - G θ := sub_nonneg.mpr (hbound θ ⟨hθ.1.le, hθ.2.le⟩)
    exact div_nonpos_of_nonneg_of_nonpos hnum (by linarith [hθ.2])
  linarith

/-! ## §6 The discrete Fourier transform on `ZMod N`: the bound is `log N`

The unitary DFT `U_kj = N^{−1/2} e(−jk/N)` (Mathlib's `ZMod.stdAddChar`) has every entry of modulus
`N^{−1/2}`, so `−2 log m = log N`. Stated against Mathlib's own `ZMod.dft` (`𝓕`, unnormalized):
`H(|x|²) + H(|𝓕x|²/N) ≥ log N` for `∑ |xⱼ|² = 1`. -/

section DFT

variable {N : ℕ} [NeZero N]

/-- The unitary discrete Fourier transform on `ZMod N`. -/
noncomputable def dftUnitary (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun k j => (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(j * k))

theorem dftUnitary_mulVec (x : ZMod N → ℂ) :
    dftUnitary N *ᵥ x = fun k => (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.dft x k := by
  funext k
  simp only [Matrix.mulVec, dotProduct, dftUnitary, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_dftUnitary (k j : ZMod N) : ‖dftUnitary N k j‖ = (Real.sqrt N)⁻¹ := by
  rw [dftUnitary, norm_mul, Complex.norm_real, AddChar.norm_apply, mul_one,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem star_dftUnitary_mul_self : star (dftUnitary N) * dftUnitary N = 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = ((N : ℂ))⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hN.le]
    push_cast
    rfl
  have he : ∀ j j' k : ZMod N,
      star (ZMod.stdAddChar (-(j * k)) : ℂ) * ZMod.stdAddChar (-(j' * k))
        = ZMod.stdAddChar (k * (j - j')) := by
    intro j j' k
    have hstar : star (ZMod.stdAddChar (-(j * k)) : ℂ) = ZMod.stdAddChar (j * k) := by
      have := AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := N)) (-(j * k))
      rw [neg_neg] at this
      rw [this, Complex.star_def]
    rw [hstar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  ext j j'
  simp only [Matrix.mul_apply, Matrix.star_apply, dftUnitary, Matrix.one_apply]
  calc ∑ k, star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(j * k)))
          * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (-(j' * k)))
      = ∑ k, (star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ))
          * (star (ZMod.stdAddChar (-(j * k)) : ℂ) * ZMod.stdAddChar (-(j' * k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul']
        ring
    _ = ((N : ℂ))⁻¹ * ∑ k, (ZMod.stdAddChar (k * (j - j')) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc, he]
    _ = if j = j' then 1 else 0 := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
        by_cases h : j = j'
        · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
          exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N)
        · rw [if_neg (sub_ne_zero.mpr h), if_neg h]
          simp

/-- **The finite entropic uncertainty principle for the DFT** (Maassen–Uffink / Dembo–Cover–Thomas):
for `∑ |xⱼ|² = 1`, `H(|x|²) + H(|𝓕x|²/N) ≥ log N`, with `𝓕 = ZMod.dft` and Shannon entropy in nats. -/
theorem entropic_uncertainty_dft (x : ZMod N → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    Real.log N ≤ ∑ j, Real.negMulLog (‖x j‖ ^ 2)
      + ∑ k, Real.negMulLog (‖ZMod.dft x k‖ ^ 2 / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have h := entropic_uncertainty star_dftUnitary_mul_self hm (fun k j => (norm_dftUnitary k j).le) hx
  have hlog : -2 * Real.log (Real.sqrt N)⁻¹ = Real.log N := by
    rw [Real.log_inv, Real.log_sqrt hN.le]
    ring
  have hterm : ∀ k, ‖(dftUnitary N *ᵥ x) k‖ ^ 2 = ‖ZMod.dft x k‖ ^ 2 / N := by
    intro k
    rw [dftUnitary_mulVec, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hN.le]
    ring
  rw [hlog] at h
  simpa only [hterm] using h

end DFT

/-! ## §7 Finite Riesz–Thorin and finite Hausdorff–Young

The same three-lines argument with a free second vector `w` in place of `star (U x)` interpolates between
`‖U‖_{1→∞} ≤ m` (entrywise bound) and `‖U‖_{2→2} = 1` (unitarity). For `1 ≤ p ≤ 2` it gives the bilinear bound
`|∑ₖ ∑ⱼ U_kj aⱼ bₖ| ≤ m^{2/p − 1}` for `‖a‖_p = ‖b‖_p = 1` (Riesz–Thorin at the pair `(p, p')`), and by duality
`‖U a‖_q ≤ m^{2/p − 1}` for `1 < p ≤ 2`, `1/p + 1/q = 1` (Hausdorff–Young). For the DFT on `ZMod N`,
`‖𝓕 a‖_q ≤ N^{1/q}` for `‖a‖_p = 1`. This is Riesz–Thorin for one operator class (unitaries with bounded
entries, endpoints `(1,∞)` and `(2,2)`), not the general theorem for arbitrary operators and exponent pairs. -/

section RieszThorin

/-- Thorin's function with a free second vector. -/
noncomputable def thorinG (U : Matrix n n ℂ) (x w : n → ℂ) (z : ℂ) : ℂ :=
  ∑ k, ∑ j, U k j * phasePow (x j) z * phasePow (w k) z

omit [DecidableEq n] in
theorem thorinG_eq (U : Matrix n n ℂ) (x w : n → ℂ) (z : ℂ) :
    thorinG U x w z = ∑ k, (U *ᵥ fun j => phasePow (x j) z) k * phasePow (w k) z := by
  unfold thorinG
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]

omit [DecidableEq n] in
theorem differentiable_thorinG (U : Matrix n n ℂ) (x w : n → ℂ) :
    Differentiable ℂ (thorinG U x w) := by
  unfold thorinG
  intro z
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((differentiableAt_const _).mul ((differentiable_phasePow _) z)).mul
    ((differentiable_phasePow _) z)

omit [DecidableEq n] in
theorem norm_thorinG_re_zero {U : Matrix n n ℂ} {m : ℝ} (hUm : ∀ k j, ‖U k j‖ ≤ m) {x w : n → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) (hw : ∑ k, ‖w k‖ ^ 2 = 1) {z : ℂ} (hz : z.re = 0) :
    ‖thorinG U x w z‖ ≤ m := by
  unfold thorinG
  calc ‖∑ k, ∑ j, U k j * phasePow (x j) z * phasePow (w k) z‖
      ≤ ∑ k, ∑ j, ‖U k j * phasePow (x j) z * phasePow (w k) z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ = ∑ k, ∑ j, ‖U k j‖ * ‖x j‖ ^ 2 * ‖w k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_mul, norm_phasePow_re_zero _ hz, norm_phasePow_re_zero _ hz]
    _ ≤ ∑ k, ∑ j, m * ‖x j‖ ^ 2 * ‖w k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
        gcongr
        exact hUm k j
    _ = m * (∑ j, ‖x j‖ ^ 2) * (∑ k, ‖w k‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = m := by rw [hx, hw, mul_one, mul_one]

theorem norm_thorinG_re_one {U : Matrix n n ℂ} (hU : star U * U = 1) {x w : n → ℂ}
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) (hw : ∑ k, ‖w k‖ ^ 2 = 1) {z : ℂ} (hz : z.re = 1) :
    ‖thorinG U x w z‖ ≤ 1 := by
  set a : n → ℂ := fun j => phasePow (x j) z
  set b : n → ℂ := fun k => phasePow (w k) z
  have ha : ∑ j, ‖a j‖ ^ 2 = 1 := by
    simp only [a, norm_phasePow_re_one _ hz]
    exact hx
  have hb : ∑ k, ‖b k‖ ^ 2 = 1 := by
    simp only [b, norm_phasePow_re_one _ hz]
    exact hw
  have hUa : ∑ k, ‖(U *ᵥ a) k‖ ^ 2 = 1 := by rw [sum_norm_sq_mulVec hU, ha]
  rw [thorinG_eq]
  calc ‖∑ k, (U *ᵥ a) k * b k‖ ≤ ∑ k, ‖(U *ᵥ a) k‖ * ‖b k‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
    _ ≤ Real.sqrt (∑ k, ‖(U *ᵥ a) k‖ ^ 2) * Real.sqrt (∑ k, ‖b k‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = 1 := by rw [hUa, hb, Real.sqrt_one, mul_one]

omit [DecidableEq n] in
theorem bddAbove_thorinG (U : Matrix n n ℂ) (x w : n → ℂ) :
    BddAbove ((norm ∘ thorinG U x w) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ k, ∑ j, ‖U k j‖ * (‖x j‖ + ‖x j‖ ^ 2) * (‖w k‖ + ‖w k‖ ^ 2), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz0, hz1⟩ := hz
  simp only [Function.comp_apply, thorinG]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_mul]
  have h1 := norm_phasePow_le (x j) hz0 hz1
  have h2 := norm_phasePow_le (w k) hz0 hz1
  gcongr

/-- Three lines for `thorinG`: `|G(θ)| ≤ m^{1−θ}` for `θ ∈ [0, 1]`. -/
theorem norm_thorinG_le {U : Matrix n n ℂ} (hU : star U * U = 1) {m : ℝ}
    (hUm : ∀ k j, ‖U k j‖ ≤ m) {x w : n → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) (hw : ∑ k, ‖w k‖ ^ 2 = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : ‖thorinG U x w θ‖ ≤ m ^ (1 - θ) := by
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have hmem : ((θ : ℝ) : ℂ) ∈ verticalClosedStrip 0 1 := by
    simpa [verticalClosedStrip] using hθ
  have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' (thorinG U x w) hmem
    (differentiable_thorinG U x w).diffContOnCl (bddAbove_thorinG U x w)
    (fun z hz => norm_thorinG_re_zero hUm hx hw hz)
    (fun z hz => norm_thorinG_re_one hU hx hw hz)
  simpa only [Complex.ofReal_re, Real.one_rpow, mul_one] using h3

/-- `sgn(aⱼ)|aⱼ|^{p/2}`: the `ℓ²`-unit vector whose phase-power at `θ = 2 − 2/p` is `a`. -/
noncomputable def rootVec (p : ℝ) (a : n → ℂ) (j : n) : ℂ :=
  if a j = 0 then 0 else (a j / (‖a j‖ : ℂ)) * ((‖a j‖ ^ (p / 2) : ℝ) : ℂ)

omit [Fintype n] [DecidableEq n] in
theorem norm_rootVec {p : ℝ} (hp : 0 < p) (a : n → ℂ) (j : n) :
    ‖rootVec p a j‖ = ‖a j‖ ^ (p / 2) := by
  unfold rootVec
  split_ifs with h
  · rw [h, norm_zero, Real.zero_rpow (div_pos hp two_pos).ne']
  · have hpos : 0 < ‖a j‖ := norm_pos_iff.mpr h
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne',
      one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]

omit [DecidableEq n] in
theorem sum_norm_sq_rootVec {p : ℝ} (hp : 0 < p) (a : n → ℂ) :
    ∑ j, ‖rootVec p a j‖ ^ 2 = ∑ j, ‖a j‖ ^ p := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_rootVec hp a j, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
theorem phasePow_rootVec {p : ℝ} (hp : 0 < p) (a : n → ℂ) (j : n) :
    phasePow (rootVec p a j) ((2 - 2 / p : ℝ) : ℂ) = a j := by
  by_cases h : a j = 0
  · simp [rootVec, phasePow, h]
  have hpos : 0 < ‖a j‖ := norm_pos_iff.mpr h
  have hr : rootVec p a j ≠ 0 := by
    rw [← norm_pos_iff, norm_rootVec hp a j]
    exact Real.rpow_pos_of_pos hpos _
  have hexp : (2 : ℂ) - ((2 - 2 / p : ℝ) : ℂ) = ((2 / p : ℝ) : ℂ) := by
    push_cast
    ring
  have hc : ((‖a j‖ ^ (p / 2) : ℝ) : ℂ) ^ ((2 / p : ℝ) : ℂ) = ((‖a j‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  have hc0 : ((‖a j‖ ^ (p / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).ne'
  have hn0 : ((‖a j‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold phasePow
  rw [if_neg hr, norm_rootVec hp a j, hexp, hc]
  unfold rootVec
  rw [if_neg h]
  field_simp

/-- **Finite Riesz–Thorin, bilinear form**, for a unitary with entries bounded by `m` (interpolating
`‖U‖_{1→∞} ≤ m` and `‖U‖_{2→2} = 1`): for `1 ≤ p ≤ 2` and `∑ |aⱼ|^p = ∑ |bₖ|^p = 1`,
`|∑ₖ ∑ⱼ U_kj aⱼ bₖ| ≤ m^{2/p − 1}`. -/
theorem riesz_thorin_bilinear {U : Matrix n n ℂ} (hU : star U * U = 1) {m : ℝ}
    (hUm : ∀ k j, ‖U k j‖ ≤ m) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {a b : n → ℂ}
    (ha : ∑ j, ‖a j‖ ^ p = 1) (hb : ∑ k, ‖b k‖ ^ p = 1) :
    ‖∑ k, ∑ j, U k j * a j * b k‖ ≤ m ^ (2 / p - 1) := by
  have hp : 0 < p := by linarith
  have hθ0 : 0 ≤ 2 - 2 / p := by
    rw [sub_nonneg, div_le_iff₀ hp]
    linarith
  have hθ1 : 2 - 2 / p ≤ 1 := by
    rw [sub_le_comm, le_div_iff₀ hp]
    linarith
  have h := norm_thorinG_le hU hUm (x := rootVec p a) (w := rootVec p b)
    (by rw [sum_norm_sq_rootVec hp, ha]) (by rw [sum_norm_sq_rootVec hp, hb]) hθ0 hθ1
  have hG : thorinG U (rootVec p a) (rootVec p b) ((2 - 2 / p : ℝ) : ℂ)
      = ∑ k, ∑ j, U k j * a j * b k := by
    unfold thorinG
    simp only [phasePow_rootVec hp]
  rw [hG, show 1 - (2 - 2 / p) = 2 / p - 1 by ring] at h
  exact h

/-- `sgn(c̄)|c|^{q−1}`, so that `c · dualCoord q c = |c|^q`. -/
noncomputable def dualCoord (q : ℝ) (c : ℂ) : ℂ :=
  if c = 0 then 0 else (star c / (‖c‖ : ℂ)) * ((‖c‖ ^ (q - 1) : ℝ) : ℂ)

theorem mul_dualCoord {q : ℝ} (hq : 0 < q) (c : ℂ) : c * dualCoord q c = ((‖c‖ ^ q : ℝ) : ℂ) := by
  unfold dualCoord
  split_ifs with h
  · rw [h, mul_zero, norm_zero, Real.zero_rpow hq.ne', Complex.ofReal_zero]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr h
    have hn : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hsub : ‖c‖ ^ (q - 1) = ‖c‖ ^ q / ‖c‖ := Real.rpow_sub_one hpos.ne' q
    have hcc : c * star c = ((‖c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', sq]
    calc c * (star c / ((‖c‖ : ℝ) : ℂ) * ((‖c‖ ^ (q - 1) : ℝ) : ℂ))
        = (c * star c) / (((‖c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ)) * ((‖c‖ ^ q : ℝ) : ℂ) := by
          rw [hsub, Complex.ofReal_div]
          ring
      _ = ((‖c‖ ^ q : ℝ) : ℂ) := by
          rw [hcc, div_self (mul_ne_zero hn hn), one_mul]

theorem norm_dualCoord_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : (q - 1) * p = q) (c : ℂ) :
    ‖dualCoord q c‖ ^ p = ‖c‖ ^ q := by
  unfold dualCoord
  split_ifs with h
  · rw [h, norm_zero, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr h
    rw [norm_mul, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le, hqp]

/-- Conjugate exponents: `1 < p` and `1/p + 1/q = 1` give `0 < q`, `(q − 1) p = q`, `1/q = 1 − 1/p`. -/
theorem conj_exponent_facts {p q : ℝ} (hp1 : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    0 < q ∧ (q - 1) * p = q ∧ 1 / q = 1 - 1 / p := by
  have hp : 0 < p := by linarith
  have hq' : 1 / q = 1 - 1 / p := by linarith
  have hq : 0 < q := by
    have h2 : 0 < 1 - 1 / p := by
      rw [sub_pos, div_lt_one hp]
      exact hp1
    rw [← hq'] at h2
    exact one_div_pos.mp h2
  refine ⟨hq, ?_, hq'⟩
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  have key : (q - 1) * p - q = p * q * (1 - (1 / p + 1 / q)) := by
    field_simp
    ring
  rw [hpq, sub_self, mul_zero, sub_eq_zero] at key
  exact key

/-- **Finite Hausdorff–Young** for a unitary with entries bounded by `m`: for `1 < p ≤ 2`,
`1/p + 1/q = 1` and `∑ |aⱼ|^p = 1`, `(∑ₖ |(U a)ₖ|^q)^{1/q} ≤ m^{2/p − 1}`. -/
theorem hausdorff_young {U : Matrix n n ℂ} (hU : star U * U = 1) {m : ℝ} (hm : 0 ≤ m)
    (hUm : ∀ k j, ‖U k j‖ ≤ m) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : 1 / p + 1 / q = 1)
    {a : n → ℂ} (ha : ∑ j, ‖a j‖ ^ p = 1) :
    (∑ k, ‖(U *ᵥ a) k‖ ^ q) ^ (1 / q) ≤ m ^ (2 / p - 1) := by
  have hp : 0 < p := by linarith
  obtain ⟨hq, hqp, hq'⟩ := conj_exponent_facts hp1 hpq
  set y := U *ᵥ a with hy
  set T := ∑ k, ‖y k‖ ^ q with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases hT0.eq_or_lt with hT0 | hTpos
  · rw [← hT0, Real.zero_rpow (one_div_pos.mpr hq).ne']
    exact Real.rpow_nonneg hm _
  -- the dual vector `b = T^{−1/p} · sgn(ȳ)|y|^{q−1}`
  set c : ℝ := T ^ (1 / p) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hTpos _
  set b : n → ℂ := fun k => ((c⁻¹ : ℝ) : ℂ) * dualCoord q (y k) with hb
  have hbp : ∑ k, ‖b k‖ ^ p = 1 := by
    have hk : ∀ k, ‖b k‖ ^ p = T⁻¹ * ‖y k‖ ^ q := by
      intro k
      simp only [hb]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le),
        Real.mul_rpow (inv_nonneg.mpr hcpos.le) (norm_nonneg _), norm_dualCoord_rpow hp hq hqp,
        Real.inv_rpow hcpos.le, hc, ← Real.rpow_mul hTpos.le, one_div_mul_cancel hp.ne',
        Real.rpow_one]
    rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, ← hT, inv_mul_cancel₀ hTpos.ne']
  have hval : ∑ k, ∑ j, U k j * a j * b k = ((T ^ (1 / q) : ℝ) : ℂ) := by
    have h1 : ∑ k, ∑ j, U k j * a j * b k = ∑ k, y k * b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      rfl
    have h2 : ∀ k, y k * b k = ((c⁻¹ : ℝ) : ℂ) * ((‖y k‖ ^ q : ℝ) : ℂ) := by
      intro k
      simp only [hb]
      rw [mul_left_comm, mul_dualCoord hq]
    rw [h1, Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum, ← Complex.ofReal_sum, ← hT,
      ← Complex.ofReal_mul]
    congr 1
    rw [hc, ← Real.rpow_neg hTpos.le, ← Real.rpow_add_one hTpos.ne', hq']
    congr 1
    ring
  have hbil := riesz_thorin_bilinear hU hUm hp1.le hp2 ha hbp
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _)] at hbil
  exact hbil

end RieszThorin

section DFTHausdorffYoung

variable {N : ℕ} [NeZero N]

/-- **Finite Hausdorff–Young for the DFT on `ZMod N`** (counting measure on both sides): for `1 < p ≤ 2`,
`1/p + 1/q = 1` and `∑ |aⱼ|^p = 1`, `(∑ₖ |𝓕 a k|^q)^{1/q} ≤ N^{1/q}`, with `𝓕 = ZMod.dft`. At `p = 2` this is
Plancherel's `‖𝓕 a‖₂ = √N`; as `p → 1` it tends to `‖𝓕 a‖_∞ ≤ ‖a‖₁`. -/
theorem hausdorff_young_dft {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hpq : 1 / p + 1 / q = 1)
    {a : ZMod N → ℂ} (ha : ∑ j, ‖a j‖ ^ p = 1) :
    (∑ k, ‖ZMod.dft a k‖ ^ q) ^ (1 / q) ≤ (N : ℝ) ^ (1 / q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨hq, -, hq'⟩ := conj_exponent_facts hp1 hpq
  have hs0 : 0 ≤ (Real.sqrt N)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h := hausdorff_young star_dftUnitary_mul_self hs0 (fun k j => (norm_dftUnitary k j).le)
    hp1 hp2 hpq ha
  have hs : (Real.sqrt N)⁻¹ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hN.le]
  have hterm : ∀ k, ‖(dftUnitary N *ᵥ a) k‖ ^ q = (Real.sqrt N)⁻¹ ^ q * ‖ZMod.dft a k‖ ^ q := by
    intro k
    rw [dftUnitary_mulVec, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0,
      Real.mul_rpow hs0 (norm_nonneg _)]
  have hS : 0 ≤ ∑ k, ‖ZMod.dft a k‖ ^ q :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
  have hL : (∑ k, ‖(dftUnitary N *ᵥ a) k‖ ^ q) ^ (1 / q)
      = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∑ k, ‖ZMod.dft a k‖ ^ q) ^ (1 / q) := by
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum,
      Real.mul_rpow (Real.rpow_nonneg hs0 _) hS, ← Real.rpow_mul hs0, mul_one_div_cancel hq.ne',
      Real.rpow_one, hs]
  rw [hL, hs, ← Real.rpow_mul hN.le] at h
  have hpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN _
  have h' : (∑ k, ‖ZMod.dft a k‖ ^ q) ^ (1 / q)
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) * (2 / p - 1)) / (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact h
  rw [← Real.rpow_sub hN] at h'
  convert h' using 2
  rw [hq']
  ring

end DFTHausdorffYoung

/-! ## §8 The bound is attained: subgroup indicators (Özaydın–Przebinda Thm 1.5(b), the "if" half, on `ZMod N`)

For a subgroup `H ≤ ZMod N`, a phase `|ω| = 1` and `a, b ∈ ZMod N`, the vector
`x(j) = ω · e(aj/N) · 1_{b+H}(j) / √|H|` (a normalized subgroup indicator moved by the Heisenberg group:
translation by `b`, modulation by `a`, phase `ω`) gives **equality** `H(|x|²) + H(|𝓕x|²/N) = log N`.
So `log N` in `entropic_uncertainty_dft` is the minimum (`isLeast_entropy_sum_dft`).

The proof needs no count of `H^⊥`: `|x|²` takes only the values `0` and `1/|H|`, `|𝓕x|²/N` only `0` and `|H|/N`
(character orthogonality on `H`), both sum to `1` (Plancherel), and a probability vector with values in `{0, c}`
has entropy `−log c`. The "only if" half (these are the only minimizers) is not proved here. -/

section Sharpness

/-- A probability vector taking only the values `0` and `c` has Shannon entropy `−log c`. -/
theorem sum_negMulLog_of_two_valued {ι : Type*} [Fintype ι] {p : ι → ℝ} {c : ℝ}
    (hp : ∀ i, p i = 0 ∨ p i = c) (hsum : ∑ i, p i = 1) :
    ∑ i, Real.negMulLog (p i) = -Real.log c := by
  have h : ∀ i, Real.negMulLog (p i) = -Real.log c * p i := by
    intro i
    rcases hp i with h | h
    · rw [h, Real.negMulLog_zero, mul_zero]
    · rw [h, Real.negMulLog]
      ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hsum, mul_one]

variable {N : ℕ} [NeZero N]

open Classical

/-- `ω · e(aj/N) · 1_{b+H}(j) / √|H|`: a normalized subgroup indicator moved by the Heisenberg group. -/
noncomputable def heisIndicator (H : AddSubgroup (ZMod N)) (ω : ℂ) (a b : ZMod N) (j : ZMod N) : ℂ :=
  if j - b ∈ H then ω * ZMod.stdAddChar (a * j) * (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) else 0

/-- A sum over the coset `b + H` as a sum over `H`. -/
theorem sum_coset {M : Type*} [AddCommMonoid M] (H : AddSubgroup (ZMod N)) (b : ZMod N)
    (f : ZMod N → M) :
    ∑ j, (if j - b ∈ H then f j else 0) = ∑ h : H, f ((h : ZMod N) + b) := by
  rw [← Fintype.sum_equiv (Equiv.addRight b) (fun j => if j ∈ H then f (j + b) else 0) _
    (fun j => by simp)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) _

/-- Character orthogonality on a subgroup: `∑_{h ∈ H} e(hc/N)` is `0` or `|H|`. -/
theorem sum_subgroup_stdAddChar (H : AddSubgroup (ZMod N)) (c : ZMod N) :
    (∑ h : H, (ZMod.stdAddChar ((h : ZMod N) * c) : ℂ)) = 0 ∨
      (∑ h : H, (ZMod.stdAddChar ((h : ZMod N) * c) : ℂ)) = (Nat.card H : ℂ) := by
  classical
  let ψ : AddChar H ℂ :=
    (ZMod.stdAddChar (N := N)).compAddMonoidHom ((AddMonoidHom.mulRight c).comp H.subtype)
  have hψ : ∀ h : H, ψ h = ZMod.stdAddChar ((h : ZMod N) * c) := fun h => rfl
  have hsum := AddChar.sum_eq_ite ψ
  simp only [hψ] at hsum
  rw [hsum]
  split_ifs
  · right
    simp [Nat.card_eq_fintype_card]
  · left
    rfl

theorem dft_heisIndicator (H : AddSubgroup (ZMod N)) (ω : ℂ) (a b k : ZMod N) :
    ZMod.dft (heisIndicator H ω a b) k
      = ω * (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (b * (a - k))
        * ∑ h : H, (ZMod.stdAddChar ((h : ZMod N) * (a - k)) : ℂ) := by
  classical
  rw [ZMod.dft_apply]
  simp only [heisIndicator, smul_eq_mul, mul_ite, mul_zero]
  rw [sum_coset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e1 : (ZMod.stdAddChar (-(((h : ZMod N) + b) * k)) : ℂ) * ZMod.stdAddChar (a * ((h : ZMod N) + b))
      = ZMod.stdAddChar (b * (a - k)) * ZMod.stdAddChar ((h : ZMod N) * (a - k)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (ZMod.stdAddChar (-(((h : ZMod N) + b) * k)) : ℂ)
        * (ω * ZMod.stdAddChar (a * ((h : ZMod N) + b)) * (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ))
      = ω * (((Real.sqrt (Nat.card H))⁻¹ : ℝ) : ℂ)
          * ((ZMod.stdAddChar (-(((h : ZMod N) + b) * k)) : ℂ)
            * ZMod.stdAddChar (a * ((h : ZMod N) + b))) := by ring
    _ = _ := by rw [e1]; ring

theorem card_subgroup_pos (H : AddSubgroup (ZMod N)) : (0 : ℝ) < Nat.card H := by
  haveI : Nonempty H := ⟨0⟩
  exact_mod_cast Nat.card_pos

theorem norm_sq_heisIndicator (H : AddSubgroup (ZMod N)) {ω : ℂ} (hω : ‖ω‖ = 1) (a b j : ZMod N) :
    ‖heisIndicator H ω a b j‖ ^ 2 = if j - b ∈ H then ((Nat.card H : ℝ))⁻¹ else 0 := by
  classical
  have hd := card_subgroup_pos H
  unfold heisIndicator
  split_ifs with h
  · rw [norm_mul, norm_mul, hω, AddChar.norm_apply, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), one_mul, one_mul, inv_pow,
      Real.sq_sqrt hd.le]
  · simp

theorem sum_norm_sq_heisIndicator (H : AddSubgroup (ZMod N)) {ω : ℂ} (hω : ‖ω‖ = 1) (a b : ZMod N) :
    ∑ j, ‖heisIndicator H ω a b j‖ ^ 2 = 1 := by
  classical
  have hd := card_subgroup_pos H
  simp only [norm_sq_heisIndicator H hω]
  rw [sum_coset H b (fun _ => ((Nat.card H : ℝ))⁻¹), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ hd.ne'

theorem norm_sq_dft_heisIndicator (H : AddSubgroup (ZMod N)) {ω : ℂ} (hω : ‖ω‖ = 1) (a b k : ZMod N) :
    ‖ZMod.dft (heisIndicator H ω a b) k‖ ^ 2 = 0 ∨
      ‖ZMod.dft (heisIndicator H ω a b) k‖ ^ 2 = Nat.card H := by
  have hd := card_subgroup_pos H
  rw [dft_heisIndicator, norm_mul, norm_mul, norm_mul, hω, AddChar.norm_apply, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), one_mul, mul_one]
  rcases sum_subgroup_stdAddChar H (a - k) with h | h
  · left
    rw [h, norm_zero, mul_zero]
    ring
  · right
    rw [h, Complex.norm_natCast, mul_pow, inv_pow, Real.sq_sqrt hd.le]
    field_simp

/-- **Equality in the finite entropic uncertainty principle.** For a subgroup `H ≤ ZMod N`, `|ω| = 1` and
`a, b ∈ ZMod N`, the moved normalized indicator `x = ω · e(a·/N) · 1_{b+H} / √|H|` attains
`H(|x|²) + H(|𝓕x|²/N) = log N`. -/
theorem entropic_uncertainty_dft_eq (H : AddSubgroup (ZMod N)) {ω : ℂ} (hω : ‖ω‖ = 1) (a b : ZMod N) :
    ∑ j, Real.negMulLog (‖heisIndicator H ω a b j‖ ^ 2)
      + ∑ k, Real.negMulLog (‖ZMod.dft (heisIndicator H ω a b) k‖ ^ 2 / N) = Real.log N := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hd := card_subgroup_pos H
  set x := heisIndicator H ω a b with hxdef
  -- the first distribution: values `0` and `1/|H|`
  have h1 : ∑ j, Real.negMulLog (‖x j‖ ^ 2) = -Real.log ((Nat.card H : ℝ))⁻¹ := by
    refine sum_negMulLog_of_two_valued (fun j => ?_) (sum_norm_sq_heisIndicator H hω a b)
    rw [hxdef, norm_sq_heisIndicator H hω]
    split_ifs
    · right; rfl
    · left; rfl
  -- the second: values `0` and `|H|/N`, summing to `1` by Plancherel
  have hplan : ∑ k, ‖ZMod.dft x k‖ ^ 2 / N = 1 := by
    have hterm : ∀ k, ‖(dftUnitary N *ᵥ x) k‖ ^ 2 = ‖ZMod.dft x k‖ ^ 2 / N := by
      intro k
      rw [dftUnitary_mulVec, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hN.le]
      ring
    rw [← Finset.sum_congr rfl fun k _ => hterm k, sum_norm_sq_mulVec star_dftUnitary_mul_self,
      hxdef, sum_norm_sq_heisIndicator H hω]
  have h2 : ∑ k, Real.negMulLog (‖ZMod.dft x k‖ ^ 2 / N) = -Real.log ((Nat.card H : ℝ) / N) := by
    refine sum_negMulLog_of_two_valued (fun k => ?_) hplan
    rcases norm_sq_dft_heisIndicator H hω a b k with h | h
    · left; rw [hxdef, h, zero_div]
    · right; rw [hxdef, h]
  rw [h1, h2, Real.log_inv, Real.log_div hd.ne' hN.ne']
  ring

/-- **`log N` is the minimum** of `H(|x|²) + H(|𝓕x|²/N)` over unit vectors `x : ZMod N → ℂ`: the bound of
`entropic_uncertainty_dft` holds for all and is attained (by `δ₀`, and by every moved subgroup indicator). -/
theorem isLeast_entropy_sum_dft :
    IsLeast {s : ℝ | ∃ x : ZMod N → ℂ, ∑ j, ‖x j‖ ^ 2 = 1 ∧
      s = ∑ j, Real.negMulLog (‖x j‖ ^ 2) + ∑ k, Real.negMulLog (‖ZMod.dft x k‖ ^ 2 / N)}
      (Real.log N) := by
  refine ⟨⟨heisIndicator ⊥ 1 0 0, sum_norm_sq_heisIndicator ⊥ norm_one 0 0,
    (entropic_uncertainty_dft_eq ⊥ norm_one 0 0).symm⟩, ?_⟩
  rintro s ⟨x, hx, rfl⟩
  exact entropic_uncertainty_dft x hx

end Sharpness

end SpectralArithmetic.FiniteDim
