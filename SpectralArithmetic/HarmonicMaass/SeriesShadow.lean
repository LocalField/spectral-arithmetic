import SpectralArithmetic.HarmonicMaass.ShadowRecovery

/-! # The shadow of the series `F⁻`

`ShadowRecovery.lean` computes `ξ` of one term (`xi_mockTermℂ`). This file passes to the whole
non-holomorphic series `F⁻ = ∑ₙ bₙ·Γ(m,4πny)·q⁻ⁿ`:
```
ξ_{1−m}( mockNonholoℂ b m )  =  ∑ₙ  −\overline{bₙ}·(4πn)^m·qⁿ         (a holomorphic shadow q-series).
```

Two analytic facts are needed:

* **Summability** of `fun n => wirtinger_dbar (mockTermℂ b m n) z`, proved here. By
  `wirtinger_dbar_mockTermℂ` the terms have norm `‖bₙ‖·(4πny)^{m-1}·2πn·e^{-2πny}`, a polynomial times a
  geometric sequence.
* **Interchange**, `wirtinger_dbar (∑' n, mockTermℂ b m n) z = ∑' n, wirtinger_dbar (mockTermℂ b m n) z`.
  It is the hypothesis `hinterchange` of `xi_mockNonholoℂ`, and `SeriesInterchange.lean` proves it.

Given both, the conjugate and the scalar pass through the sum (`conjCLE.map_tsum`, `tsum_mul_left`), and
`xi_mockTermℂ` applies termwise.

`F⁻` *decays* at the cusp: each term `Γ(m,4πny)·q⁻ⁿ` is `≈ poly·e^{-2πny}`, since the growing `q⁻ⁿ` is beaten
by the factor `e^{-4πny}` in `Γ`. The principal part of a mock modular form lives in its holomorphic part. -/

namespace SpectralArithmetic.HarmonicMaass

open Complex Real

noncomputable section

/-- `F⁻ = ∑ₙ mockTermℂ b m n` as a function on `ℂ`. It agrees with
`mockNonholo` on `ℍ` (`mockNonholoℂ_coe`). -/
def mockNonholoℂ (b : ℕ+ → ℂ) (m : ℕ) : ℂ → ℂ := fun w => ∑' n : ℕ+, mockTermℂ b m n w

/-- `mockNonholoℂ` agrees with `mockNonholo` at `τ ∈ ℍ` (termwise via `mockTermℂ_coe`). -/
theorem mockNonholoℂ_coe (b : ℕ+ → ℂ) (m : ℕ) (τ : UpperHalfPlane) :
    mockNonholoℂ b m (τ : ℂ) = mockNonholo b m τ :=
  tsum_congr fun n => mockTermℂ_coe b m n τ

/-- **The series of `wirtinger_dbar` terms is summable** (`m ≥ 1`, polynomial growth of `b`). By
`wirtinger_dbar_mockTermℂ` the norm is `‖bₙ‖·(4πny)^{m-1}·2πn·e^{-2πny}`, a polynomial times a geometric
sequence. `Γ' ≤ 0`, so `|Γ'|` is its positive form. -/
theorem summable_wirtinger (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    Summable (fun n : ℕ+ => wirtinger_dbar (mockTermℂ b m n) z) := by
  have hs_lt : ‖Real.exp (-(2 * π * z.im))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hmaj : Summable (fun n : ℕ+ =>
      (C * ((4*π*z.im)^(m-1) * (4*π) / 2)) * ((n:ℝ)^(p+m) * (Real.exp (-(2*π*z.im)))^(n:ℕ))) := by
    have hbase : Summable (fun n : ℕ+ => ((n:ℕ):ℝ)^(p+m) * (Real.exp (-(2*π*z.im)))^(n:ℕ)) := by
      exact
        (summable_pow_mul_geometric_of_norm_lt_one (p+m) hs_lt).comp_injective PNat.coe_injective
    exact hbase.mul_left _
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hmaj
  rw [wirtinger_dbar_mockTermℂ b m hm n hz]
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.one_le
  have hΓnorm : ‖(((-((4*π*(n:ℝ)*z.im)^(m-1)) * Real.exp (-(4*π*(n:ℝ)*z.im))) * (4*π*(n:ℝ)) : ℝ) : ℂ)‖
      = (4*π*(n:ℝ)*z.im)^(m-1) * Real.exp (-(4*π*(n:ℝ)*z.im)) * (4*π*(n:ℝ)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (4*π*(n:ℝ)*z.im)^(m-1)),
      abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*π*(n:ℝ))]
  have hre : (-(2*(π:ℂ)*Complex.I*(n:ℂ)*z)).re = 2*π*(n:ℝ)*z.im := by
    simp only [neg_re]
    rw [show (2*(π:ℂ)*Complex.I*(n:ℂ)*z) = (2*(π:ℂ)*(n:ℂ))*(Complex.I*z) from by ring, Complex.mul_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re]
  simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_exp, Complex.norm_ofNat]
  rw [hΓnorm, hre]
  have hexp : Real.exp (-(4*π*(n:ℝ)*z.im)) * Real.exp (2*π*(n:ℝ)*z.im)
      = (Real.exp (-(2*π*z.im)))^(n:ℕ) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  calc ‖b n‖ * ((4*π*(n:ℝ)*z.im)^(m-1) * Real.exp (-(4*π*(n:ℝ)*z.im)) * (4*π*(n:ℝ)) / 2
        * Real.exp (2*π*(n:ℝ)*z.im))
      = ‖b n‖ * (((4*π*z.im)^(m-1) * (n:ℝ)^(m-1)) * (4*π*(n:ℝ)) / 2)
          * ((Real.exp (-(2*π*z.im)))^(n:ℕ)) := by
        rw [show (4*π*(n:ℝ)*z.im)^(m-1) = (4*π*z.im)^(m-1) * (n:ℝ)^(m-1)
          from by rw [← mul_pow]; ring_nf, ← hexp]; ring
    _ ≤ (C * (n:ℝ)^p) * (((4*π*z.im)^(m-1) * (n:ℝ)^(m-1)) * (4*π*(n:ℝ)) / 2)
          * ((Real.exp (-(2*π*z.im)))^(n:ℕ)) := by gcongr; exact hb n
    _ = (C * ((4*π*z.im)^(m-1) * (4*π) / 2)) * ((n:ℝ)^(p+m) * (Real.exp (-(2*π*z.im)))^(n:ℕ)) := by
        rw [show p + m = (p + (m-1)) + 1 from by omega, pow_add, pow_add, pow_one]; ring

/-- **The shadow of the series**, given the interchange `hinterchange`:
`ξ_{1−m}(F⁻) = ∑ₙ −\overline{bₙ}·(4πn)^m·qⁿ`. -/
theorem xi_mockNonholoℂ (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (hinterchange : wirtinger_dbar (mockNonholoℂ b m) z
      = ∑' n : ℕ+, wirtinger_dbar (mockTermℂ b m n) z) :
    xi (1 - (m : ℤ)) (mockNonholoℂ b m) z
      = ∑' n : ℕ+, (-(starRingEnd ℂ) (b n) * (((4 * π * (n : ℝ)) ^ m : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z)) := by
  rw [xi, hinterchange]
  rw [show (starRingEnd ℂ) (∑' n : ℕ+, wirtinger_dbar (mockTermℂ b m n) z)
      = ∑' n : ℕ+, (starRingEnd ℂ) (wirtinger_dbar (mockTermℂ b m n) z) from by
    simpa using conjCLE.toContinuousLinearMap.map_tsum (summable_wirtinger b m hm hz hb)]
  rw [← tsum_mul_left]
  exact tsum_congr fun n => xi_mockTermℂ b m hm n hz

end

end SpectralArithmetic.HarmonicMaass
