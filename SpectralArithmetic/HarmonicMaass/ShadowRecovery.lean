import SpectralArithmetic.HarmonicMaass.MockNonholomorphic

/-! # The shadow operator on one term of `F⁻`

For a mock modular form of weight `k = 1 − m` whose
non-holomorphic part is the Eichler series `F⁻ = ∑ₙ bₙ·Γ(m,4πny)·q⁻ⁿ`, the shadow operator
`ξ_k = 2i·yᵏ·conj(∂_z̄)` sends each term to a **holomorphic** term of the complementary weight
`2 − k = 1 + m`:
```
ξ_{1−m}( bₙ·Γ(m,4πny)·q⁻ⁿ )  =  −\overline{bₙ}·(4πn)^m·qⁿ.
```
The result does not depend on `y`: it is a term of a holomorphic `q`-series, the shadow.

**Why `m = 1 − k` is forced** (`xi_pow_collapse`): `ξ` contributes `yᵏ`, the incomplete Γ derivative
contributes `y^{m-1}`, and `y^{k}·y^{m-1} = y^{k+m-1} = y⁰ = 1` *iff* `k + m − 1 = 0`, i.e. `m = 1−k`.
Any other weight leaves a `y`-power and the shadow fails to be holomorphic.

**The steps:**
* `wirtinger_dbar_mockTermℂ` — `∂_z̄` of the term. `q⁻ⁿ` is holomorphic (silent under `∂_z̄`); the
  chain rule hits only `Γ(m,4πny)` through `Im`, and `hasDerivAt_upperGammaNat` gives its
  derivative `−(4πny)^{m-1}e^{-4πny}·4πn`.
* `exp_conj_collapse` — `conj(q⁻ⁿ)·e^{-4πny} = qⁿ`: the `y`-exponentials of `∂_z̄Γ` and `conj(q⁻ⁿ)`
  recombine into the holomorphic `qⁿ`.
* `xi_pow_collapse` — the `y^{k+m-1} = y⁰` cancellation (why `m = 1−k`).
* `xi_mockTermℂ` — assembles them.

This is the identity for one term. `SeriesShadow.lean` and `SeriesInterchange.lean` pass to the series. -/

namespace SpectralArithmetic.HarmonicMaass

open Complex Real

-- sealing `upperGammaNat` prevents `comp_hasFDerivAt`'s unifier from delta-unfolding its body.
attribute [local irreducible] upperGammaNat

noncomputable section

/-- The **mock summand as a function on `ℂ`**, on which `∂_z̄` and `ξ` act:
`mockTermℂ b m n w = bₙ·(Γ(m,4πn·Im w):ℂ)·e^{-2πinw}`. Agrees with `mockTerm` on `ℍ`
(`mockTermℂ_coe`). -/
def mockTermℂ (b : ℕ+ → ℂ) (m : ℕ) (n : ℕ+) : ℂ → ℂ :=
  fun w => b n * ((upperGammaNat m (4 * π * (n : ℝ) * w.im) : ℂ) *
    Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w)))

/-- The function on `ℂ` agrees with `mockTerm` at `τ ∈ ℍ`. -/
theorem mockTermℂ_coe (b : ℕ+ → ℂ) (m : ℕ) (n : ℕ+) (τ : UpperHalfPlane) :
    mockTermℂ b m n (τ : ℂ) = mockTerm b m τ n := by
  simp only [mockTermℂ, mockTerm, UpperHalfPlane.coe_im]; ring

/-- **`∂_z̄` of the mock term.** `q⁻ⁿ` is holomorphic, so `∂_z̄`
hits only `Γ(m,4πny)` via `Im`; `hasDerivAt_upperGammaNat` supplies its derivative. Routed
through `ℝ` (`imCLM`, then `ofRealCLM`) to avoid the `IsScalarTower ℝ ℂ ℂ` `restrictScalars` diamond,
then `wirtinger_dbar_mul`/`_const_mul` (the `q⁻ⁿ` factor contributes `0`). -/
theorem wirtinger_dbar_mockTermℂ (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {z : ℂ} (hz : 0 < z.im) :
    wirtinger_dbar (mockTermℂ b m n) z
      = b n * (Complex.I *
          (((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * Real.exp (-(4 * π * (n : ℝ) * z.im))) *
            (4 * π * (n : ℝ)) : ℝ) : ℂ) / 2 *
          Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * z))) := by
  rw [show mockTermℂ b m n = (fun w : ℂ => b n * ((upperGammaNat m (4 * π * (n : ℝ) * w.im) : ℂ) *
      Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w)))) from rfl]
  set c : ℝ := 4 * π * (n : ℝ) with hc
  have hInner : HasFDerivAt (fun w : ℂ => c * w.im) (c • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.const_mul c
  have hGc : HasFDerivAt (fun w : ℂ => (upperGammaNat m (c * w.im) : ℂ))
      (Complex.ofRealCLM.comp
        ((-((c * z.im) ^ (m - 1)) * Real.exp (-(c * z.im))) • (c • Complex.imCLM))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((hasDerivAt_upperGammaNat hm (c * z.im)).comp_hasFDerivAt z hInner)
  have hGdiff : DifferentiableAt ℝ (fun w : ℂ => (upperGammaNat m (c * w.im) : ℂ)) z :=
    hGc.differentiableAt
  have hwG : wirtinger_dbar (fun w : ℂ => (upperGammaNat m (c * w.im) : ℂ)) z
      = Complex.I * (((-((c * z.im) ^ (m - 1)) * Real.exp (-(c * z.im))) * c : ℝ) : ℂ) / 2 := by
    rw [wirtinger_dbar, hGc.fderiv, wirtinger_dbar_map]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im, smul_eq_mul,
      mul_zero, mul_one]
    push_cast; ring
  have hEℂ : DifferentiableAt ℂ
      (fun w : ℂ => Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w))) z :=
    Complex.differentiableAt_exp.comp z ((differentiableAt_id.const_mul _).neg)
  have hEdiff : DifferentiableAt ℝ
      (fun w : ℂ => Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w))) z :=
    (differentiableAt_complex_iff_differentiableAt_real.mp hEℂ).1
  have hwE : wirtinger_dbar
      (fun w : ℂ => Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w))) z = 0 :=
    wirtinger_dbar_eq_zero_of_differentiableAt hEℂ
  have hGEdiff : DifferentiableAt ℝ (fun w : ℂ => (upperGammaNat m (c * w.im) : ℂ) *
      Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * w))) z := hGdiff.mul hEdiff
  rw [wirtinger_dbar_const_mul _ hGEdiff, wirtinger_dbar_mul hGdiff hEdiff, hwG, hwE,
    mul_zero, add_zero]

/-- **The exp/conj collapse `conj(q⁻ⁿ)·e^{-4πny} = qⁿ`.** The `y`-exponentials of `∂_z̄Γ`
(`e^{-4πny}`) and `conj(q⁻ⁿ)` (`e^{2πny}`) recombine to the holomorphic `qⁿ = e^{2πinz}`. -/
theorem exp_conj_collapse (n : ℕ+) (z : ℂ) :
    (starRingEnd ℂ) (Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * z))) *
      ((Real.exp (-(4 * π * (n : ℝ) * z.im)) : ℝ) : ℂ)
      = Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  rw [Complex.ext_iff]
  refine ⟨?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> ring

/-- **The `y`-power cancellation** `y^{1−m}·(−(4πny)^{m-1}·4πn) = −(4πn)^m`: the `y^{k+m-1} = y⁰`
collapse that forces `m = 1 − k` and makes the shadow holomorphic. -/
theorem xi_pow_collapse (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {z : ℂ} (hz : 0 < z.im) :
    (z.im : ℂ) ^ (1 - (m : ℤ)) *
      ((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * (4 * π * (n : ℝ)) : ℝ) : ℂ)
      = -(((4 * π * (n : ℝ)) ^ m : ℝ) : ℂ) := by
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hyc : (z.im : ℂ) ^ (1 - (m : ℤ)) * (z.im : ℂ) ^ (m - 1) = 1 := by
    rw [← zpow_natCast (z.im : ℂ) (m - 1), ← zpow_add₀ hy,
      show (1 - (m : ℤ)) + ((m - 1 : ℕ) : ℤ) = 0 from by omega, zpow_zero]
  push_cast
  rw [show (4 * (π : ℂ) * (n : ℂ) * (z.im : ℂ)) ^ (m - 1)
        = (4 * (π : ℂ) * (n : ℂ)) ^ (m - 1) * (z.im : ℂ) ^ (m - 1) from mul_pow _ _ _,
    show (4 * (π : ℂ) * (n : ℂ)) ^ m = (4 * (π : ℂ) * (n : ℂ)) ^ (m - 1) * (4 * (π : ℂ) * (n : ℂ))
        from by rw [← pow_succ]; congr 1; omega]
  linear_combination (-((4 * (π : ℂ) * (n : ℂ)) ^ (m - 1)) * (4 * (π : ℂ) * (n : ℂ))) * hyc

/-- **The shadow of one term.** `ξ_{1−m}` sends the mock summand
`bₙ·Γ(m,4πny)·q⁻ⁿ` to the *holomorphic* term `−\overline{bₙ}·(4πn)^m·qⁿ`, which does not depend on `y`.
Uses `wirtinger_dbar_mockTermℂ`, `exp_conj_collapse`, and `xi_pow_collapse`. -/
theorem xi_mockTermℂ (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {z : ℂ} (hz : 0 < z.im) :
    xi (1 - (m : ℤ)) (mockTermℂ b m n) z
      = -(starRingEnd ℂ) (b n) * (((4 * π * (n : ℝ)) ^ m : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z) := by
  rw [xi, wirtinger_dbar_mockTermℂ b m hm n hz]
  have hcollapse : (starRingEnd ℂ) (b n * (Complex.I *
      (((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * Real.exp (-(4 * π * (n : ℝ) * z.im))) *
        (4 * π * (n : ℝ)) : ℝ) : ℂ) / 2 *
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (n : ℂ) * z))))
      = (starRingEnd ℂ) (b n) * -Complex.I *
          ((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * (4 * π * (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z) / 2 := by
    rw [show (((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * Real.exp (-(4 * π * (n : ℝ) * z.im))) *
          (4 * π * (n : ℝ)) : ℝ) : ℂ)
        = ((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * (4 * π * (n : ℝ)) : ℝ) : ℂ) *
          ((Real.exp (-(4 * π * (n : ℝ) * z.im)) : ℝ) : ℂ) from by push_cast; ring]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    linear_combination ((starRingEnd ℂ) (b n) * -Complex.I *
      ((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * (4 * π * (n : ℝ)) : ℝ) : ℂ) / 2) *
      exp_conj_collapse n z
  rw [hcollapse]
  set A : ℂ := ((-((4 * π * (n : ℝ) * z.im) ^ (m - 1)) * (4 * π * (n : ℝ)) : ℝ) : ℂ) with hA
  set E : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z) with hE
  rw [show (2 : ℂ) * Complex.I * (z.im : ℂ) ^ (1 - (m : ℤ)) *
        ((starRingEnd ℂ) (b n) * -Complex.I * A * E / 2)
      = -(Complex.I ^ 2) * ((z.im : ℂ) ^ (1 - (m : ℤ)) * A) * ((starRingEnd ℂ) (b n) * E)
      from by ring]
  rw [Complex.I_sq, hA, xi_pow_collapse m hm n hz]
  ring

end

end SpectralArithmetic.HarmonicMaass
