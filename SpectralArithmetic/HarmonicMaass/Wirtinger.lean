import SpectralArithmetic.HarmonicMaass.E2Star
import Mathlib.Analysis.Complex.Conformal
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable

/-!
# From `∂_z̄` to the shadow operator `ξ_k` and the Laplacian `Δ_k`

Each operator is built from the previous one:

```
∂_z̄   (Wirtinger)        for real-differentiable f:  holomorphic ⇔ ∂_z̄ f = 0
   ▼
ξ_k = 2i·yᵏ·conj(∂_z̄)    the shadow operator, weight k ↦ weight 2−k
   ▼
Δ_k = −ξ_{2−k} ∘ ξ_k     harmonic condition:  harmonic Maass form ⇔ Δ_k f = 0
```

On `E₂*`: `∂_z̄ E2 = 0` (A1), the term `−3/(πy)` has `∂_z̄ ≠ 0` (A2), and `ξ_2 E₂* = 3/π` (A3), the number
`EkStar.xiShadowOfMonomial` gives by algebra. Since the shadow is a constant, `E₂*` is harmonic (A4).

`∂_z̄` is tied to holomorphy by Mathlib's `differentiableAt_complex_iff_differentiableAt_real`: the
Cauchy–Riemann condition `L I = I • L 1` is `wirtinger_dbar_map L = 0`.

Here `Δ_k` is defined as `−ξ_{2−k} ∘ ξ_k` (`laplacianViaXi`). `LaplacianIdentity.lean` proves that this is the
coordinate operator.
-/

namespace SpectralArithmetic.HarmonicMaass

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Complex Real

noncomputable section

/-! ### Wirtinger derivative (the atom) -/

/-- Complex-antilinear (`∂/∂z̄`) part of a real-linear map `L : ℂ →L[ℝ] ℂ`. -/
def wirtinger_dbar_map (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

/-- The continuous Wirtinger `∂/∂z̄` derivative of `f` at `z`. -/
def wirtinger_dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := wirtinger_dbar_map (fderiv ℝ f z)

/-! ### Coordinate operators + the hyperbolic Laplacian (corrected −k·y sign) -/

/-- First partial `∂_x` (along the real axis `1`). -/
def partial_x (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z 1
/-- First partial `∂_y` (along the imaginary axis `I`). -/
def partial_y (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z I
/-- Second partial `∂²_x`. -/
def partial_xx (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ (partial_x f) z 1
/-- Second partial `∂²_y`. -/
def partial_yy (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ (partial_y f) z I

/-- Weight-`k` hyperbolic Laplacian, coordinate form
`Δ_k = −y²(∂²_x+∂²_y) + iky·∂_x − ky·∂_y`. It equals `−ξ_{2−k}∘ξ_k` by
`laplacianViaXi_eq_hyperbolicLaplacian` (`LaplacianIdentity.lean`). -/
def hyperbolicLaplacian (k : ℤ) (f : ℂ → ℂ) (z : ℂ) (_hz : 0 < z.im) : ℂ :=
  - (z.im : ℂ) ^ 2 * (partial_xx f z + partial_yy f z)
    + I * (k : ℂ) * (z.im : ℂ) * partial_x f z
    - (k : ℂ) * (z.im : ℂ) * partial_y f z

/-! ### The shadow operator ξ and the round-trip Δ_k -/

/-- Bruinier–Funke shadow operator `ξ_k f = 2i · yᵏ · conj(∂_z̄ f)`. Sends weight `k` to
weight `2−k`. `xiShadowOfMonomial` is its value on a single monomial. -/
def xi (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * I * (z.im : ℂ) ^ k * (starRingEnd ℂ) (wirtinger_dbar f z)

/-- `Δ_k` defined through the shadow operator, `−ξ_{2−k} ∘ ξ_k` (k → 2−k → k).
`laplacianViaXi_eq_hyperbolicLaplacian` (`LaplacianIdentity.lean`) proves that it is the coordinate operator. -/
def laplacianViaXi (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ := - xi (2 - k) (xi k f) z

/-- Weakly harmonic of weight `k` ⇔ `Δ_k f = 0` on `ℍ`. -/
def IsWeaklyHarmonic (k : ℤ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → laplacianViaXi k f z = 0

/-! ### Cauchy–Riemann, from Mathlib -/

/-- `wirtinger_dbar_map L = 0` is exactly the Cauchy–Riemann condition `L I = I • L 1`. -/
lemma wirtinger_dbar_map_eq_zero_iff (L : ℂ →L[ℝ] ℂ) :
    wirtinger_dbar_map L = 0 ↔ L I = I • L 1 := by
  rw [wirtinger_dbar_map, div_eq_zero_iff, smul_eq_mul]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  simp only [h2, or_false]
  constructor
  · intro h
    linear_combination -I * h + L I * Complex.I_sq
  · intro h
    rw [h, ← mul_assoc, Complex.I_mul_I]; ring

/-- Holomorphic ⇒ `∂_z̄ = 0`: the Wirtinger derivative annihilates ℂ-differentiable maps. -/
lemma wirtinger_dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ f z) : wirtinger_dbar f z = 0 := by
  rw [wirtinger_dbar, wirtinger_dbar_map_eq_zero_iff]
  exact (differentiableAt_complex_iff_differentiableAt_real.mp h).2

/-- `∂_z̄` is additive (given differentiability of both summands). -/
lemma wirtinger_dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtinger_dbar (fun w => f w + g w) z = wirtinger_dbar f z + wirtinger_dbar g z := by
  have h : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [wirtinger_dbar, wirtinger_dbar, wirtinger_dbar, wirtinger_dbar_map, wirtinger_dbar_map,
    wirtinger_dbar_map, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
  ring

/-- **Holomorphic ⇒ weakly harmonic.** If `f` is ℂ-differentiable on the open upper half-plane then
`ξ_k f = 0` there (`∂_z̄ f = 0`), so `Δ_k f = −ξ_{2−k}(ξ_k f)` vanishes too. This gives the `harmonic` field of
`HarmonicMaassForm` for the Eisenstein series `Eₖ` and for weakly holomorphic forms such as `1/Δ`. It does not
apply to forms with a nonzero shadow. -/
theorem isWeaklyHarmonic_of_holo {k : ℤ} {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w) : IsWeaklyHarmonic k f := by
  intro z hz
  have hxi0 : ∀ w : ℂ, 0 < w.im → xi k f w = 0 := fun w hw => by
    rw [xi, wirtinger_dbar_eq_zero_of_differentiableAt (hf w hw), map_zero, mul_zero]
  have hloc : xi k f =ᶠ[nhds z] (fun _ => (0 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    exact hxi0 w hw
  have hdbar : wirtinger_dbar (xi k f) z = 0 := by
    rw [wirtinger_dbar, hloc.fderiv_eq]
    simp [wirtinger_dbar_map]
  rw [laplacianViaXi, xi, hdbar, map_zero, mul_zero, neg_zero]

/-! ### The lifts: the holomorphic part `E2ℂ`, the non-holomorphic term, and `E2Starℂ` their sum -/

/-- `E2` lifted to `ℂ → ℂ` via `UpperHalfPlane.ofComplex`. -/
def E2ℂ : ℂ → ℂ := E2 ∘ ofComplex

/-- The weight-2 shadow term `−3/(π·y)` intrinsic to `ℂ`. -/
def shadowℂ : ℂ → ℂ := fun w => -3 / ((π : ℂ) * (w.im : ℂ))

/-- `E2Starℂ = E2ℂ + shadowℂ`: `E₂*` as a map `ℂ → ℂ`. Agrees with
`E2Star ∘ ofComplex` at interior points (`E2Starℂ_eq`). -/
def E2Starℂ : ℂ → ℂ := fun w => E2ℂ w + shadowℂ w

/-- `E2ℂ` is ℂ-holomorphic at interior points (`E2_mdifferentiable` and
`mdifferentiableAt_iff`). -/
lemma differentiableAt_E2ℂ {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ E2ℂ z := by
  have h := UpperHalfPlane.mdifferentiableAt_iff.mp (E2_mdifferentiable ⟨z, hz⟩)
  simpa [E2ℂ] using h

/-- At interior points `E2Starℂ` agrees with `E2Star ∘ ofComplex`. -/
lemma E2Starℂ_eq {z : ℂ} (hz : 0 < z.im) : E2Starℂ z = E2Star (ofComplex z) := by
  have him : (ofComplex z).im = z.im := by rw [ofComplex_apply_of_im_pos hz]; rfl
  rw [show E2Starℂ = fun w => E2ℂ w + shadowℂ w from rfl]
  simp only [E2ℂ, shadowℂ, E2Star, Function.comp_apply, him]
  ring

/-! ### The Wirtinger derivative of the non-holomorphic term -/

/-- `HasFDerivAt` for the non-holomorphic term, with its explicit real-linear derivative (reciprocal and
chain rule on `Complex.im`). -/
lemma hasFDerivAt_shadowℂ {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt shadowℂ
      (Complex.ofRealCLM.comp ((-3 / π) • ((-(z.im ^ 2)⁻¹) • Complex.imCLM))) z := by
  -- routed entirely through ℝ (im : ℂ →L[ℝ] ℝ, inv on ℝ, then ofRealCLM) to avoid the
  -- `IsScalarTower ℝ ℂ ℂ` friction in `restrictScalars` on the self-map ℂ → ℂ.
  have hzr : z.im ≠ 0 := hz.ne'
  have hq : HasFDerivAt (fun w : ℂ => (w.im)⁻¹) ((-(z.im ^ 2)⁻¹) • Complex.imCLM) z :=
    (hasDerivAt_inv hzr).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hr : HasFDerivAt (fun w : ℂ => (-3 / π) * (w.im)⁻¹)
      ((-3 / π) • ((-(z.im ^ 2)⁻¹) • Complex.imCLM)) z := hq.const_mul (-3 / π)
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z hr
  have heq : (⇑Complex.ofRealCLM ∘ fun w : ℂ => (-3 / π) * (w.im)⁻¹) = shadowℂ := by
    funext w; simp only [Function.comp_apply, shadowℂ, Complex.ofRealCLM_apply]; push_cast; ring
  rwa [heq] at hcomp

/-- The shadow is real-differentiable at interior points. -/
lemma differentiableAt_shadowℂ {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℝ shadowℂ z :=
  (hasFDerivAt_shadowℂ hz).differentiableAt

/-- The Wirtinger derivative of the non-holomorphic term: `∂_z̄(−3/(πy)) = 3i/(2πy²)`, the
source of the `3/π` in A3. -/
lemma wirtinger_dbar_shadowℂ {z : ℂ} (hz : 0 < z.im) :
    wirtinger_dbar shadowℂ z = 3 * I / (2 * (π : ℂ) * (z.im : ℂ) ^ 2) := by
  rw [wirtinger_dbar, (hasFDerivAt_shadowℂ hz).fderiv, wirtinger_dbar_map]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im, smul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### Checks A1–A3: the definitions give the known values on `E₂*` -/

/-- **A1:** `∂_z̄ E2 = 0`. The holomorphic part contributes nothing. -/
theorem A1_wirtinger_E2 {z : ℂ} (hz : 0 < z.im) : wirtinger_dbar E2ℂ z = 0 :=
  wirtinger_dbar_eq_zero_of_differentiableAt (differentiableAt_E2ℂ hz)

/-- **A2:** `∂_z̄(−3/(πy)) ≠ 0`, so `E₂*` is not holomorphic. -/
theorem A2_shadow_live {z : ℂ} (hz : 0 < z.im) : wirtinger_dbar shadowℂ z ≠ 0 := by
  rw [wirtinger_dbar_shadowℂ hz]
  have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply div_ne_zero
  · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) (pow_ne_zero 2 hz')

/-- **A3:** `ξ_2 E2Starℂ (i) = 3/π`, the value `EkStar.lean`'s `xiShadowOfMonomial` gives. -/
theorem A3_xi_E2Star : xi 2 E2Starℂ I = 3 / (π : ℂ) := by
  have hI : (0 : ℝ) < (I : ℂ).im := by rw [Complex.I_im]; norm_num
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- ∂_z̄ E2Starℂ = ∂_z̄ E2ℂ + ∂_z̄ shadowℂ = 0 + shadow value
  have hadd : wirtinger_dbar E2Starℂ I = wirtinger_dbar shadowℂ I := by
    rw [show E2Starℂ = fun w => E2ℂ w + shadowℂ w from rfl,
      wirtinger_dbar_add
        (differentiableAt_complex_iff_differentiableAt_real.mp (differentiableAt_E2ℂ hI)).1
        (differentiableAt_shadowℂ hI),
      A1_wirtinger_E2 hI, zero_add]
  -- conj of the shadow value at I (where I.im = 1)
  have hconj : (starRingEnd ℂ) (wirtinger_dbar shadowℂ I) = -(3 * I) / (2 * (π : ℂ)) := by
    rw [wirtinger_dbar_shadowℂ hI, Complex.I_im]
    simp only [Complex.ofReal_one, one_pow, mul_one, map_div₀, map_mul, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [xi, hadd, hconj, Complex.I_im]
  simp only [Complex.ofReal_one, one_zpow, mul_one]
  field_simp
  linear_combination -Complex.I_sq

/-! ### A4: `E₂*` is harmonic, because its shadow is constant

`E₂*` is harmonic *because* its shadow `ξ_2 E2Starℂ = 3/π` is a **constant**, hence holomorphic. This is
the Bruinier–Funke characterization `Δ_k f = 0 ⇔ ξ_k f holomorphic`. Harmonic is meant here with respect to
`laplacianViaXi = −ξ_{2−k}∘ξ_k`, which `LaplacianIdentity.lean` identifies with the coordinate Laplacian. -/

/-- **The shadow is constant.** `ξ_2 E2Starℂ = 3/π` on all of the
open upper half-plane, not just at `I`: the `y²` in `ξ_2` cancels the `y⁻²` from `∂_z̄(−3/(πy))`.
The derivative in A4 needs this version, not the value at one point. -/
lemma xi_E2Starℂ_eq_const {z : ℂ} (hz : 0 < z.im) : xi 2 E2Starℂ z = 3 / (π : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hzim : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hadd : wirtinger_dbar E2Starℂ z = wirtinger_dbar shadowℂ z := by
    rw [show E2Starℂ = fun w => E2ℂ w + shadowℂ w from rfl,
      wirtinger_dbar_add
        (differentiableAt_complex_iff_differentiableAt_real.mp (differentiableAt_E2ℂ hz)).1
        (differentiableAt_shadowℂ hz),
      A1_wirtinger_E2 hz, zero_add]
  rw [xi, hadd, wirtinger_dbar_shadowℂ hz]
  simp only [map_div₀, map_mul, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [zpow_two, sq]
  field_simp
  linear_combination -Complex.I_sq

/-- `A3` recovered as the special case `z = I` of the general constant. -/
theorem A3_xi_E2Star' : xi 2 E2Starℂ I = 3 / (π : ℂ) :=
  xi_E2Starℂ_eq_const (by rw [Complex.I_im]; norm_num)

/-- `∂_z̄(ξ_2 E2Starℂ) = 0`: the shadow is locally constant on the open UHP, so its Wirtinger
derivative vanishes (`EventuallyEq.fderiv_eq` + `fderiv_const`). -/
lemma wirtinger_dbar_xi2_E2Starℂ {z : ℂ} (hz : 0 < z.im) :
    wirtinger_dbar (xi 2 E2Starℂ) z = 0 := by
  have hconst : (xi 2 E2Starℂ) =ᶠ[nhds z] (fun _ => 3 / (π : ℂ)) := by
    have hmem : {w : ℂ | 0 < w.im} ∈ nhds z :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [hmem] with w hw using xi_E2Starℂ_eq_const hw
  rw [wirtinger_dbar, hconst.fderiv_eq, (hasFDerivAt_const (3 / (π : ℂ)) z).fderiv]
  simp [wirtinger_dbar_map]

/-- **A4 — `E₂*` is weakly harmonic.** `Δ_2 E2Starℂ = −ξ_0(ξ_2 E2Starℂ) = 0`, because
`ξ_2 E2Starℂ` is constant, so its `∂_z̄` vanishes. (Harmonic with respect to `laplacianViaXi`; see
`laplacianViaXi_eq_hyperbolicLaplacian` for the coordinate Laplacian.) -/
theorem A4_isWeaklyHarmonic_E2Star : IsWeaklyHarmonic 2 E2Starℂ := by
  intro z hz
  rw [laplacianViaXi, show (2 : ℤ) - 2 = 0 by norm_num, xi, wirtinger_dbar_xi2_E2Starℂ hz]
  simp

end

end SpectralArithmetic.HarmonicMaass
