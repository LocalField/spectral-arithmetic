import SpectralArithmetic.HarmonicMaass.Wirtinger
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The hyperbolic Laplacian is `−ξ_{2−k} ∘ ξ_k`

`Wirtinger.lean` defines the weight-`k` Laplacian through the shadow operator, as `laplacianViaXi`, which is
`−ξ_{2−k}∘ξ_k`. This file proves that it equals the coordinate operator `Δ_k` on `C²` functions
(`laplacianViaXi_eq_hyperbolicLaplacian`). So "`E₂*` is harmonic" (`Wirtinger.A4_isWeaklyHarmonic_E2Star`)
is also a statement about the coordinate Laplacian.

The algebra, with `y = im z`:
```
−ξ_{2−k}∘ξ_k        = 2iky·∂_z̄ − 4y²·∂_z∂_z̄
Δ_k = −y²(∂²ₓ+∂²_y) + iky(∂ₓ+i∂_y) = −4y²·∂_z∂_z̄ + 2iky·∂_z̄   (via ∂ₓ+i∂_y = 2∂_z̄)
```
so the two sides agree once the five analytic pieces (1–5) are in hand, with (6)
supplying the differentiability their hypotheses need.
-/

namespace SpectralArithmetic.HarmonicMaass

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Complex Real

noncomputable section

/-! ### The holomorphic Wirtinger half `∂_z` (companion to `wirtinger_dbar`) -/

/-- Complex-linear (`∂/∂z`) part of a real-linear map `L : ℂ →L[ℝ] ℂ`. The holomorphic
counterpart of `wirtinger_dbar_map`; `∂_z = ½(∂_x − i∂_y)`. -/
def wirtinger_d_map (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- The continuous Wirtinger `∂/∂z` derivative of `f` at `z`. -/
def wirtinger_d (f : ℂ → ℂ) (z : ℂ) : ℂ := wirtinger_d_map (fderiv ℝ f z)

/-! ### (1) derivative of `y^k`, and its Wirtinger value -/

/-- **(1)** `HasFDerivAt` for `w ↦ (im w)^k` on the open UHP, as an explicit real CLM.
Generalizes `hasFDerivAt_shadowℂ` (the `k = −1` case) by swapping `hasDerivAt_inv`
for `hasDerivAt_zpow` (`Deriv/ZPow.lean`, hypothesis `x ≠ 0 ∨ 0 ≤ m`, discharged by
`hz` for every `k`). Coercion path `((w.im : ℂ)) ^ k` is pinned to match `xi`'s `y^k`
factor (`Wirtinger.lean:73`). Stated `∀` on `{0 < im}`, not pointwise at `I`. -/
lemma hasFDerivAt_imZpow (k : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (fun w : ℂ => ((w.im : ℂ)) ^ k)
      (Complex.ofRealCLM.comp (((k : ℝ) * z.im ^ (k - 1)) • Complex.imCLM)) z := by
  have hzr : z.im ≠ 0 := hz.ne'
  have hd : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * z.im ^ (k - 1)) z.im :=
    hasDerivAt_zpow k z.im (Or.inl hzr)
  have hf : HasFDerivAt (fun w : ℂ => (w.im) ^ k)
      (((k : ℝ) * z.im ^ (k - 1)) • Complex.imCLM) z :=
    hd.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z hf
  have heq : (⇑Complex.ofRealCLM ∘ fun w : ℂ => (w.im) ^ k)
      = fun w : ℂ => ((w.im : ℂ)) ^ k := by
    funext w
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_zpow]
  rwa [heq] at hcomp

/-- **(1ᶜ)** Wirtinger value of the previous: `∂_z̄ (y^k) = i·k/2 · y^{k−1}`. Same
coercion form as the lemma it rides on. -/
lemma wirtinger_dbar_imZpow (k : ℤ) {z : ℂ} (hz : 0 < z.im) :
    wirtinger_dbar (fun w : ℂ => ((w.im : ℂ)) ^ k) z
      = I * (k : ℂ) / 2 * ((z.im : ℂ)) ^ (k - 1) := by
  rw [wirtinger_dbar, (hasFDerivAt_imZpow k hz).fderiv, wirtinger_dbar_map]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im, smul_eq_mul]
  push_cast
  ring

/-! ### (2) `∂_z̄` pulls out a `ℂ`-constant factor -/

/-- **(2)** `∂_z̄(c·g) = c·∂_z̄ g`. The `DifferentiableAt` hypothesis is **required** —
the `fderiv_const_smul`/`HasFDerivAt.const_mul` route needs it; without it both sides
are junk-`0` only coincidentally. -/
lemma wirtinger_dbar_const_mul (c : ℂ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) :
    wirtinger_dbar (fun w => c * g w) z = c * wirtinger_dbar g z := by
  have h : HasFDerivAt (fun w => c * g w) (c • fderiv ℝ g z) z :=
    hg.hasFDerivAt.const_mul c
  rw [wirtinger_dbar, wirtinger_dbar, h.fderiv, wirtinger_dbar_map, wirtinger_dbar_map]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### (3) Leibniz rule for `∂_z̄` -/

/-- **(3)** Product rule: `∂_z̄(φ·g) = (∂_z̄ φ)·g + φ·(∂_z̄ g)`. Rides on
`HasFDerivAt.mul` + additivity of the antilinear part (cf. `wirtinger_dbar_add`). -/
lemma wirtinger_dbar_mul {φ g : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hg : DifferentiableAt ℝ g z) :
    wirtinger_dbar (fun w => φ w * g w) z
      = wirtinger_dbar φ z * g z + φ z * wirtinger_dbar g z := by
  have h : HasFDerivAt (fun w => φ w * g w)
      (φ z • fderiv ℝ g z + g z • fderiv ℝ φ z) z :=
    hφ.hasFDerivAt.mul hg.hasFDerivAt
  rw [wirtinger_dbar, wirtinger_dbar, wirtinger_dbar, h.fderiv, wirtinger_dbar_map,
    wirtinger_dbar_map, wirtinger_dbar_map]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### (4) conj / `∂_z̄` commutation -/

/-- **(4)** `∂_z̄(conj ∘ h) = conj(∂_z h)`: anti-holomorphic differentiation of a
conjugate folds back to the holomorphic derivative of the original. `fderiv` passes
through `Complex.conjCLE : ℂ ≃L[ℝ] ℂ` (`Analysis/Complex/Basic.lean:324` — the
ℂ-specialized one, **not** the generic `RCLike.conjCLE`) as an isometric equiv. -/
lemma wirtinger_dbar_conj {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    wirtinger_dbar (fun w => (starRingEnd ℂ) (h w)) z
      = (starRingEnd ℂ) (wirtinger_d h z) := by
  have h1 : HasFDerivAt (fun w => (starRingEnd ℂ) (h w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ h z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hh.hasFDerivAt
  rw [wirtinger_dbar, h1.fderiv, wirtinger_dbar_map, wirtinger_d, wirtinger_d_map]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  ring

/-- **Bridge.** Differentiating a directional `fderiv` recovers the
second Fréchet derivative as a bilinear value: `fderiv (w ↦ Df(w) v) z u = D²f(z) u v`.
Routes `w ↦ Df(w) v` as `(eval-at-v) ∘ Df` and uses that `fderiv ℝ f` is `C¹` near `z`
(`ContDiffAt.fderiv_right`). This is the connector between our `partial_xx`/`partial_yy`
and Mathlib's `IsSymmSndFDerivAt`. -/
lemma fderiv_partial_apply {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v u : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h : HasFDerivAt (fun w => fderiv ℝ f w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
  rw [h.fderiv]
  rfl

/-! ### (5) flat Laplacian as a Wirtinger product (mixed-partial symmetry enters here) -/

/-- **(5)** `∂²_x + ∂²_y = 4·∂_z∂_z̄`. The mixed-partial-symmetry step: uses
`ContDiffAt.isSymmSndFDerivAt`, with `fderiv_partial_apply` bridging `partial_xx`/`partial_yy`
(the nested-`fderiv` definitions in `Wirtinger.lean`) to the bilinear
`D²f(z) u v` shape the symmetry API uses. -/
lemma flatLaplacian_eq_four_wirtinger {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    partial_xx f z + partial_yy f z = 4 * wirtinger_d (wirtinger_dbar f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  set φ : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2⁻¹ : ℂ) • ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)
      + (I / 2) • ContinuousLinearMap.apply ℝ ℂ I with hφ
  have hcomp : wirtinger_dbar f = ⇑φ ∘ fderiv ℝ f := by
    funext w
    simp only [hφ, Function.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
      wirtinger_dbar, wirtinger_dbar_map]
    ring
  have hfd : fderiv ℝ (wirtinger_dbar f) z = φ.comp (fderiv ℝ (fderiv ℝ f) z) := by
    rw [hcomp]; exact (φ.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hxx : partial_xx f z = fderiv ℝ (fderiv ℝ f) z 1 1 := by
    rw [partial_xx]; exact fderiv_partial_apply hf 1 1
  have hyy : partial_yy f z = fderiv ℝ (fderiv ℝ f) z I I := by
    rw [partial_yy]; exact fderiv_partial_apply hf I I
  have hsym := (hf.isSymmSndFDerivAt (by simp)).eq 1 I
  rw [wirtinger_d, wirtinger_d_map, hfd, hxx, hyy]
  simp only [hφ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym]
  linear_combination (fderiv ℝ (fderiv ℝ f) z I I) * Complex.I_sq

/-! ### (6) `C²` ⇒ the `∂_z̄` combination is differentiable -/

/-- **(6)** The differentiability discharger for the hypotheses of (2)–(4) at the
assembly site: `ContDiffAt ℝ 2 f z ⇒ DifferentiableAt ℝ (∂_z̄ f) z`. Routes
`ContDiffAt 2 → fderiv is `ContDiffAt 1` near `z` → the dbar combination of its
components is differentiable`. Without this the assembly's `DifferentiableAt`
side-goals have no closer in scope. -/
lemma differentiableAt_wirtinger_dbar {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fun w => wirtinger_dbar f w) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1) z :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiableAt.comp z hd
  have h2 : DifferentiableAt ℝ (fun w => fderiv ℝ f w I) z :=
    (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).differentiableAt.comp z hd
  have hsum : DifferentiableAt ℝ (fun w => fderiv ℝ f w 1 + I * fderiv ℝ f w I) z :=
    h1.add (h2.const_mul I)
  have heq : (fun w => wirtinger_dbar f w)
      = fun w => (2⁻¹ : ℂ) * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) := by
    funext w; rw [wirtinger_dbar, wirtinger_dbar_map]; ring
  rw [heq]
  exact hsum.const_mul (2⁻¹ : ℂ)

/-! ### (7) The identity -/

/-- **The Laplacian through the shadow operator equals the coordinate operator**
on `C²` functions: `−ξ_{2−k}∘ξ_k = Δ_k`. Proof: unfold
`laplacianViaXi`/`xi`/`hyperbolicLaplacian`; apply (2) to strip the `2i`, (3) for the
`y^k · conj(∂_z̄ f)` product, (1ᶜ) for the `y`-power derivative, (4) for the conjugate,
(5) to turn `∂_z∂_z̄` into `∂²_x+∂²_y`, discharging differentiability side-goals with
(6); finish with `linear_combination` on the `−k·y` / `iky` coefficients. -/
theorem laplacianViaXi_eq_hyperbolicLaplacian
    (k : ℤ) (f : ℂ → ℂ) (z : ℂ) (hz : 0 < z.im) (hf : ContDiffAt ℝ 2 f z) :
    laplacianViaXi k f z = hyperbolicLaplacian k f z hz := by
  have hyne : ((z.im : ℂ)) ≠ 0 := by exact_mod_cast hz.ne'
  have hφ : DifferentiableAt ℝ (fun w : ℂ => ((w.im : ℂ)) ^ k) z :=
    (hasFDerivAt_imZpow k hz).differentiableAt
  have hwb : DifferentiableAt ℝ (wirtinger_dbar f) z :=
    differentiableAt_wirtinger_dbar hf
  have hψ : DifferentiableAt ℝ (fun w => (starRingEnd ℂ) (wirtinger_dbar f w)) z := by
    have he : (fun w => (starRingEnd ℂ) (wirtinger_dbar f w))
        = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ wirtinger_dbar f := by
      funext w; simp [Complex.conjCLE_apply]
    rw [he]; exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z hwb
  have hxi_eq : xi k f
      = fun w => (2 * I) * (((w.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_dbar f w)) := by
    funext w; rw [xi]; ring
  have hg : DifferentiableAt ℝ
      (fun w => ((w.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_dbar f w)) z := hφ.mul hψ
  have s1 : wirtinger_dbar
        (fun w => (2 * I) * (((w.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_dbar f w))) z
      = (2 * I) * wirtinger_dbar
        (fun w => ((w.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_dbar f w)) z :=
    wirtinger_dbar_const_mul (2 * I) hg
  have s2 : wirtinger_dbar
        (fun w => ((w.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_dbar f w)) z
      = wirtinger_dbar (fun w => ((w.im : ℂ)) ^ k) z * (starRingEnd ℂ) (wirtinger_dbar f z)
        + ((z.im : ℂ)) ^ k
          * wirtinger_dbar (fun w => (starRingEnd ℂ) (wirtinger_dbar f w)) z :=
    wirtinger_dbar_mul hφ hψ
  have hdbar : wirtinger_dbar (xi k f) z
      = (2 * I) * ((I * (k : ℂ) / 2 * ((z.im : ℂ)) ^ (k - 1))
            * (starRingEnd ℂ) (wirtinger_dbar f z)
          + ((z.im : ℂ)) ^ k * (starRingEnd ℂ) (wirtinger_d (wirtinger_dbar f) z)) := by
    rw [hxi_eq, s1, s2, wirtinger_dbar_imZpow k hz, wirtinger_dbar_conj hwb]
  rw [laplacianViaXi, xi, hdbar]
  simp only [map_mul, map_add, map_div₀, map_ofNat, map_intCast, Complex.conj_I,
    Complex.conj_conj, map_zpow₀, Complex.conj_ofReal]
  have e1 : (z.im : ℂ) ^ (2 - k) * (z.im : ℂ) ^ (k - 1) = (z.im : ℂ) := by
    rw [← zpow_add₀ hyne, show (2 - k) + (k - 1) = (1 : ℤ) by ring, zpow_one]
  have e2 : (z.im : ℂ) ^ (2 - k) * (z.im : ℂ) ^ k = (z.im : ℂ) * (z.im : ℂ) := by
    rw [← zpow_add₀ hyne, show (2 - k) + k = (2 : ℤ) by ring, zpow_two]
  have hwbz : wirtinger_dbar f z = ((fderiv ℝ f z) 1 + I * (fderiv ℝ f z) I) / 2 := by
    rw [wirtinger_dbar, wirtinger_dbar_map]
  have hL : -(2 * I * (z.im : ℂ) ^ (2 - k) * (2 * -I *
        (-I * (k : ℂ) / 2 * (z.im : ℂ) ^ (k - 1) * wirtinger_dbar f z
          + (z.im : ℂ) ^ k * wirtinger_d (wirtinger_dbar f) z)))
      = -2 * (I ^ 2 * I) * (k : ℂ)
          * ((z.im : ℂ) ^ (2 - k) * (z.im : ℂ) ^ (k - 1)) * wirtinger_dbar f z
        + 4 * I ^ 2 * ((z.im : ℂ) ^ (2 - k) * (z.im : ℂ) ^ k)
          * wirtinger_d (wirtinger_dbar f) z := by ring
  rw [hL, e1, e2, Complex.I_sq, hwbz, hyperbolicLaplacian,
    flatLaplacian_eq_four_wirtinger hf]
  simp only [partial_x, partial_y]
  linear_combination (k : ℂ) * (z.im : ℂ) * fderiv ℝ f z I * Complex.I_sq

/-! ### (5) Antiholomorphic chain rule `∂_z̄(g ∘ φ)` for holomorphic `φ` -/

/-- Map-level identity: an `ℝ`-linear `A` precomposed with multiplication-by-`c` scales its
antiholomorphic (`∂_z̄`) part by `conj c`: `(A c + I·A (c·I))/2 = conj c · wirtinger_dbar_map A`. -/
lemma wirtinger_dbar_map_apply (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    (A c + I * A (c * I)) / 2 = (starRingEnd ℂ) c * wirtinger_dbar_map A := by
  have hA : ∀ w : ℂ, A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A I := by
    intro w
    conv_lhs => rw [← Complex.re_add_im w]
    rw [show (w.re : ℂ) + (w.im : ℂ) * I = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I by
          simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [wirtinger_dbar_map, hA c, hA (c * I), Complex.mul_I_re, Complex.mul_I_im, hconj]
  push_cast
  linear_combination ((c.im : ℂ) * A I / 2) * Complex.I_sq

/-- **(5)** Antiholomorphic chain rule: for `φ` ℂ-differentiable at `z` (complex derivative `φ'`) and
`g` real-differentiable at `φ z`, `∂_z̄(g ∘ φ) z = conj(φ') · (∂_z̄ g)(φ z)` — a holomorphic inner map
contributes to `∂_z̄` only through `conj φ'`. -/
lemma wirtinger_dbar_comp_holo {g φ : ℂ → ℂ} {z φ' : ℂ}
    (hφ : HasDerivAt φ φ' z) (hg : DifferentiableAt ℝ g (φ z)) :
    wirtinger_dbar (g ∘ φ) z = (starRingEnd ℂ) φ' * wirtinger_dbar g (φ z) := by
  have hcomp : HasFDerivAt (g ∘ φ)
      ((fderiv ℝ g (φ z)).comp (φ' • (1 : ℂ →L[ℝ] ℂ))) z :=
    hg.hasFDerivAt.comp z hφ.complexToReal_fderiv
  rw [wirtinger_dbar, hcomp.fderiv, wirtinger_dbar_map]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  exact wirtinger_dbar_map_apply (fderiv ℝ g (φ z)) φ'

/-! ### Axiom check at build time

`#guard_msgs` matches the emitted string verbatim, so a change that widens the axiom set of
`A4_isWeaklyHarmonic_E2Star` fails the build here. -/
/-- info: 'SpectralArithmetic.HarmonicMaass.A4_isWeaklyHarmonic_E2Star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms A4_isWeaklyHarmonic_E2Star

end

end SpectralArithmetic.HarmonicMaass
