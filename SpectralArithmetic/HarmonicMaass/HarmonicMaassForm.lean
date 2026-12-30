import SpectralArithmetic.HarmonicMaass.Wirtinger
import SpectralArithmetic.HarmonicMaass.LaplacianIdentity
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The structure `HarmonicMaassForm` (weight `k`, level `Γ ≤ SL(2,ℤ)`, on `ℍ`)

`Wirtinger.lean` and `LaplacianIdentity.lean` give the differential calculus on `ℂ`: `∂_z̄ → ξ_k → Δ_k`, and
the coordinate form of the Laplacian. This file bundles "harmonic" and "modular" into one structure on the
upper half-plane.

A `HarmonicMaassForm Γ k` is a weight-`k` slash-invariant function on `ℍ` (using Mathlib's `SlashAction`
`∣[k]`) together with an extension `lift` to `ℂ` on which the differential operators act, annihilated by the
weight-`k` hyperbolic Laplacian (`IsWeaklyHarmonic`), with at most linear-exponential growth at the cusp.

**Examples in this file.**
* `E₂*` (`E2StarHMF`): modular by `E2Star_slash_action`, harmonic by `A4_isWeaklyHarmonic_E2Star`. Its shadow
  is the constant `3/π` (`E2StarHMF_shadow_eq`).
* The Eisenstein series `E_k`, `k ≥ 3` (`EkHMF`), with shadow 0.
* `1/Δ` (`OneOverDeltaHMF`), which is unbounded at the cusp, with shadow 0.

**Limits.**
* Growth is imposed at the cusp `∞` only, which is enough for level `SL(2,ℤ)`.
* Smoothness is not a field. The operators are built on `fderiv`, which is 0 where a function is not
  differentiable, so `∂_z̄ f = 0` says that `f` is holomorphic only where `f` is real-differentiable. The
  weight of the shadow is proved for real-differentiable forms.
* There is no bridge here to Mathlib's bundled `SlashInvariantForm` for the general structure.
-/

namespace SpectralArithmetic.HarmonicMaass

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Matrix.SpecialLinearGroup Complex MatrixGroups Real
open scoped ModularForm

noncomputable section

/-- A weakly **harmonic Maass form** of weight `k` and level `Γ ≤ SL(2,ℤ)`: a weight-`k`
slash-invariant function `toFun : ℍ → ℂ` whose ℂ-extension `lift` is annihilated by the weight-`k`
hyperbolic Laplacian `Δ_k` (`IsWeaklyHarmonic`). `lift_eq` pins the extension to `toFun` on
the interior of `ℍ`. -/
structure HarmonicMaassForm (Γ : Subgroup (SL(2, ℤ))) (k : ℤ) where
  /-- the underlying weight-`k` form on `ℍ` -/
  toFun : ℍ → ℂ
  /-- weight-`k` modular (slash) invariance under `Γ` -/
  slash_action_eq : ∀ γ ∈ Γ, toFun ∣[k] γ = toFun
  /-- the `ℂ → ℂ` extension on which the operators `ξ` and `Δ_k` act -/
  lift : ℂ → ℂ
  /-- the extension agrees with the form on the interior of `ℍ` -/
  lift_eq : ∀ {z : ℂ}, 0 < z.im → lift z = toFun (ofComplex z)
  /-- weight-`k` weak harmonicity: `Δ_k (lift) = 0` on `ℍ` -/
  harmonic : IsWeaklyHarmonic k lift
  /-- moderate (at most linear-exponential) growth at the cusp `∞`. This is the **harmonic-Maass**
  growth condition, not boundedness: it admits the principal parts of
  mock modular forms, which a boundedness condition would exclude.
  For level `SL(2,ℤ)` (one cusp) this single bound at `∞` suffices; general `Γ` needs all cusps. -/
  growth : ∃ a C A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖toFun z‖ ≤ C * Real.exp (a * z.im)

/-! ### The shadow map `ξ` as structure-level data (Bruinier–Funke) -/

/-- The **Bruinier–Funke shadow** of a harmonic Maass form: `ξ_k` applied to its lift. It is *derived* from
`lift`, not an independent field. By `wirtinger_dbar_shadow` it satisfies `∂_z̄ = 0` on `ℍ`, and for a
real-differentiable form it has weight `2−k`. -/
def HarmonicMaassForm.shadow {Γ : Subgroup (SL(2, ℤ))} {k : ℤ} (F : HarmonicMaassForm Γ k) :
    ℂ → ℂ := xi k F.lift

/-- **The shadow satisfies the Cauchy–Riemann equation** `∂_z̄ (ξ_k lift) = 0` on `ℍ`, for *every*
harmonic Maass form: the structural half of Bruinier–Funke. The `harmonic` field
`Δ_k F = −ξ_{2−k}(ξ_k lift) = 0` unfolds to `2i·y^{2−k}·conj(∂_z̄(ξ_k lift)) = 0`; the prefactor is a
unit on `ℍ` (`y > 0`), forcing `∂_z̄(ξ_k lift) = 0`. Where the shadow is real-differentiable this makes it
holomorphic. Its slash-invariance is `shadow_slash_eqn` below. -/
theorem HarmonicMaassForm.wirtinger_dbar_shadow {Γ : Subgroup (SL(2, ℤ))} {k : ℤ}
    (F : HarmonicMaassForm Γ k) {z : ℂ} (hz : 0 < z.im) : wirtinger_dbar F.shadow z = 0 := by
  have h := F.harmonic z hz
  rw [laplacianViaXi, neg_eq_zero, xi] at h
  have hzc : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hcoef : (2 : ℂ) * I * (z.im : ℂ) ^ (2 - k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (zpow_ne_zero _ hzc)
  rw [mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h hcoef
  · have hd : wirtinger_dbar (xi k F.lift) z = 0 := by
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    exact hd

/-- The algebra of the `ξ`-transformation, in `zpow`, `conj` and `normSq`: with
`d ≠ 0`, the shadow value at `γz` (`2i·(y/‖d‖²)^k·conj(conj(d)²·dᵏ·wb)`) equals `d^{2−k}` times the
shadow value at `z` (`2i·yᵏ·conj wb`). -/
private lemma zpow_shadow_collapse {d : ℂ} (hd : d ≠ 0) (y : ℝ) (wb : ℂ) (k : ℤ) :
    2 * Complex.I * ((y : ℂ) / (Complex.normSq d : ℂ)) ^ k *
        (starRingEnd ℂ) ((starRingEnd ℂ) d ^ 2 * d ^ k * wb)
      = d ^ (2 - k) * (2 * Complex.I * (y : ℂ) ^ k * (starRingEnd ℂ) wb) := by
  have hcd : (starRingEnd ℂ) d ≠ 0 := by simpa using hd
  have hns : (Complex.normSq d : ℂ) = d * (starRingEnd ℂ) d := (Complex.mul_conj d).symm
  have hdk : d ^ k ≠ 0 := zpow_ne_zero k hd
  have hcdk : (starRingEnd ℂ) d ^ k ≠ 0 := zpow_ne_zero k hcd
  have hkey : d ^ (2 - k) = d ^ (2 : ℕ) * (d ^ k)⁻¹ := by
    rw [zpow_sub₀ hd, div_eq_mul_inv]
    congr 1
  rw [map_mul, map_mul, map_pow, Complex.conj_conj, map_zpow₀, hns, div_zpow, mul_zpow, hkey]
  field_simp

/-- **Shadow modularity: the weight-`2−k` transformation (Bruinier–Funke).**
Pointwise: `shadow(γz) = (denom γ z)^{2−k} · shadow(z)`. Differentiates the modularity relation
`lift(γz) = (denom)^k · lift(z)` via the `∂_z̄` chain rule through the Möbius map. Needs `lift`
real-differentiable on `ℍ`, as it is for every harmonic Maass form in the usual sense. -/
theorem HarmonicMaassForm.shadow_slash_eqn {Γ : Subgroup (SL(2, ℤ))} {k : ℤ}
    (F : HarmonicMaassForm Γ k)
    (hlift : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ F.lift w)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (z : ℍ) :
    F.shadow (↑(γ • z)) = denom (γ : GL (Fin 2) ℝ) ↑z ^ (2 - k) * F.shadow ↑z := by
  set g : GL (Fin 2) ℝ := (γ : GL (Fin 2) ℝ) with hg_def
  have hdet1 : g.val.det = 1 := by
    have h : g.val = ↑(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := rfl
    rw [h]; exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).det_coe
  have hD : denom g (↑z : ℂ) ≠ 0 := denom_ne_zero g z
  have hmob : HasDerivAt (fun w : ℂ => (↑(g • ofComplex w) : ℂ)) ((denom g ↑z ^ 2)⁻¹) ↑z := by
    have h := (hasStrictDerivAt_smul (show 0 < g.val.det by rw [hdet1]; norm_num) z).hasDerivAt
    rwa [hdet1, Complex.ofReal_one, one_div] at h
  have hφz : (↑(g • ofComplex (↑z : ℂ)) : ℂ) = ↑(γ • z) := by
    rw [ofComplex_apply]; exact congrArg _ (ModularGroup.sl_moeb γ z).symm
  have hchain : wirtinger_dbar (F.lift ∘ fun w : ℂ => (↑(g • ofComplex w) : ℂ)) ↑z
      = (starRingEnd ℂ) ((denom g ↑z ^ 2)⁻¹) * wirtinger_dbar F.lift (↑(γ • z)) := by
    have h := wirtinger_dbar_comp_holo hmob (by rw [hφz]; exact hlift _ (γ • z).im_pos)
    rwa [hφz] at h
  have hdd : HasDerivAt (denom g) (g 1 0 : ℂ) ↑z := by
    have h : HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) ((g 1 0 : ℂ) * 1) ↑z :=
      ((hasDerivAt_id (↑z : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
    rw [mul_one] at h
    exact h
  have hddk := HasDerivAt.comp (↑z : ℂ) (hasDerivAt_zpow k (denom g ↑z) (Or.inl hD)) hdd
  have hdk_R : DifferentiableAt ℝ (fun w : ℂ => denom g w ^ k) ↑z :=
    hddk.complexToReal_fderiv.differentiableAt
  have hdk_C : DifferentiableAt ℂ (fun w : ℂ => denom g w ^ k) ↑z := hddk.differentiableAt
  have hmod_ev : (F.lift ∘ fun w : ℂ => (↑(g • ofComplex w) : ℂ))
      =ᶠ[nhds (↑z : ℂ)] (fun w : ℂ => denom g w ^ k * F.lift w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
    have hwofc : ofComplex w = (⟨w, hw⟩ : ℍ) := ofComplex_apply_of_im_pos hw
    have hsmul : (g • ofComplex w : ℍ) = γ • (⟨w, hw⟩ : ℍ) := by
      rw [hwofc]; exact (ModularGroup.sl_moeb γ ⟨w, hw⟩).symm
    have hmod := (slash_action_eq'_iff k F.toFun γ ⟨w, hw⟩).mp
      (congrFun (F.slash_action_eq γ hγ) ⟨w, hw⟩)
    simp only [Function.comp_apply]
    rw [hsmul, F.lift_eq (γ • (⟨w, hw⟩ : ℍ)).im_pos, ofComplex_apply, hmod, F.lift_eq hw, hwofc]
    congr 2
  have hLHS : wirtinger_dbar (F.lift ∘ fun w : ℂ => (↑(g • ofComplex w) : ℂ)) ↑z
      = denom g ↑z ^ k * wirtinger_dbar F.lift ↑z := by
    rw [wirtinger_dbar, hmod_ev.fderiv_eq, ← wirtinger_dbar,
        wirtinger_dbar_mul hdk_R (hlift _ z.im_pos),
        wirtinger_dbar_eq_zero_of_differentiableAt hdk_C, zero_mul, zero_add]
  have hsol : wirtinger_dbar F.lift (↑(γ • z))
      = (starRingEnd ℂ) (denom g ↑z) ^ 2 * denom g ↑z ^ k * wirtinger_dbar F.lift ↑z := by
    rw [hLHS, map_inv₀, map_pow] at hchain
    have h := hchain.symm
    rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 (by simpa using hD))] at h
    rw [h]; ring
  have himR : (γ • z).im = z.im / Complex.normSq (denom g ↑z) :=
    ModularGroup.im_smul_eq_div_normSq γ z
  have himC : (((↑(γ • z) : ℂ)).im : ℂ) = (z.im : ℂ) / (Complex.normSq (denom g ↑z) : ℂ) := by
    rw [UpperHalfPlane.coe_im, himR]; push_cast; ring
  simp only [HarmonicMaassForm.shadow, xi]
  rw [hsol, himC, UpperHalfPlane.coe_im]
  exact zpow_shadow_collapse hD z.im (wirtinger_dbar F.lift ↑z) k

/-- The shadow as a function `ℍ → ℂ`, so that the weight-`2−k` slash action applies to it. -/
def HarmonicMaassForm.shadowH {Γ : Subgroup (SL(2, ℤ))} {k : ℤ} (F : HarmonicMaassForm Γ k) :
    ℍ → ℂ := fun z => F.shadow ↑z

/-- **Shadow modularity, slash form (Bruinier–Funke).** The shadow is a
weight-`2−k` slash-invariant form: `shadowH ∣[2−k] γ = shadowH`. Packages `shadow_slash_eqn` via
`slash_action_eq'_iff`. -/
theorem HarmonicMaassForm.shadowH_slash {Γ : Subgroup (SL(2, ℤ))} {k : ℤ}
    (F : HarmonicMaassForm Γ k)
    (hlift : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℝ F.lift w)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) : F.shadowH ∣[(2 - k)] γ = F.shadowH := by
  funext z
  rw [slash_action_eq'_iff, HarmonicMaassForm.shadowH, HarmonicMaassForm.shadowH,
    F.shadow_slash_eqn hlift hγ z]
  congr 2

/-! ### Example: `E₂*` -/

/-- **Global weight-2 modular invariance of E₂***:
`E₂* ∣[2] γ = E₂*` for all `γ ∈ SL(2,ℤ)`.
Mathlib's `E2_slash_action` gives the anomaly `E₂ ∣[2] γ = E₂ − (1/2ζ₂)·D2 γ`; the term
`−3/(π·Im τ)` has the matching anomaly. This is the global version of the cancellation
`z² − ‖z‖² = 2i·z·Im z` in `E2Star_S_transform`. -/
theorem E2Star_slash_action (γ : SL(2, ℤ)) : E2Star ∣[(2 : ℤ)] γ = E2Star := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | one => simp only [SlashAction.slash_one]
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · -- S case: `E2Star ∣[2] S = E2Star`, from the proven `E2Star_S_transform` (`denom S z = z`)
      ext z
      have hz : (z : ℂ) ≠ 0 := z.ne_zero
      have hd : denom ModularGroup.S z = (z : ℂ) := ModularGroup.denom_S z
      rw [SL_slash_apply, E2Star_S_transform, hd]
      field_simp
    · -- T case: `E2Star ∣[2] T = E2Star`. `denom T z = 1`; E₂'s T-periodicity from
      -- `E2_slash_action T` + `D2_T = 0`; the shadow is T-invariant (`Im` unchanged).
      have hE2T : E2 ∣[(2 : ℤ)] ModularGroup.T = E2 := by
        rw [E2_slash_action, D2_T, smul_zero, sub_zero]
      ext z
      have hdT : denom ModularGroup.T z = 1 := by rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
      have hE : E2 (ModularGroup.T • z) = E2 z := by
        have h := congrFun hE2T z
        rw [SL_slash_apply, hdT] at h
        simpa using h
      have him : (ModularGroup.T • z).im = z.im := by rw [modular_T_smul]; simp
      rw [SL_slash_apply, hdT]
      simp only [E2Star, hE, him]
      ring
  | mul g h _ _ ig ih =>
    rw [SlashAction.slash_mul, ig, ih]
  | inv g _ ig =>
    have h1 : E2Star ∣[(2 : ℤ)] g⁻¹ = (E2Star ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] g⁻¹ := by rw [ig]
    rw [h1, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

/-- **Boundedness at the cusp.** A `q`-series `∑ₙ aₙ·qⁿ` (indexed over `ℕ+`) is dominated
in norm by its majorant series `∑ₙ ‖aₙ‖·rⁿ` whenever `‖q‖ ≤ r`. Instantiated at `q = 𝕢 z` and
`r = exp(-2πA)`, the hypothesis `Summable (n ↦ ‖aₙ‖·rⁿ)` is exactly *subexponential* coefficient
growth at height `A`, and the conclusion is a `z`-uniform bound on `{Im ≥ A}` — hence moderate
growth (`a = 0`). It covers every `HarmonicMaassForm` **without** a principal part: `E₂*`, `Eₖ`, and the
holomorphic parts of mock modular forms, whose coefficients are still summable against any
`exp(-2πAn)`. -/
theorem norm_tsum_qpow_le {a : ℕ+ → ℂ} {q : ℂ} {r : ℝ} (hq : ‖q‖ ≤ r)
    (hsum : Summable fun n : ℕ+ => ‖a n‖ * r ^ (n : ℕ)) :
    ‖∑' n : ℕ+, a n * q ^ (n : ℕ)‖ ≤ ∑' n : ℕ+, ‖a n‖ * r ^ (n : ℕ) := by
  have hmaj : ∀ n : ℕ+, ‖a n * q ^ (n : ℕ)‖ ≤ ‖a n‖ * r ^ (n : ℕ) := by
    intro n
    rw [norm_mul, norm_pow]
    gcongr
  have hsum_norm : Summable (fun n : ℕ+ => ‖a n * q ^ (n : ℕ)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hmaj hsum
  calc ‖∑' n : ℕ+, a n * q ^ (n : ℕ)‖
      ≤ ∑' n : ℕ+, ‖a n * q ^ (n : ℕ)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ+, ‖a n‖ * r ^ (n : ℕ) := hsum_norm.tsum_le_tsum hmaj hsum

/-- **E₂* has moderate growth at the cusp** — in fact bounded (`a = 0`). The holomorphic core has
the q-expansion `E₂ = 1 − 24·∑ₙ σ₁(n) qⁿ` (Mathlib's `G2_eq_tsum_cexp` for the quasi-modular `G2`,
normalised by `E2 = G2/(2ζ(2))`), whose tail is bounded on `{Im ≥ 1}` by the cusp engine
`norm_tsum_qpow_le` with majorant `∑ₙ σ₁(n)·exp(-2πn)` (summable via `σ₁(n) ≤ n²`); the shadow
`−3/(π·Im τ)` is bounded by `3/π` there. -/
theorem E2Star_growth :
    ∃ a C A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖E2Star z‖ ≤ C * Real.exp (a * z.im) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set r : ℝ := Real.exp (-(2 * π)) with hr_def
  have hr0 : (0 : ℝ) ≤ r := (Real.exp_pos _).le
  have hr_lt : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0, hr_def, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hbase : Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ 2 * r ^ (n : ℕ)) := by
    exact (summable_pow_mul_geometric_of_norm_lt_one 2 hr_lt).comp_injective PNat.coe_injective
  have hsum_maj : Summable (fun n : ℕ+ => ‖(ArithmeticFunction.sigma 1 n : ℂ)‖ * r ^ (n : ℕ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
    rw [Complex.norm_natCast]
    gcongr
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 (n : ℕ)
  refine ⟨0, 1 + 24 * (∑' n : ℕ+, ‖(ArithmeticFunction.sigma 1 n : ℂ)‖ * r ^ (n : ℕ)) + 3 / π, 1,
    fun z hz => ?_⟩
  set M : ℝ := ∑' n : ℕ+, ‖(ArithmeticFunction.sigma 1 n : ℂ)‖ * r ^ (n : ℕ) with hM_def
  rw [zero_mul, Real.exp_zero, mul_one]
  set S : ℂ := ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
    Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ)) ^ (n : ℕ) with hS_def
  have hqnorm : ‖Complex.exp (2 * (π : ℂ) * Complex.I * (z : ℂ))‖ ≤ r := by
    rw [Complex.norm_exp, hr_def, Real.exp_le_exp]
    have hre : (2 * (π : ℂ) * Complex.I * (z : ℂ)).re = -(2 * π) * z.im := by
      simp [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [hre]
    nlinarith [Real.pi_pos, hz]
  have hS : ‖S‖ ≤ M := by
    rw [hS_def, hM_def]
    exact norm_tsum_qpow_le (a := fun n => (ArithmeticFunction.sigma 1 n : ℂ)) hqnorm hsum_maj
  have hE2 : E2 z = 1 - 24 * S := by
    rw [hS_def, E2_apply, G2_eq_tsum_cexp, riemannZeta_two]
    field_simp
    ring
  have h0 : (0 : ℝ) < z.im := z.im_pos
  have hshadow : ‖(3 : ℂ) / ((π : ℂ) * (z.im : ℂ))‖ ≤ 3 / π := by
    have heq : ‖(3 : ℂ) / ((π : ℂ) * (z.im : ℂ))‖ = 3 / (π * z.im) := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg h0.le]
      norm_num
    rw [heq]
    gcongr
    exact le_mul_of_one_le_right Real.pi_pos.le hz
  have hb1 : ‖(1 : ℂ) - 24 * S‖ ≤ 1 + 24 * M := by
    calc ‖(1 : ℂ) - 24 * S‖ ≤ ‖(1 : ℂ)‖ + ‖(24 : ℂ) * S‖ := norm_sub_le _ _
      _ = 1 + 24 * ‖S‖ := by rw [norm_mul]; norm_num
      _ ≤ 1 + 24 * M := by gcongr
  calc ‖E2Star z‖
      = ‖(1 - 24 * S) - (3 : ℂ) / ((π : ℂ) * (z.im : ℂ))‖ := by rw [E2Star, hE2]
    _ ≤ ‖(1 : ℂ) - 24 * S‖ + ‖(3 : ℂ) / ((π : ℂ) * (z.im : ℂ))‖ := norm_sub_le _ _
    _ ≤ (1 + 24 * M) + 3 / π := add_le_add hb1 hshadow

/-- **E₂* is a harmonic Maass form.**
Modular: `E2Star_slash_action`. Harmonic: `A4_isWeaklyHarmonic_E2Star`.
Lift: `E2Starℂ`, with `E2Starℂ_eq`. -/
def E2StarHMF : HarmonicMaassForm (⊤ : Subgroup (SL(2, ℤ))) 2 where
  toFun := E2Star
  slash_action_eq := fun γ _ => E2Star_slash_action γ
  lift := E2Starℂ
  lift_eq := fun hz => E2Starℂ_eq hz
  harmonic := A4_isWeaklyHarmonic_E2Star
  growth := E2Star_growth

/-- **The shadow of E₂* is the constant `3/π`**, a modular form of weight `2−2 = 0`
(from `xi_E2Starℂ_eq_const`). A nonzero shadow is what distinguishes
`E2StarHMF` from the holomorphic `EkHMF`. -/
theorem E2StarHMF_shadow_eq {z : ℂ} (hz : 0 < z.im) : E2StarHMF.shadow z = 3 / (π : ℂ) :=
  xi_E2Starℂ_eq_const hz

/-! ### Example: the Eisenstein series `E_k`, `k ≥ 3`, with shadow 0 -/

/-- **The level-1 Eisenstein series `E_k` (`k ≥ 3`) is a harmonic Maass form.**
It is holomorphic (`ModularFormClass.holo`) and bounded at the
cusp (`ModularFormClass.bdd_at_infty`), so its shadow is zero
(`ξ_k = 0`, harmonic via `isWeaklyHarmonic_of_holo`) and it has `a = 0` growth. This is the inclusion of
holomorphic modular forms into harmonic Maass forms, for `E_k`. -/
def EkHMF (k : ℤ) (hk : 3 ≤ k) : HarmonicMaassForm (⊤ : Subgroup (SL(2, ℤ))) k where
  toFun := (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1) : ℍ → ℂ)
  slash_action_eq := fun γ _ => by
    funext z
    have hγ : γ ∈ CongruenceSubgroup.Gamma 1 := by
      rw [CongruenceSubgroup.Gamma_one_top]; exact Subgroup.mem_top γ
    rw [slash_action_eq'_iff]
    simpa [ModularGroup.denom_apply] using
      SlashInvariantForm.slash_action_eqn_SL'' (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1))
        hγ z
  lift := (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1) : ℍ → ℂ) ∘ ofComplex
  lift_eq := fun _ => rfl
  harmonic := isWeaklyHarmonic_of_holo fun w hw => by
    have h := UpperHalfPlane.mdifferentiableAt_iff.mp
      ((ModularFormClass.holo (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1))) ⟨w, hw⟩)
    simpa [Function.comp] using h
  growth := by
    have hb : IsBoundedAtImInfty (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1) : ℍ → ℂ) :=
      ModularFormClass.bdd_at_infty _
    obtain ⟨C, hC⟩ := hb.bound
    rw [Filter.eventually_iff, UpperHalfPlane.atImInfty_mem] at hC
    obtain ⟨A, hA⟩ := hC
    exact ⟨0, C, A, fun z hz => by simpa using hA z hz⟩

/-- `E_k` has **identically zero shadow** on `ℍ`, being holomorphic. This is stronger than the general
`wirtinger_dbar_shadow`, which gives only `∂_z̄ shadow = 0`. -/
theorem EkHMF_shadow_eq_zero (k : ℤ) (hk : 3 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    (EkHMF k hk).shadow z = 0 := by
  have hdiff : DifferentiableAt ℂ (EkHMF k hk).lift z := by
    have h : DifferentiableAt ℂ
        ((eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1) : ℍ → ℂ) ∘ ofComplex) z := by
      have h0 := UpperHalfPlane.mdifferentiableAt_iff.mp
        ((ModularFormClass.holo (eisensteinSeriesMF (N := 1) hk (0 : Fin 2 → ZMod 1))) ⟨z, hz⟩)
      simpa [Function.comp] using h0
    exact h
  rw [HarmonicMaassForm.shadow, xi, wirtinger_dbar_eq_zero_of_differentiableAt hdiff, map_zero,
    mul_zero]

/-! ### Example: `1/Δ`, unbounded at the cusp, with shadow 0 -/

/-- `Δ ∣[12] γ = Δ` for **all** `γ ∈ SL(2,ℤ)`, by generator induction from the `S`- and
`T`-invariance (`discriminant_S_invariant`, `discriminant_T_invariant`). -/
theorem delta_slash (γ : SL(2, ℤ)) : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | one => simp only [SlashAction.slash_one]
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ModularForm.discriminant_S_invariant
    · exact ModularForm.discriminant_T_invariant
  | mul g h _ _ ig ih => rw [SlashAction.slash_mul, ig, ih]
  | inv g _ ig =>
    have h1 : ModularForm.discriminant ∣[(12 : ℤ)] g⁻¹
        = (ModularForm.discriminant ∣[(12 : ℤ)] g) ∣[(12 : ℤ)] g⁻¹ := by rw [ig]
    rw [h1, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

/-- `1/Δ`, the canonical weakly holomorphic modular form of weight `−12` (a pole at the cusp). -/
def oneOverDelta : ℍ → ℂ := fun z => (ModularForm.discriminant z)⁻¹

/-- `1/Δ` is weight-`−12` slash-invariant — from `delta_slash`. -/
theorem oneOverDelta_slash (γ : SL(2, ℤ)) : oneOverDelta ∣[(-12 : ℤ)] γ = oneOverDelta := by
  funext z
  have hd := (slash_action_eq'_iff 12 ModularForm.discriminant γ z).mp (congrFun (delta_slash γ) z)
  rw [slash_action_eq'_iff]
  show (ModularForm.discriminant (γ • z))⁻¹ = _
  rw [hd, mul_inv]
  congr 1

/-- `1/Δ` lifted to `ℂ` is holomorphic on the open upper half-plane (`Δ` holomorphic, `Δ ≠ 0`). -/
theorem oneOverDelta_lift_holo {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (oneOverDelta ∘ ofComplex) w := by
  have key : DifferentiableAt ℂ (fun v : ℂ => ((ModularForm.eta v) ^ 24)⁻¹) w :=
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 24).inv
      (pow_ne_zero 24 (eta_ne_zero hw))
  apply key.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with v hv
  simp only [Function.comp_apply, oneOverDelta, ModularForm.discriminant, ofComplex_apply_of_im_pos hv,
    UpperHalfPlane.coe_mk]

/-- **Classical product lower bound** `∏(1−aₙ) ≥ 1 − ∑aₙ` (`aₙ ∈ [0,1]`, summable). Not in Mathlib
(only the algebraic `tprod_one_sub_ordered`). Finset induction + limit passing. -/
theorem one_sub_tsum_le_tprod_one_sub {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    (hs : Summable a) (hm : Multipliable (fun n => 1 - a n)) :
    1 - ∑' n, a n ≤ ∏' n, (1 - a n) := by
  have hfin : ∀ s : Finset ℕ, 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have h1 : (1 - a j) * (1 - ∑ i ∈ s, a i) ≤ (1 - a j) * ∏ i ∈ s, (1 - a i) :=
        mul_le_mul_of_nonneg_left ih (by linarith [ha1 j])
      nlinarith [ha0 j, Finset.sum_nonneg (fun i (_ : i ∈ s) => ha0 i), h1]
  exact le_of_tendsto_of_tendsto' (hs.hasSum.const_sub 1) hm.hasProd hfin

/-- Monotonicity of an infinite product of **nonnegative reals** (the multiplicative `tprod_le_tprod`
needs `IsOrderedMonoid ℝ`, which fails); Finset version + limit. -/
theorem tprod_le_tprod_nonneg {f g : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ g n)
    (hf : Multipliable f) (hg : Multipliable g) : ∏' n, f n ≤ ∏' n, g n :=
  le_of_tendsto_of_tendsto' hf.hasProd hg.hasProd
    (fun _ => Finset.prod_le_prod₀ (fun i _ => h0 i) (fun i _ => h i))

/-- **`1/Δ` has linear-exponential growth at the cusp**, with `a = 2π > 0`.
`‖Δ‖ ≥ (1/2)²⁴·e^{−2πy}` for `y ≥ 1`, from `Δ = q·∏(1−qⁿ)²⁴` (`discriminant_eq_q_prod`), the product lower
bound `one_sub_tsum_le_tprod_one_sub`, and the geometric cusp-sum `∑‖qⁿ⁺¹‖ ≤ 1/2`. -/
theorem oneOverDelta_growth :
    ∃ a C A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖oneOverDelta z‖ ≤ C * Real.exp (a * z.im) := by
  refine ⟨2 * π, 2 ^ 24, 1, fun z hz => ?_⟩
  -- `r = ‖q‖ = exp(−2πy)`, with `r ≤ 1/3` for `y ≥ 1`
  have hqnorm : ‖Complex.exp (2 * π * I * (z : ℂ))‖ = Real.exp (-(2 * π) * z.im) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  set r : ℝ := Real.exp (-(2 * π) * z.im) with hr_def
  have hr0 : (0 : ℝ) < r := Real.exp_pos _
  have hexp3 : (3 : ℝ) ≤ Real.exp (2 * π) :=
    calc (3 : ℝ) = 2 + 1 := by norm_num
    _ ≤ Real.exp 2 := Real.add_one_le_exp 2
    _ ≤ Real.exp (2 * π) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
  have hr13 : r ≤ 1 / 3 := by
    rw [hr_def]
    calc Real.exp (-(2 * π) * z.im) ≤ Real.exp (-(2 * π)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hz])
      _ = (Real.exp (2 * π))⁻¹ := by rw [Real.exp_neg]
      _ ≤ (3 : ℝ)⁻¹ := by gcongr
      _ = 1 / 3 := by norm_num
  have hr1 : r ≤ 1 := by linarith
  have heq : ∀ n, ‖eta_q n (z : ℂ)‖ = r * r ^ n := fun n => by
    rw [eta_q_eq_pow, norm_pow, hqnorm, pow_succ']
  have hle1 : ∀ n, ‖eta_q n (z : ℂ)‖ ≤ 1 := fun n => by
    rw [heq]; exact mul_le_one₀ hr1 (by positivity) (pow_le_one₀ hr0.le hr1)
  have hsummable : Summable (fun n => ‖eta_q n (z : ℂ)‖) := by simpa using summable_eta_q z
  have hsum_le : ∑' n, ‖eta_q n (z : ℂ)‖ ≤ 1 / 2 := by
    rw [tsum_congr heq, tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hM1 : Multipliable (fun n => 1 - eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using
      Complex.multipliable_one_add_of_summable ((summable_eta_q z).of_norm)
  have hM2 : Multipliable (fun n => ‖1 - eta_q n (z : ℂ)‖) := hM1.norm
  have hM3 : Multipliable (fun n => 1 - ‖eta_q n (z : ℂ)‖) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsummable.neg
  have hP : (1 : ℝ) / 2 ≤ ∏' n, ‖1 - eta_q n (z : ℂ)‖ := by
    have h1 : (1 : ℝ) - ∑' n, ‖eta_q n (z : ℂ)‖ ≤ ∏' n, (1 - ‖eta_q n (z : ℂ)‖) :=
      one_sub_tsum_le_tprod_one_sub (a := fun n => ‖eta_q n (z : ℂ)‖) (fun n => norm_nonneg _)
        hle1 hsummable hM3
    have h2 : ∏' n, (1 - ‖eta_q n (z : ℂ)‖) ≤ ∏' n, ‖1 - eta_q n (z : ℂ)‖ :=
      tprod_le_tprod_nonneg (fun n => by linarith [hle1 n])
        (fun n => by simpa using norm_sub_norm_le (1 : ℂ) (eta_q n (z : ℂ))) hM3 hM2
    linarith [h1, h2, hsum_le]
  have hΔ : ‖ModularForm.discriminant z‖
      = Real.exp (-(2 * π) * z.im) * (∏' n, ‖1 - eta_q n (z : ℂ)‖) ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod, norm_mul]
    congr 1
    · rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im]; norm_num
    · rw [hM1.tprod_pow, norm_pow, hM1.norm_tprod]
  have hΔlow : Real.exp (-(2 * π) * z.im) * (1 / 2 : ℝ) ^ 24 ≤ ‖ModularForm.discriminant z‖ := by
    rw [hΔ]; gcongr
  have hLpos : (0 : ℝ) < Real.exp (-(2 * π) * z.im) * (1 / 2 : ℝ) ^ 24 := by positivity
  rw [oneOverDelta, norm_inv,
    show (2 : ℝ) ^ 24 * Real.exp (2 * π * z.im)
        = (Real.exp (-(2 * π) * z.im) * (1 / 2 : ℝ) ^ 24)⁻¹ by
      rw [mul_inv, ← Real.exp_neg, show -(-(2 * π) * z.im) = 2 * π * z.im by ring,
        show ((1 / 2 : ℝ) ^ 24)⁻¹ = 2 ^ 24 by norm_num]; ring]
  simp only [← one_div]
  exact one_div_le_one_div_of_le hLpos hΔlow

/-- **`1/Δ` is a harmonic Maass form**, unbounded at the cusp (`a = 2π > 0`): weakly holomorphic of weight
`−12`, modular, harmonic, with linear-exponential cusp growth (`oneOverDelta_growth`). Its shadow is 0,
since it is holomorphic. -/
def OneOverDeltaHMF : HarmonicMaassForm (⊤ : Subgroup (SL(2, ℤ))) (-12) where
  toFun := oneOverDelta
  slash_action_eq := fun γ _ => oneOverDelta_slash γ
  lift := oneOverDelta ∘ ofComplex
  lift_eq := fun _ => rfl
  harmonic := isWeaklyHarmonic_of_holo fun _ hw => oneOverDelta_lift_holo hw
  growth := oneOverDelta_growth

/-- `1/Δ`'s shadow vanishes identically (it is holomorphic). -/
theorem OneOverDeltaHMF_shadow_eq_zero {z : ℂ} (hz : 0 < z.im) :
    OneOverDeltaHMF.shadow z = 0 := by
  have hdiff : DifferentiableAt ℂ OneOverDeltaHMF.lift z := oneOverDelta_lift_holo hz
  rw [HarmonicMaassForm.shadow, xi, wirtinger_dbar_eq_zero_of_differentiableAt hdiff, map_zero,
    mul_zero]

/-- The shadow of `1/Δ`, as a function on `ℍ`, is `0`. -/
theorem OneOverDeltaHMF_shadowH_eq_zero : OneOverDeltaHMF.shadowH = 0 := by
  funext z
  simp only [HarmonicMaassForm.shadowH, Pi.zero_apply]
  exact OneOverDeltaHMF_shadow_eq_zero z.im_pos

/-! ### Weakly holomorphic modular forms, by clearing the pole with a power of `Δ` -/

/-- **Weakly holomorphic modular form (`M^!_k`).** Membership is stated by clearing the pole:
`f ∈ M^!_k` iff for some `N` the product `Δ^N · f` is a
holomorphic `ModularForm` of weight `k + 12N`. (`Δ` is a weight-12 cusp form, nonvanishing on `ℍ`
with a simple zero at the cusp, so `M^!_k = ⋃_N Δ^{-N}·M_{k+12N}`.) The shadow `ξ_k f` of a harmonic Maass form
`f` of weight `k` with exponential growth at the cusp has weight `2 − k` and need only lie in this space. -/
def IsWeaklyHolomorphicForm (Γ : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ (N : ℕ) (m : ℤ) (F : ModularForm Γ m),
    m = k + 12 * (N : ℤ) ∧ ⇑F = fun z => ModularForm.discriminant z ^ N * f z

/-- `M_k ⊆ M^!_k`: every modular form is weakly holomorphic (take `N = 0`). -/
theorem isWeaklyHolomorphicForm_of_modularForm {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm Γ k) : IsWeaklyHolomorphicForm Γ k ⇑f :=
  ⟨0, k, f, by simp, by ext z; simp⟩

/-- The shadow of `1/Δ` lies in `M^!_{14}` (`= M^!_{2−k}` for `k = −12`), because it is `0`. The interesting case, a
form with a *nonzero* weakly holomorphic shadow, is not treated here. -/
theorem OneOverDeltaHMF_shadow_isWeaklyHolomorphic (Γ : Subgroup (GL (Fin 2) ℝ)) :
    IsWeaklyHolomorphicForm Γ 14 OneOverDeltaHMF.shadowH :=
  ⟨0, 14, 0, by simp, by rw [OneOverDeltaHMF_shadowH_eq_zero]; ext z; simp⟩

end

end SpectralArithmetic.HarmonicMaass
