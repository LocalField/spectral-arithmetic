import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-! # EntropicUncertaintyReal — `H(|φ|²) + H(|𝓕φ|²) ≥ log(e/2)` on `ℝ`, from sharp Hausdorff–Young

For a Schwartz function `φ : 𝓢(ℝ, ℂ)` with `∫ ‖φ‖² = 1`, and Mathlib's unitary Fourier transform
`𝓕 φ ξ = ∫ e^{−2πi xξ} φ x`, the Shannon (differential) entropies of the probability densities `|φ|²` and
`|𝓕φ|²` satisfy the Hirschman–Beckner inequality

  `log (e / 2) ≤ H(|φ|²) + H(|𝓕φ|²)`,   `H(ρ) = ∫ negMulLog ρ`,

**provided** the sharp Hausdorff–Young (Babenko–Beckner) inequality holds for `φ` at every `1 < p < 2`. That
hypothesis is explicit (`hBB`), and this file proves the entropic step only. Google DeepMind's formal-papers
library proves the sharp inequality (`SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst`);
`becknerConst` below is the same formula as its `becknerYoungConst`.

## The proof (Hirschman's derivative at `p = 2`)

`Φ(p) = (1 − 1/p) log ∫‖𝓕φ‖^{p'} − (1/p) log ∫‖φ‖^p − log A_p`, `p' = p/(p−1)`. Sharp Hausdorff–Young gives
`Φ ≤ 0` on `(1, 2)`; Plancherel gives `Φ(2) = 0`; so `Φ'(2) ≥ 0` (L4). With L1 (differentiation under the
integral, dominated by `2‖φ‖ + ‖φ‖^{7/2}`) and L3 (`(log A_p)'(2) = (1 − log 2)/4`),
`Φ'(2) = ¼ (H(|φ|²) + H(|𝓕φ|²) − (1 − log 2))`.

Equality holds at `g = 2^{1/4} e^{−πx²}` (`entropy_sum_gaussL2`), at the level of functions. `|g|²` is
Mathlib's `gaussianPDFReal 0 (1/(4π))`; its entropy comes from `variance_fun_id_gaussianReal`.
-/

namespace SpectralArithmetic.Analysis

open MeasureTheory Filter Topology SchwartzMap
open scoped FourierTransform

noncomputable section

/-! ## §0 The constant -/

/-- Beckner's sharp Hausdorff–Young constant `A_p = (p^{1/p} / p'^{1/p'})^{1/2}`, `p' = p/(p−1)`.
Same formula as PaperLib's `becknerYoungConst`. -/
def becknerConst (p : ℝ) : ℝ := Real.sqrt (p ^ (1 / p) / (p / (p - 1)) ^ (1 - 1 / p))

/-- `log A_p`, written without square roots or powers. -/
def logBecknerConst (p : ℝ) : ℝ := 2⁻¹ * (p⁻¹ * Real.log p - (1 - p⁻¹) * Real.log (p / (p - 1)))

theorem log_becknerConst {p : ℝ} (hp : 1 < p) : Real.log (becknerConst p) = logBecknerConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have hnum : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp0 _
  have hden : 0 < (p / (p - 1)) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hq0 _
  rw [becknerConst, Real.log_sqrt (div_pos hnum hden).le, Real.log_div hnum.ne' hden.ne',
    Real.log_rpow hp0, Real.log_rpow hq0, logBecknerConst, one_div]
  ring

theorem becknerConst_pos {p : ℝ} (hp : 1 < p) : 0 < becknerConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  exact Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq0 _))

/-- **L3.** `(log A_p)'(2) = (1 − log 2)/4`. -/
theorem hasDerivAt_logBecknerConst :
    HasDerivAt logBecknerConst ((1 - Real.log 2) / 4) 2 := by
  have h1 : HasDerivAt (fun p : ℝ => p⁻¹) _ 2 := (hasDerivAt_id' (2 : ℝ)).inv (by norm_num)
  have h2 : HasDerivAt Real.log (2 : ℝ)⁻¹ 2 := Real.hasDerivAt_log (by norm_num)
  have h3 := (hasDerivAt_id' (2 : ℝ)).div ((hasDerivAt_id' (2 : ℝ)).sub_const 1) (by norm_num)
  have h4 := h3.log (by norm_num)
  have h5 := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).sub h1
  have h := ((h1.mul h2).sub (h5.mul h4)).const_mul (2⁻¹ : ℝ)
  have h' : HasDerivAt logBecknerConst _ 2 := h
  refine h'.congr_deriv ?_
  simp only [Pi.div_apply, Pi.sub_apply]
  norm_num
  ring

/-! ## §1 The pointwise domination -/

/-- For `0 ≤ t` and `3/2 ≤ p ≤ 5/2`: `t^p |log t| ≤ 2t + t^{7/2}`. -/
theorem rpow_mul_abs_log_le {t p : ℝ} (ht : 0 ≤ t) (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 5 / 2) :
    t ^ p * |Real.log t| ≤ 2 * t + t ^ (7 / 2 : ℝ) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp only [Real.log_zero, abs_zero, mul_zero]
    positivity
  have h72 : 0 ≤ t ^ (7 / 2 : ℝ) := Real.rpow_nonneg ht _
  rcases le_or_gt t 1 with ht1 | ht1
  · have hA : t ^ p ≤ t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hp1
    have hB := Real.abs_log_mul_self_rpow_lt t (1 / 2) ht0 ht1 (by norm_num)
    rw [one_div_one_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _)] at hB
    have hsplit : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    calc t ^ p * |Real.log t| ≤ t ^ (3 / 2 : ℝ) * |Real.log t| :=
          mul_le_mul_of_nonneg_right hA (abs_nonneg _)
      _ = t * (|Real.log t| * t ^ (1 / 2 : ℝ)) := by rw [hsplit]; ring
      _ ≤ t * 2 := mul_le_mul_of_nonneg_left hB.le ht0.le
      _ ≤ 2 * t + t ^ (7 / 2 : ℝ) := by linarith
  · have hA : t ^ p ≤ t ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hp2
    have hlog : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
      linarith [Real.log_le_sub_one_of_pos ht0]
    have hsplit : t ^ (7 / 2 : ℝ) = t ^ (5 / 2 : ℝ) * t := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    calc t ^ p * |Real.log t| ≤ t ^ (5 / 2 : ℝ) * t :=
          mul_le_mul hA hlog (abs_nonneg _) (Real.rpow_nonneg ht _)
      _ = t ^ (7 / 2 : ℝ) := hsplit.symm
      _ ≤ 2 * t + t ^ (7 / 2 : ℝ) := by linarith

/-! ## §2 The `L^p` mass and its derivative at `p = 2` (L1) -/

/-- `N_ψ(p) = ∫ ‖ψ x‖ ^ p`. -/
def lpMass (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) : ℝ := ∫ x, ‖ψ x‖ ^ p

theorem integrable_norm_rpow (ψ : 𝓢(ℝ, ℂ)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => ‖ψ x‖ ^ r) := by
  have h := (ψ.memLp (ENNReal.ofReal r)).integrable_norm_rpow
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hr.le] using h

/-- **L1.** `N_ψ'(2) = ∫ ‖ψ‖² log ‖ψ‖`, and that integrand is integrable. -/
theorem hasDerivAt_lpMass_two (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) ∧
      HasDerivAt (lpMass ψ) (∫ x, ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) 2 := by
  have hs : Set.Icc (3 / 2 : ℝ) (5 / 2) ∈ 𝓝 (2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmeas : Measurable fun x => ‖ψ x‖ := ψ.continuous.measurable.norm
  have hbound_int : Integrable (fun x => 2 * ‖ψ x‖ + ‖ψ x‖ ^ (7 / 2 : ℝ)) :=
    (ψ.integrable.norm.const_mul 2).add (integrable_norm_rpow ψ (by norm_num))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (p : ℝ) (x : ℝ) => ‖ψ x‖ ^ p)
    (F' := fun (p : ℝ) (x : ℝ) => ‖ψ x‖ ^ p * Real.log ‖ψ x‖)
    (bound := fun x => 2 * ‖ψ x‖ + ‖ψ x‖ ^ (7 / 2 : ℝ)) hs
    (Filter.Eventually.of_forall fun p => (hmeas.pow_const p).aestronglyMeasurable)
    (integrable_norm_rpow ψ (by norm_num))
    ((hmeas.pow_const (2 : ℝ)).mul (Real.measurable_log.comp hmeas)).aestronglyMeasurable
    ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun x p hp => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact rpow_mul_abs_log_le (norm_nonneg _) hp.1 hp.2
  · refine Filter.Eventually.of_forall fun x p hp => ?_
    rcases (norm_nonneg (ψ x)).eq_or_lt with h0 | hpos
    · have hp0 : 0 < p := by linarith [hp.1]
      simp only [← h0, Real.log_zero, mul_zero]
      refine (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hp0] with q hq
      exact Real.zero_rpow hq.ne'
    · exact (Real.hasStrictDerivAt_const_rpow hpos p).hasDerivAt

/-- `∫ negMulLog (‖ψ‖²) = −2 ∫ ‖ψ‖² log ‖ψ‖`. -/
theorem integral_negMulLog_norm_sq (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x, Real.negMulLog (‖ψ x‖ ^ 2) = -2 * ∫ x, ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖ := by
  have h : (fun x => Real.negMulLog (‖ψ x‖ ^ 2))
      = fun x => (-2 : ℝ) * (‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) := by
    funext x
    rw [Real.negMulLog, Real.log_pow, Real.rpow_two]
    push_cast
    ring
  rw [h, integral_const_mul]

theorem lpMass_two (ψ : 𝓢(ℝ, ℂ)) : lpMass ψ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  simp only [lpMass, Real.rpow_two]

/-! ## §3 The endpoint slope (L4) -/

/-- **L4.** A function `≤ 0` to the left of `a`, `= 0` at `a`, and differentiable at `a` has `f'(a) ≥ 0`. -/
theorem nonneg_deriv_of_le_zero_left {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) (ha : f a = 0)
    (hle : ∀ᶠ p in 𝓝[<] a, f p ≤ 0) : 0 ≤ d := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  refine ge_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE a)) ?_
  filter_upwards [hle, self_mem_nhdsWithin] with p hp hpa
  rw [slope_def_field, ha, sub_zero]
  exact div_nonneg_of_nonpos hp (sub_nonpos.mpr (le_of_lt hpa))

/-! ## §4 The theorem (L5) -/

/-- **Hirschman–Beckner entropic uncertainty on `ℝ`, conditional on sharp Hausdorff–Young.** -/
theorem entropic_uncertainty_real_of_sharpHY (φ : 𝓢(ℝ, ℂ)) (hφ : ∫ x, ‖φ x‖ ^ 2 = 1)
    (hBB : ∀ p : ℝ, 1 < p → p < 2 →
      (∫ ξ, ‖𝓕 φ ξ‖ ^ (p / (p - 1))) ^ (1 - 1 / p) ≤ becknerConst p * (∫ x, ‖φ x‖ ^ p) ^ (1 / p)) :
    Real.log (Real.exp 1 / 2) ≤
      (∫ x, Real.negMulLog (‖φ x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 φ ξ‖ ^ 2) := by
  have hN := (hasDerivAt_lpMass_two φ).2
  have hNF := (hasDerivAt_lpMass_two (𝓕 φ)).2
  have hH : (∫ x, Real.negMulLog (‖φ x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 φ ξ‖ ^ 2)
      = -2 * (∫ x, ‖φ x‖ ^ (2 : ℝ) * Real.log ‖φ x‖)
        + -2 * ∫ ξ, ‖𝓕 φ ξ‖ ^ (2 : ℝ) * Real.log ‖𝓕 φ ξ‖ := by
    rw [integral_negMulLog_norm_sq φ, integral_negMulLog_norm_sq (𝓕 φ)]
  set N := lpMass φ with hNdef
  set NF := lpMass (𝓕 φ) with hNFdef
  set dN := ∫ x, ‖φ x‖ ^ (2 : ℝ) * Real.log ‖φ x‖ with hdN
  set dNF := ∫ ξ, ‖𝓕 φ ξ‖ ^ (2 : ℝ) * Real.log ‖𝓕 φ ξ‖ with hdNF
  have hN2 : N 2 = 1 := by rw [hNdef, lpMass_two, hφ]
  have hNF2 : NF 2 = 1 := by rw [hNFdef, lpMass_two, SchwartzMap.integral_norm_sq_fourier, hφ]
  -- `q(p) = p/(p−1)`, `q(2) = 2`, `q'(2) = −1`
  set q : ℝ → ℝ := fun p => p / (p - 1) with hqdef
  have hq2 : q 2 = 2 := by norm_num [hqdef]
  have hq : HasDerivAt q (-1) 2 := by
    have h := (hasDerivAt_id' (2 : ℝ)).div ((hasDerivAt_id' (2 : ℝ)).sub_const 1) (by norm_num)
    convert h using 1
    norm_num
  have hNFq : HasDerivAt (NF ∘ q) (dNF * (-1)) 2 := by
    have h := hNF
    rw [← hq2] at h
    exact h.comp 2 hq
  -- the three pieces of `Φ`
  have hA : HasDerivAt (fun p : ℝ => (1 - p⁻¹) * Real.log (NF (q p))) (-(dNF / 2)) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => 1 - p⁻¹) (-(-(1 : ℝ) / 2 ^ 2)) 2 :=
      ((hasDerivAt_id' (2 : ℝ)).inv (by norm_num)).const_sub 1
    have h2 : HasDerivAt (fun p : ℝ => Real.log (NF (q p))) (dNF * (-1) / NF (q 2)) 2 :=
      hNFq.log (by rw [Function.comp_apply, hq2, hNF2]; norm_num)
    convert h1.mul h2 using 1
    simp only [hq2, hNF2, Real.log_one]
    ring
  have hB : HasDerivAt (fun p : ℝ => p⁻¹ * Real.log (N p)) (dN / 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => p⁻¹) (-(1 : ℝ) / 2 ^ 2) 2 :=
      (hasDerivAt_id' (2 : ℝ)).inv (by norm_num)
    have h2 : HasDerivAt (fun p : ℝ => Real.log (N p)) (dN / N 2) 2 :=
      hN.log (by rw [hN2]; norm_num)
    convert h1.mul h2 using 1
    simp only [hN2, Real.log_one]
    ring
  -- `Φ(p) = (1 − 1/p) log NF(q p) − (1/p) log N(p) − log A_p`
  have hΦ := (hA.sub hB).sub hasDerivAt_logBecknerConst
  have hΦ2 : (1 - (2 : ℝ)⁻¹) * Real.log (NF (q 2)) - (2 : ℝ)⁻¹ * Real.log (N 2)
      - logBecknerConst 2 = 0 := by
    rw [hq2, hNF2, hN2]
    norm_num [logBecknerConst]
  -- `Φ ≤ 0` to the left of `2`, from sharp Hausdorff–Young
  have hNpos : ∀ᶠ p in 𝓝 (2 : ℝ), 0 < N p :=
    Filter.Tendsto.eventually hN.continuousAt (lt_mem_nhds (by rw [hN2]; norm_num))
  have hNFpos : ∀ᶠ p in 𝓝 (2 : ℝ), 0 < NF (q p) :=
    Filter.Tendsto.eventually hNFq.continuousAt
      (lt_mem_nhds (by rw [Function.comp_apply, hq2, hNF2]; norm_num))
  have hle : ∀ᶠ p in 𝓝[<] (2 : ℝ),
      (1 - p⁻¹) * Real.log (NF (q p)) - p⁻¹ * Real.log (N p) - logBecknerConst p ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num),
      nhdsWithin_le_nhds hNpos, nhdsWithin_le_nhds hNFpos] with p hp hNp hNFp
    have hp1 := hp.1
    have hBBp : NF (q p) ^ (1 - 1 / p) ≤ becknerConst p * N p ^ (1 / p) := hBB p hp1 hp.2
    have hL : 0 < NF (q p) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hNFp _
    have hR2 : 0 < N p ^ (1 / p) := Real.rpow_pos_of_pos hNp _
    have hlog := Real.log_le_log hL hBBp
    rw [Real.log_rpow hNFp, Real.log_mul (becknerConst_pos hp1).ne' hR2.ne', Real.log_rpow hNp,
      log_becknerConst hp1] at hlog
    simp only [one_div] at hlog
    linarith
  have hd := nonneg_deriv_of_le_zero_left hΦ hΦ2 hle
  -- entropies
  rw [hH, Real.log_div (Real.exp_ne_zero 1) two_ne_zero, Real.log_exp]
  linarith

/-! ## §5 Equality at the Gaussian (L6)

`g(x) = 2^{1/4} e^{−πx²}` has `∫|g|² = 1`, `𝓕g = g`, and `|g|²` is the `N(0, 1/(4π))` density, of entropy
`½ − ½ log 2 = ½ log(e/2)`. So `H(|g|²) + H(|𝓕g|²) = log(e/2)`: the bound of §4 is attained. Stated for the
function-level Fourier transform; an `IsLeast` statement over Schwartz functions would need the Gaussian as a
Schwartz function. -/

open ProbabilityTheory in
/-- The variance `1/(4π)` as an `ℝ≥0`. -/
def gaussVar : NNReal := ⟨(4 * Real.pi)⁻¹, by positivity⟩

/-- `x ↦ e^{−πx²}` as a complex function. -/
def gauss0 : ℝ → ℂ := fun x => Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)

/-- `g = 2^{1/4} e^{−πx²}`, real-valued, of unit `L²` norm. -/
def gaussL2 : ℝ → ℂ := fun x => ((Real.sqrt (Real.sqrt 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)

theorem fourier_gauss0 : 𝓕 gauss0 = gauss0 := by
  have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
  have e : gauss0 = fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * 1 * (x : ℂ) ^ 2) := by
    funext x; simp [gauss0]
  rw [e, h]
  funext t
  simp

theorem fourier_const_smul_fun (c : ℂ) (f : ℝ → ℂ) : 𝓕 (c • f) = c • 𝓕 f := by
  ext w
  simp only [Real.fourier_eq, Pi.smul_apply, smul_comm _ c, integral_smul]

theorem gaussL2_eq : gaussL2 = ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) • gauss0 := by
  funext x
  simp only [gaussL2, gauss0, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem fourier_gaussL2 : 𝓕 gaussL2 = gaussL2 := by
  rw [gaussL2_eq, fourier_const_smul_fun, fourier_gauss0]

theorem gaussianPDFReal_gaussVar (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 gaussVar x = Real.sqrt 2 * Real.exp (-(2 * Real.pi) * x ^ 2) := by
  have hpi := Real.pi_pos
  rw [ProbabilityTheory.gaussianPDFReal_def]
  have hv : (gaussVar : ℝ) = (4 * Real.pi)⁻¹ := rfl
  simp only [hv, sub_zero]
  have h1 : 2 * Real.pi * (4 * Real.pi)⁻¹ = (2 : ℝ)⁻¹ := by field_simp; ring
  have h2 : -x ^ 2 / (2 * (4 * Real.pi)⁻¹) = -(2 * Real.pi) * x ^ 2 := by field_simp; ring
  rw [h1, h2, Real.sqrt_inv, inv_inv]

theorem norm_sq_gaussL2 (x : ℝ) :
    ‖gaussL2 x‖ ^ 2 = ProbabilityTheory.gaussianPDFReal 0 gaussVar x := by
  rw [gaussianPDFReal_gaussVar, gaussL2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 1
  · push_cast; ring

theorem gaussVar_ne_zero : gaussVar ≠ 0 := by
  rw [Ne, ← NNReal.coe_eq_zero]
  show ((4 * Real.pi)⁻¹ : ℝ) ≠ 0
  exact (inv_pos.mpr (mul_pos four_pos Real.pi_pos)).ne'

/-- `∫ x² · φ_{1/(4π)}(x) dx = 1/(4π)`, from Mathlib's variance of `gaussianReal`. -/
theorem integral_sq_mul_gaussianPDF :
    ∫ x, x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 gaussVar x = (4 * Real.pi)⁻¹ := by
  have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := gaussVar)
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id', ProbabilityTheory.integral_id_gaussianReal,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul gaussVar_ne_zero] at h
  have hv : ((gaussVar : NNReal) : ℝ) = (4 * Real.pi)⁻¹ := rfl
  simp only [sub_zero, smul_eq_mul] at h
  rw [hv] at h
  rw [← h]
  congr 1
  funext x
  ring

theorem integral_negMulLog_gaussianPDF :
    ∫ x, Real.negMulLog (ProbabilityTheory.gaussianPDFReal 0 gaussVar x) = 2⁻¹ - 2⁻¹ * Real.log 2 := by
  have hpt : (fun x => Real.negMulLog (ProbabilityTheory.gaussianPDFReal 0 gaussVar x))
      = fun x => (-(2⁻¹ * Real.log 2)) * ProbabilityTheory.gaussianPDFReal 0 gaussVar x
          + (2 * Real.pi) * (x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 gaussVar x) := by
    funext x
    rw [Real.negMulLog, gaussianPDFReal_gaussVar, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_sqrt (by norm_num)]
    ring
  have hint1 := ProbabilityTheory.integrable_gaussianPDFReal 0 gaussVar
  have hint2 : Integrable (fun x => x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 gaussVar x) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 2 * Real.pi) (by positivity)
      (s := 2) (by norm_num)).const_mul (Real.sqrt 2)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [gaussianPDFReal_gaussVar, Real.rpow_two]
    ring
  rw [hpt, integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 gaussVar_ne_zero, integral_sq_mul_gaussianPDF]
  field_simp
  ring

/-- **L6.** The Gaussian attains `log(e/2)`: unit mass, self-dual, and equality in the entropic bound. -/
theorem entropy_sum_gaussL2 :
    (∫ x, ‖gaussL2 x‖ ^ 2 = 1) ∧
      (∫ x, Real.negMulLog (‖gaussL2 x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 gaussL2 ξ‖ ^ 2)
        = Real.log (Real.exp 1 / 2) := by
  simp only [fourier_gaussL2, norm_sq_gaussL2]
  refine ⟨ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 gaussVar_ne_zero, ?_⟩
  rw [integral_negMulLog_gaussianPDF, Real.log_div (Real.exp_ne_zero 1) two_ne_zero, Real.log_exp]
  ring

end

end SpectralArithmetic.Analysis
