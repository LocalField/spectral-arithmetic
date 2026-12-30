import SpectralArithmetic.HarmonicMaass.SeriesShadow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Differentiating the series `F⁻` under the sum

`∂_z̄` commutes with the non-holomorphic Eichler series `F⁻ = ∑ₙ mockTermℂ b m n`. This removes the
`hinterchange` hypothesis from `SeriesShadow.xi_mockNonholoℂ` (`xi_mockNonholoℂ_unconditional` below).

## The chain

1. `hasFDerivAt_mockTermℂ` — each summand `mockTermℂ b m n` is real-differentiable everywhere, with the
   explicit real-Fréchet derivative `fderivMockTermℂ` (product rule: holomorphic `q⁻ⁿ` factor via
   `HasDerivAt.complexToReal_fderiv`; the `Γ`-factor via `hasDerivAt_upperGammaNat ∘ imCLM`).
2. `norm_fderivMockTermℂ_le` — the pointwise operator-norm bound
   `‖f'ₙ(w)‖ ≤ ‖bₙ‖·(Γ(m,4πny)·2πn·e^{2πny} + (4πny)^{m-1}·4πn·e^{-2πny})` (CLM-norm decomposition +
   the three factor norms).
3. `norm_fderivMockTermℂ_le_ball` — a **`w`-uniform** majorant `‖f'ₙ(w)‖ ≤ D·nᵖ⁺ᵐ·(e^{-πy₀})ⁿ` on the
   ball `B(z, y₀/2)` (`y₀ = z.im`), via `gammaTerm_bound` plus the ball height bounds
   `y₀/2 < Im w < 3y₀/2` — poly·geometric, hence summable.
4. `hasFDerivAt_tsum_of_isPreconnected` on that ball ⇒ `fderiv(∑') = ∑'(fderiv)` at `z`.
5. `wirtinger_dbar_map_tsum` — `wirtinger_dbar_map` (a fixed real-linear functional of the fderiv,
   `(L 1 + i·L I)/2`) commutes with `∑'` via the evaluation CLM + `ContinuousLinearMap.map_tsum`.

Steps 4+5 give `wirtinger_dbar_mockNonholoℂ_eq_tsum`, which `xi_mockNonholoℂ` needs. -/

namespace SpectralArithmetic.HarmonicMaass

open Complex Real

noncomputable section

attribute [local irreducible] upperGammaNat

/-- The explicit real-Fréchet derivative of `mockTermℂ b m n` at `w`: `bₙ·(G·∂E + E·∂G)` where
`G = (Γ(m,4πny):ℂ)`, `E = q⁻ⁿ = e^{-2πinw}`, `∂E = (E·(-2πin))•1` (holomorphic factor,
`complexToReal_fderiv`) and `∂G = ofRealCLM∘(Γ'·(4πn•imCLM))` (`Γ` depends on `w` only through `Im`). -/
def fderivMockTermℂ (b : ℕ+ → ℂ) (m : ℕ) (n : ℕ+) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  b n • ((upperGammaNat m (4*π*(n:ℝ)*w.im) : ℂ) •
        ((Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w)) * (-(2*(π:ℂ)*Complex.I*(n:ℂ)))) • (1 : ℂ →L[ℝ] ℂ))
      + Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w)) •
        Complex.ofRealCLM.comp ((-((4*π*(n:ℝ)*w.im)^(m-1)) * Real.exp (-(4*π*(n:ℝ)*w.im))) •
          ((4*π*(n:ℝ)) • Complex.imCLM)))

/-- Each `F⁻`-summand is real-differentiable everywhere, with derivative `fderivMockTermℂ`. Product
rule on the holomorphic `q⁻ⁿ` and the `Im`-only incomplete-Γ factor. -/
theorem hasFDerivAt_mockTermℂ (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {w : ℂ} :
    HasFDerivAt (mockTermℂ b m n) (fderivMockTermℂ b m n w) w := by
  have hlin : HasDerivAt (fun w : ℂ => -(2*(π:ℂ)*Complex.I*(n:ℂ)*w)) (-(2*(π:ℂ)*Complex.I*(n:ℂ))) w := by
    have h := ((hasDerivAt_id w).const_mul (2*(π:ℂ)*Complex.I*(n:ℂ))).neg
    rw [mul_one] at h
    exact h
  have hE : HasFDerivAt (fun w : ℂ => Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w)))
      ((Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w)) * (-(2*(π:ℂ)*Complex.I*(n:ℂ)))) • (1 : ℂ →L[ℝ] ℂ)) w :=
    ((Complex.hasDerivAt_exp _).comp w hlin).complexToReal_fderiv
  have hInner : HasFDerivAt (fun w : ℂ => 4*π*(n:ℝ)*w.im) ((4*π*(n:ℝ)) • Complex.imCLM) w :=
    Complex.imCLM.hasFDerivAt.const_mul _
  have hG : HasFDerivAt (fun w : ℂ => (upperGammaNat m (4*π*(n:ℝ)*w.im) : ℂ))
      (Complex.ofRealCLM.comp ((-((4*π*(n:ℝ)*w.im)^(m-1)) * Real.exp (-(4*π*(n:ℝ)*w.im))) •
        ((4*π*(n:ℝ)) • Complex.imCLM))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w ((hasDerivAt_upperGammaNat hm _).comp_hasFDerivAt w hInner)
  have hprod := (hG.mul hE).const_mul (b n)
  rw [show mockTermℂ b m n = fun w : ℂ => b n * ((upperGammaNat m (4*π*(n:ℝ)*w.im) : ℂ) *
      Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w))) from rfl]
  exact hprod

/-- **Pointwise operator-norm bound** on `fderivMockTermℂ` (for `Im w ≥ 0`). CLM-norm decomposition
`‖bₙ•(G•∂E + E•∂G)‖ ≤ ‖bₙ‖·(‖G‖‖∂E‖ + ‖E‖‖∂G‖)`, with `‖G‖ = Γ(m,4πny)`, `‖∂E‖ = 2πn·e^{2πny}`,
`‖E‖ = e^{2πny}`, `‖∂G‖ ≤ (4πny)^{m-1}·e^{-4πny}·4πn`. -/
theorem norm_fderivMockTermℂ_le (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖fderivMockTermℂ b m n w‖
      ≤ ‖b n‖ * (upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im)
        + (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im))) := by
  have hcy : (0:ℝ) ≤ 4*π*(n:ℝ)*w.im := mul_nonneg (by positivity) hw
  have hEn : ‖Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w))‖ = Real.exp (2*π*(n:ℝ)*w.im) := by
    rw [Complex.norm_exp]; congr 1; simp only [neg_re]
    rw [show (2*(π:ℂ)*Complex.I*(n:ℂ)*w) = (2*(π:ℂ)*(n:ℂ))*(Complex.I*w) from by ring, Complex.mul_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hG : ‖(upperGammaNat m (4*π*(n:ℝ)*w.im) : ℂ)‖ = upperGammaNat m (4*π*(n:ℝ)*w.im) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (upperGammaNat_pos hm hcy).le]
  have h2πin : ‖(2*(π:ℂ)*Complex.I*(n:ℂ))‖ = 2*π*(n:ℝ) := by
    rw [show (2*(π:ℂ)*Complex.I*(n:ℂ)) = ((2*π*(n:ℝ) : ℝ) : ℂ) * Complex.I from by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hE'val : ‖(Complex.exp (-(2*(π:ℂ)*Complex.I*(n:ℂ)*w)) * (-(2*(π:ℂ)*Complex.I*(n:ℂ)))) • (1 : ℂ →L[ℝ] ℂ)‖
      = Real.exp (2*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) := by
    rw [norm_smul, norm_one, mul_one, norm_mul, norm_neg, hEn, h2πin]
  have hmerge : Real.exp (2*π*(n:ℝ)*w.im) * Real.exp (-(4*π*(n:ℝ)*w.im)) = Real.exp (-(2*π*(n:ℝ)*w.im)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [fderivMockTermℂ, norm_smul]
  gcongr
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, hG, hE'val]; apply le_of_eq; ring
  · rw [norm_smul, hEn]
    calc Real.exp (2*π*(n:ℝ)*w.im) *
          ‖Complex.ofRealCLM.comp ((-((4*π*(n:ℝ)*w.im)^(m-1)) * Real.exp (-(4*π*(n:ℝ)*w.im))) •
            ((4*π*(n:ℝ)) • Complex.imCLM))‖
        ≤ Real.exp (2*π*(n:ℝ)*w.im) *
          ((4*π*(n:ℝ)*w.im)^(m-1) * Real.exp (-(4*π*(n:ℝ)*w.im)) * (4*π*(n:ℝ))) := by
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, Complex.imCLM_norm, mul_one,
            Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4*π*(n:ℝ)), Real.norm_eq_abs, abs_mul, abs_neg,
            abs_of_nonneg (pow_nonneg hcy (m-1)), abs_of_nonneg (Real.exp_pos _).le]
      _ = (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im)) := by rw [← hmerge]; ring

/-- **`w`-uniform majorant** on the ball `B(z, z.im/2)`: `‖f'ₙ(w)‖ ≤ D·nᵖ⁺ᵐ·(e^{-π·z.im})ⁿ`, with
`D` depending only on `z, m, C`. The `A`-part uses `gammaTerm_bound`, the `B`-part is
elementary; both then bounded by their values at the worst height via `z.im/2 < Im w < 3z.im/2`.
Poly·geometric ⇒ summable — the hypothesis of `hasFDerivAt_tsum`. -/
theorem norm_fderivMockTermℂ_le_ball (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ+) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {w : ℂ}
    (hwball : w ∈ Metric.ball z (z.im/2)) :
    ‖fderivMockTermℂ b m n w‖
      ≤ (C * (2*π*(Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ))
            + (6*π*z.im)^(m-1) * (4*π))) * (n:ℝ)^(p+m) * (Real.exp (-(π*z.im)))^(n:ℕ) := by
  rw [Metric.mem_ball, Complex.dist_eq] at hwball
  have himsub : |w.im - z.im| ≤ ‖w - z‖ := by
    have := Complex.abs_im_le_norm (w - z); simpa [Complex.sub_im] using this
  have hlow : z.im/2 ≤ w.im := by have := (abs_le.mp (himsub.trans hwball.le)).1; linarith
  have hhigh : w.im ≤ 3*z.im/2 := by have := (abs_le.mp (himsub.trans hwball.le)).2; linarith
  have hwpos : (0:ℝ) < w.im := by linarith
  have hw0 : (0:ℝ) ≤ w.im := hwpos.le
  have hcy : (0:ℝ) ≤ 4*π*(n:ℝ)*w.im := mul_nonneg (by positivity) hw0
  have h46 : 4*π*w.im ≤ 6*π*z.im := by nlinarith [Real.pi_pos]
  have hs : (Real.exp (-(2*π*w.im)))^(n:ℕ) ≤ (Real.exp (-(π*z.im)))^(n:ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) _
  have hK : ∑ j ∈ Finset.range m, (4*π*w.im)^j/(Nat.factorial j:ℝ)
      ≤ ∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_; gcongr
  have hpow : (n:ℝ)^(m-1)*(n:ℝ) = (n:ℝ)^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hA : upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im)
      ≤ (2*π*(Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ)))
          * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ) := by
    have hge := gammaTerm_bound m hm w.im hwpos n
    calc upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im)
        = (upperGammaNat m (4*π*(n:ℝ)*w.im) * Real.exp (2*π*(n:ℝ)*w.im)) * (2*π*(n:ℝ)) := by ring
      _ ≤ ((Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (4*π*w.im)^j/(Nat.factorial j:ℝ))
            * (n:ℝ)^(m-1) * (Real.exp (-(2*π*w.im)))^(n:ℕ)) * (2*π*(n:ℝ)) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ ≤ ((Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ))
            * (n:ℝ)^(m-1) * (Real.exp (-(π*z.im)))^(n:ℕ)) * (2*π*(n:ℝ)) := by gcongr
      _ = (2*π*(Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ)))
            * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ) := by rw [← hpow]; ring
  have hB : (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im))
      ≤ ((6*π*z.im)^(m-1) * (4*π)) * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ) := by
    rw [show (4*π*(n:ℝ)*w.im) = (n:ℝ)*(4*π*w.im) from by ring, mul_pow,
      show (-(2*π*(n:ℝ)*w.im)) = ((n:ℕ):ℝ)*(-(2*π*w.im)) from by ring, Real.exp_nat_mul]
    calc ((n:ℝ)^(m-1) * (4*π*w.im)^(m-1)) * (4*π*(n:ℝ)) * (Real.exp (-(2*π*w.im)))^(n:ℕ)
        ≤ ((n:ℝ)^(m-1) * (6*π*z.im)^(m-1)) * (4*π*(n:ℝ)) * (Real.exp (-(π*z.im)))^(n:ℕ) := by gcongr
      _ = ((6*π*z.im)^(m-1) * (4*π)) * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ) := by rw [← hpow]; ring
  refine (norm_fderivMockTermℂ_le b m hm n hw0).trans ?_
  have hAnn : (0:ℝ) ≤ upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im) :=
    mul_nonneg (mul_nonneg (upperGammaNat_pos hm hcy).le (by positivity)) (Real.exp_pos _).le
  have hBnn : (0:ℝ) ≤ (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hcy _) (by positivity)) (Real.exp_pos _).le
  have hAB := add_le_add hA hB
  calc ‖b n‖ * (upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im)
          + (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im)))
      ≤ (C*(n:ℝ)^p) * (upperGammaNat m (4*π*(n:ℝ)*w.im) * (2*π*(n:ℝ)) * Real.exp (2*π*(n:ℝ)*w.im)
          + (4*π*(n:ℝ)*w.im)^(m-1) * (4*π*(n:ℝ)) * Real.exp (-(2*π*(n:ℝ)*w.im))) :=
        mul_le_mul_of_nonneg_right (hb n) (add_nonneg hAnn hBnn)
    _ ≤ (C*(n:ℝ)^p) * ((2*π*(Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ))
            * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ))
          + ((6*π*z.im)^(m-1) * (4*π)) * (n:ℝ)^m * (Real.exp (-(π*z.im)))^(n:ℕ)) :=
        mul_le_mul_of_nonneg_left hAB (le_trans (norm_nonneg _) (hb n))
    _ = (C * (2*π*(Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ))
            + (6*π*z.im)^(m-1) * (4*π))) * (n:ℝ)^(p+m) * (Real.exp (-(π*z.im)))^(n:ℕ) := by
        rw [pow_add]; ring

/-- `wirtinger_dbar_map` (`L ↦ (L 1 + i·L I)/2`, a fixed real-linear functional of the fderiv)
commutes with `∑'` of a summable family of maps — via the evaluation CLMs `ContinuousLinearMap.apply`
and `ContinuousLinearMap.map_tsum`, then `tsum` additivity. -/
lemma wirtinger_dbar_map_tsum {L : ℕ+ → (ℂ →L[ℝ] ℂ)} (h : Summable L) :
    wirtinger_dbar_map (∑' n, L n) = ∑' n, wirtinger_dbar_map (L n) := by
  have e1 : (∑' n, L n) (1:ℂ) = ∑' n, (L n) (1:ℂ) := by
    have := (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).map_tsum h
    simpa [ContinuousLinearMap.apply_apply] using this
  have eI : (∑' n, L n) Complex.I = ∑' n, (L n) Complex.I := by
    have := (ContinuousLinearMap.apply ℝ ℂ Complex.I).map_tsum h
    simpa [ContinuousLinearMap.apply_apply] using this
  have haS : Summable (fun n => (L n) (1:ℂ)) := (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).summable h
  have hcS : Summable (fun n => (L n) Complex.I) := (ContinuousLinearMap.apply ℝ ℂ Complex.I).summable h
  rw [wirtinger_dbar_map, e1, eI, ← tsum_mul_left, ← (haS.tsum_add (hcS.mul_left Complex.I)),
    ← tsum_div_const]
  exact tsum_congr fun n => by rw [wirtinger_dbar_map]

set_option maxHeartbeats 1600000 in
/-- **The interchange.** `∂_z̄` commutes with the `F⁻` Eichler series on the open
upper half-plane: differentiation under the sum (steps 4+5 of the file header). This is the
`hinterchange` hypothesis of `SeriesShadow.xi_mockNonholoℂ`. -/
theorem wirtinger_dbar_mockNonholoℂ_eq_tsum (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    wirtinger_dbar (mockNonholoℂ b m) z = ∑' n : ℕ+, wirtinger_dbar (mockTermℂ b m n) z := by
  have hexp_lt : ‖Real.exp (-(π * z.im))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hu : Summable (fun n : ℕ+ => (C * (2*π*(Nat.factorial (m-1):ℝ)
        * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ)) + (6*π*z.im)^(m-1) * (4*π)))
        * (n:ℝ)^(p+m) * (Real.exp (-(π*z.im)))^(n:ℕ)) := by
    have hbase : Summable (fun n : ℕ+ => ((n:ℕ):ℝ)^(p+m) * (Real.exp (-(π*z.im)))^(n:ℕ)) := by
      exact
        (summable_pow_mul_geometric_of_norm_lt_one (p+m) hexp_lt).comp_injective PNat.coe_injective
    refine (hbase.mul_left (C * (2*π*(Nat.factorial (m-1):ℝ)
      * (∑ j ∈ Finset.range m, (6*π*z.im)^j/(Nat.factorial j:ℝ)) + (6*π*z.im)^(m-1) * (4*π)))).congr
      fun n => ?_
    ring
  have hzball : z ∈ Metric.ball z (z.im/2) := by
    simp only [Metric.mem_ball, dist_self]; linarith
  have hLsum : Summable (fun n : ℕ+ => fderivMockTermℂ b m n z) :=
    Summable.of_norm_bounded hu (fun n => norm_fderivMockTermℂ_le_ball b m hm n hz hb hzball)
  have hf0 : Summable (fun n : ℕ+ => mockTermℂ b m n z) :=
    (summable_mockNonholo b m hm ⟨z, hz⟩ hb).congr fun n => (mockTermℂ_coe b m n ⟨z, hz⟩).symm
  have hHF0 : HasFDerivAt (fun y : ℂ => ∑' n : ℕ+, mockTermℂ b m n y)
      (∑' n : ℕ+, fderivMockTermℂ b m n z) z :=
    hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball z (z.im/2)).isPreconnected
      (fun n w _ => hasFDerivAt_mockTermℂ b m hm n)
      (fun n w hw => norm_fderivMockTermℂ_le_ball b m hm n hz hb hw) hzball hf0 hzball
  have hHF : HasFDerivAt (mockNonholoℂ b m) (∑' n : ℕ+, fderivMockTermℂ b m n z) z := hHF0
  rw [wirtinger_dbar, hHF.fderiv, wirtinger_dbar_map_tsum hLsum]
  exact tsum_congr fun n => by rw [wirtinger_dbar, (hasFDerivAt_mockTermℂ b m hm n).fderiv]

/-- **The shadow of the series**: `SeriesShadow.xi_mockNonholoℂ` with its hypothesis `hinterchange`
supplied by `wirtinger_dbar_mockNonholoℂ_eq_tsum`:
`ξ_{1−m}(F⁻) = ∑ₙ −\overline{bₙ}·(4πn)^m·qⁿ` for any polynomially-bounded shadow coefficients. -/
theorem xi_mockNonholoℂ_unconditional (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    xi (1 - (m : ℤ)) (mockNonholoℂ b m) z
      = ∑' n : ℕ+, (-(starRingEnd ℂ) (b n) * (((4 * π * (n : ℝ)) ^ m : ℝ) : ℂ) *
          Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z)) :=
  xi_mockNonholoℂ b m hm hz hb (wirtinger_dbar_mockNonholoℂ_eq_tsum b m hm hz hb)

end

end SpectralArithmetic.HarmonicMaass
