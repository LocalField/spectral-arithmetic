import SpectralArithmetic.HarmonicMaass.SeriesInterchange

/-! # Truncating the series, with a bound on the error

`F⁻` and its shadow series `ξ(F⁻)` are infinite sums. For every finite set `s` of indices, the truncation
error is bounded by the tail `∑_{n∉s}` of an **explicit summable majorant**, which decreases in `s` and
tends to `0`.

Two generic lemmas (`norm_tsum_sub_sum_le_of_majorant`, `tendsto_norm_tsum_sub_sum_of_majorant`) are applied
to `F⁻ = ∑ mockTerm` (majorant from `gammaTerm_bound`) and to the shadow series
`ξ(F⁻) = ∑ shadowSeriesTerm`. -/

namespace SpectralArithmetic.HarmonicMaass

open Filter Topology Complex Real

noncomputable section

/-! ### Generic certified-truncation lemmas (reusable, any Banach target) -/

/-- **Certified truncation error against an explicit majorant.** If a summable `g : ℕ+ → ℝ`
dominates `‖f‖` termwise, then the error of the finite partial sum over any `s : Finset ℕ+` is
bounded by the majorant's tail `∑'_{n∉s} g n`. -/
lemma norm_tsum_sub_sum_le_of_majorant {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ+ → E} {g : ℕ+ → ℝ} (hg : Summable g) (hfg : ∀ n, ‖f n‖ ≤ g n) (s : Finset ℕ+) :
    ‖(∑' n, f n) - ∑ n ∈ s, f n‖ ≤ ∑' (n : {x // x ∉ s}), g ↑n := by
  have hnf : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hfg hg
  have hf : Summable f := hnf.of_norm
  rw [← hf.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (hnf.subtype _)).trans ?_
  exact Summable.tsum_mono (hnf.subtype _) (hg.subtype _) (fun n => hfg ↑n)

/-- **The certified error tends to `0`** as the truncation set grows (`atTop` on `Finset ℕ+`) —
convergence of the finite approximants, with the rate certified by the majorant tail. -/
lemma tendsto_norm_tsum_sub_sum_of_majorant {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ+ → E} {g : ℕ+ → ℝ} (hg : Summable g) (hfg : ∀ n, ‖f n‖ ≤ g n) :
    Tendsto (fun s : Finset ℕ+ => ‖(∑' n, f n) - ∑ n ∈ s, f n‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun s => norm_tsum_sub_sum_le_of_majorant hg hfg s)
    (tendsto_tsum_compl_atTop_zero g)

/-! ### Mock series `F⁻ = ∑ mockTerm` truncation -/

/-- An explicit majorant for the `F⁻` summands: a polynomial times a geometric sequence
(`gammaTerm_bound`). -/
def mockMajorant (C : ℝ) (p m : ℕ) (y : ℝ) (n : ℕ+) : ℝ :=
  (C * (Nat.factorial (m-1) : ℝ) * (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ)))
    * ((n:ℝ)^(p+m-1) * (Real.exp (-(2*π*y)))^(n:ℕ))

/-- The mock majorant is summable on `ℍ` (poly·geometric, `e^{-2πy} < 1`). -/
lemma summable_mockMajorant (m : ℕ) {C : ℝ} {p : ℕ} {y : ℝ} (hy : 0 < y) :
    Summable (mockMajorant C p m y) := by
  have hs_lt : ‖Real.exp (-(2*π*y))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hbase : Summable (fun n : ℕ+ => ((n:ℕ):ℝ)^(p+m-1) * (Real.exp (-(2*π*y)))^(n:ℕ)) := by
    exact
      (summable_pow_mul_geometric_of_norm_lt_one (p+m-1) hs_lt).comp_injective PNat.coe_injective
  exact hbase.mul_left (C * (Nat.factorial (m-1) : ℝ)
    * (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ)))

/-- `‖mockTerm‖` is bounded by the explicit `mockMajorant`. -/
lemma mockTerm_norm_le (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane) {C : ℝ} {p : ℕ}
    (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) (n : ℕ+) :
    ‖mockTerm b m τ n‖ ≤ mockMajorant C p m τ.im n := by
  have hy := τ.im_pos
  have hCn : (0:ℝ) ≤ C * (n:ℝ)^p := le_trans (norm_nonneg _) (hb n)
  rw [mockTerm_norm b m hm τ n, mockMajorant]
  calc ‖b n‖ * upperGammaNat m (4*π*(n:ℝ)*τ.im) * Real.exp (2*π*(n:ℝ)*τ.im)
      ≤ (C*(n:ℝ)^p) * (upperGammaNat m (4*π*(n:ℝ)*τ.im) * Real.exp (2*π*(n:ℝ)*τ.im)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb n)
          (mul_nonneg (upperGammaNat_pos hm (by positivity)).le (Real.exp_pos _).le)
    _ ≤ (C*(n:ℝ)^p) * ((Nat.factorial (m-1):ℝ)
          * (∑ j ∈ Finset.range m, (4*π*τ.im)^j/(Nat.factorial j:ℝ)) * (n:ℝ)^(m-1)
          * (Real.exp (-(2*π*τ.im)))^(n:ℕ)) :=
        mul_le_mul_of_nonneg_left (gammaTerm_bound m hm τ.im hy n) hCn
    _ = (C * (Nat.factorial (m-1):ℝ) * (∑ j ∈ Finset.range m, (4*π*τ.im)^j/(Nat.factorial j:ℝ)))
          * ((n:ℝ)^(p+m-1) * (Real.exp (-(2*π*τ.im)))^(n:ℕ)) := by
        rw [show p+m-1 = p+(m-1) from by omega, pow_add]; ring

/-- The **finite truncation** of `F⁻`. -/
def mockTruncate (b : ℕ+ → ℂ) (m : ℕ) (τ : UpperHalfPlane) (s : Finset ℕ+) : ℂ :=
  ∑ n ∈ s, mockTerm b m τ n

/-- **Certified `F⁻` truncation error**: `‖F⁻ − partial sum over s‖ ≤ ∑_{n∉s} mockMajorant`. -/
theorem norm_mockNonholo_sub_truncate_le (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) (s : Finset ℕ+) :
    ‖mockNonholo b m τ - mockTruncate b m τ s‖ ≤ ∑' (n : {x // x ∉ s}), mockMajorant C p m τ.im ↑n :=
  norm_tsum_sub_sum_le_of_majorant (summable_mockMajorant m τ.im_pos) (mockTerm_norm_le b m hm τ hb) s

/-- **`F⁻` partial sums converge**: the certified error `→ 0` as `s` grows. -/
theorem tendsto_norm_mockNonholo_sub_truncate (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    Tendsto (fun s : Finset ℕ+ => ‖mockNonholo b m τ - mockTruncate b m τ s‖) atTop (𝓝 0) :=
  tendsto_norm_tsum_sub_sum_of_majorant (summable_mockMajorant m τ.im_pos) (mockTerm_norm_le b m hm τ hb)

/-! ### Shadow / `ξ` series `ξ(F⁻) = ∑ shadowSeriesTerm` truncation -/

/-- The `n`-th term of the shadow series `ξ_{1−m}(F⁻) = ∑ₙ −\overline{bₙ}·(4πn)^m·qⁿ`. -/
def shadowSeriesTerm (b : ℕ+ → ℂ) (m : ℕ) (z : ℂ) (n : ℕ+) : ℂ :=
  -(starRingEnd ℂ) (b n) * (((4 * π * (n : ℝ)) ^ m : ℝ) : ℂ) *
    Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) * z)

/-- Explicit poly·geometric majorant for the shadow summands. -/
def shadowMajorant (C : ℝ) (p m : ℕ) (y : ℝ) (n : ℕ+) : ℝ :=
  (C * (4*π)^m) * ((n:ℝ)^(p+m) * (Real.exp (-(2*π*y)))^(n:ℕ))

/-- The shadow-summand norm in closed form: `‖bₙ‖·(4πn)^m·e^{-2πny}`. -/
lemma shadowSeriesTerm_norm (b : ℕ+ → ℂ) (m : ℕ) (z : ℂ) (n : ℕ+) :
    ‖shadowSeriesTerm b m z n‖ = ‖b n‖ * (4*π*(n:ℝ))^m * Real.exp (-(2*π*(n:ℝ)*z.im)) := by
  have hre : (2*(π:ℂ)*Complex.I*(n:ℂ)*z).re = -(2*π*(n:ℝ)*z.im) := by
    rw [show (2*(π:ℂ)*Complex.I*(n:ℂ)*z) = (2*(π:ℂ)*(n:ℂ))*(Complex.I*z) from by ring, Complex.mul_re]
    simp [Complex.mul_re, Complex.mul_im]
  rw [shadowSeriesTerm, norm_mul, norm_mul, norm_neg, Complex.norm_conj, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), hre]

/-- The shadow majorant is summable on `ℍ` (poly·geometric). -/
lemma summable_shadowMajorant (m : ℕ) {C : ℝ} {p : ℕ} {y : ℝ} (hy : 0 < y) :
    Summable (shadowMajorant C p m y) := by
  have hs_lt : ‖Real.exp (-(2*π*y))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hbase : Summable (fun n : ℕ+ => ((n:ℕ):ℝ)^(p+m) * (Real.exp (-(2*π*y)))^(n:ℕ)) := by
    exact
      (summable_pow_mul_geometric_of_norm_lt_one (p+m) hs_lt).comp_injective PNat.coe_injective
  exact hbase.mul_left (C * (4*π)^m)

/-- `‖shadowSeriesTerm‖` is bounded by the explicit `shadowMajorant`. -/
lemma shadowSeriesTerm_norm_le (b : ℕ+ → ℂ) (m : ℕ) {C : ℝ} {p : ℕ}
    (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) (z : ℂ) (n : ℕ+) :
    ‖shadowSeriesTerm b m z n‖ ≤ shadowMajorant C p m z.im n := by
  rw [shadowSeriesTerm_norm, shadowMajorant]
  calc ‖b n‖ * (4*π*(n:ℝ))^m * Real.exp (-(2*π*(n:ℝ)*z.im))
      ≤ (C*(n:ℝ)^p) * (4*π*(n:ℝ))^m * Real.exp (-(2*π*(n:ℝ)*z.im)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hb n) (by positivity)) (Real.exp_pos _).le
    _ = (C * (4*π)^m) * ((n:ℝ)^(p+m) * (Real.exp (-(2*π*z.im)))^(n:ℕ)) := by
        rw [mul_pow, show (-(2*π*(n:ℝ)*z.im)) = ((n:ℕ):ℝ)*(-(2*π*z.im)) from by ring,
          Real.exp_nat_mul, pow_add]; ring

/-- The shadow series *is* `ξ_{1−m}(F⁻)` (`xi_mockNonholoℂ_unconditional`). -/
theorem shadowSeries_eq_xi (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    ∑' n : ℕ+, shadowSeriesTerm b m z n = xi (1 - (m : ℤ)) (mockNonholoℂ b m) z :=
  (xi_mockNonholoℂ_unconditional b m hm hz hb).symm

/-- The **finite shadow truncation** — the computable partial sum of `ξ(F⁻)`. -/
def shadowTruncate (b : ℕ+ → ℂ) (m : ℕ) (z : ℂ) (s : Finset ℕ+) : ℂ :=
  ∑ n ∈ s, shadowSeriesTerm b m z n

/-- **Certified `ξ(F⁻)` truncation error**: `‖ξ(F⁻) − partial sum‖ ≤ ∑_{n∉s} shadowMajorant`. -/
theorem norm_xi_sub_shadowTruncate_le (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) (s : Finset ℕ+) :
    ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) z - shadowTruncate b m z s‖
      ≤ ∑' (n : {x // x ∉ s}), shadowMajorant C p m z.im ↑n := by
  rw [← shadowSeries_eq_xi b m hm hz hb]
  exact norm_tsum_sub_sum_le_of_majorant (summable_shadowMajorant m hz)
    (fun n => shadowSeriesTerm_norm_le b m hb z n) s

/-- **`ξ(F⁻)` partial sums converge**: the certified error `→ 0`. -/
theorem tendsto_norm_xi_sub_shadowTruncate (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) :
    Tendsto (fun s : Finset ℕ+ =>
      ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) z - shadowTruncate b m z s‖) atTop (𝓝 0) := by
  simp_rw [← shadowSeries_eq_xi b m hm hz hb]
  exact tendsto_norm_tsum_sub_sum_of_majorant (summable_shadowMajorant m hz)
    (fun n => shadowSeriesTerm_norm_le b m hb z n)

end

end SpectralArithmetic.HarmonicMaass
