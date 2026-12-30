import SpectralArithmetic.HarmonicMaass.SeriesTruncation

/-! # EffectiveMock — how many terms of `F⁻` are enough

Two results on top of the tail bounds of `SeriesTruncation`:
- **Existence**: some finite truncation gives `F⁻` (and `ξ(F⁻)`) within any tolerance `ε`.
- **An explicit index** (`local_computability`): it is enough to take
  `truncationBound = ⌈log(K/(ε(1−ρ)))/(πy)⌉₊` terms, with `ρ = e^(−πy)`. The proof uses the half-split
  `n^k e^(−2πyn) ≤ (k!/(πy)^k)·e^(−πyn)` (`Real.pow_div_factorial_le_exp`), then a geometric
  tail, and its inversion.

The window is `truncWindow N = {1,…,N} : Finset ℕ+`, the explicit image of `range N`. It is used by
`FiniteSpectral`.
-/

open Filter Topology Complex Real

namespace SpectralArithmetic.HarmonicMaass.EffectiveMock

/-! ## Truncation, existence form -/

/-- **Effective mock truncation (existence form).** For polynomially-bounded shadow coefficients
    and any tolerance `ε`, some finite truncation certifies `F⁻` within `ε`.
    `tendsto_norm_mockNonholo_sub_truncate b m hm τ hb` tends to `0` along `atTop`;
    `(… .eventually (eventually_le_nhds hε))` gives `∀ᶠ s, ‖…‖ ≤ ε`; `atTop.nonempty` extracts `s`. -/
theorem exists_mockTruncate_within (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ+, ‖mockNonholo b m τ - mockTruncate b m τ s‖ ≤ ε := by
  have h := tendsto_norm_mockNonholo_sub_truncate b m hm τ hb
  have h2 : ∀ᶠ s : Finset ℕ+ in atTop, ‖mockNonholo b m τ - mockTruncate b m τ s‖ ≤ ε :=
    h.eventually (eventually_le_nhds hε)
  exact h2.exists

/-- **Weight `k = -10`** (`m = 1 - k = 11`), the case with shadow `Δ`. -/
theorem exists_mockTruncate_within_weight_neg10 (b : ℕ+ → ℂ) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ+, ‖mockNonholo b 11 τ - mockTruncate b 11 τ s‖ ≤ ε :=
  exists_mockTruncate_within b 11 (by norm_num) τ hb hε

/-- **Effective shadow truncation (existence form).** Same, for `ξ(F⁻)`.
    From `tendsto_norm_xi_sub_shadowTruncate b m hm hz hb`, in the same way. -/
theorem exists_shadowTruncate_within (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ+, ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) z - shadowTruncate b m z s‖ ≤ ε := by
  have h := tendsto_norm_xi_sub_shadowTruncate b m hm hz hb
  have h2 : ∀ᶠ s : Finset ℕ+ in atTop,
      ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) z - shadowTruncate b m z s‖ ≤ ε :=
    h.eventually (eventually_le_nhds hε)
  exact h2.exists

/-! ## An explicit truncation index

    The window is `truncWindow N = {1,…,N} : Finset ℕ+`; its complement subtype
    `{x // x ∉ truncWindow N}` matches the shapes of the lemmas in `SeriesTruncation`.

    `mockMajorant C p m y n = K₀ · n^k · r^n` with `k = p+m-1`, `r = e^(-2πy)`,
    `K₀ = C·(m-1)!·∑_{j<m}(4πy)^j/j!`. Absorb the polynomial with `x^k ≤ k!·e^x` at `x = πyn`:
             `n^k e^(-2πyn) ≤ (k!/(πy)^k) · e^(-πyn)`,
         leaving a geometric tail in `ρ = e^(-πy)`:
             `tail(N) ≤ mockTailConst · ρ^(N+1)/(1-ρ)`,
         inverted by one log. All constants are explicit. -/

/-- **The truncation window**: `{1, …, N}` as a `Finset ℕ+`. -/
def truncWindow (N : ℕ) : Finset ℕ+ :=
  (Finset.range N).image (fun i => (⟨i + 1, Nat.succ_pos i⟩ : ℕ+))

lemma mem_truncWindow {N : ℕ} {x : ℕ+} : x ∈ truncWindow N ↔ (x : ℕ) ≤ N := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.1 hi
  · intro hx
    have hxpos : 0 < (x : ℕ) := x.pos
    refine Finset.mem_image.2 ⟨(x : ℕ) - 1, Finset.mem_range.2 (by omega), PNat.coe_inj.mp ?_⟩
    show (x : ℕ) - 1 + 1 = (x : ℕ)
    omega

/-- **The tail constant**: `K₀ · k!/(πy)^k`, `k = p+m-1` — the price of absorbing
    the polynomial factor into the exponential at half-rate. -/
noncomputable def mockTailConst (C : ℝ) (p m : ℕ) (y : ℝ) : ℝ :=
  (C * (Nat.factorial (m-1) : ℝ) * (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ)))
    * ((Nat.factorial (p+m-1) : ℝ) / (π*y)^(p+m-1))

/-- **The truncation index**: the `⌈…log…⌉` inversion of the geometric tail bound.
    `truncationBound ≤ N` certifies the truncation at `N` within `ε` (`_spec` and `_tail_le`). -/
noncomputable def truncationBound (C : ℝ) (p m : ℕ) (y ε : ℝ) : ℕ :=
  ⌈Real.log (mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y))))) / (π*y)⌉₊

/-- **The polynomial factor is absorbed, pointwise.**
    `mockMajorant = K₀·n^k·(e^(-2πy))^n`; split `(e^(-2πy))^n = e^(-πyn)·e^(-πyn)`;
    `x^k/k! ≤ e^x` at `x = πyn` gives `n^k ≤ (k!/(πy)^k)·e^(πyn)`; recombine. -/
theorem mockMajorant_le_geometric (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y : ℝ} (hy : 0 < y)
    (n : ℕ+) :
    mockMajorant C p m y n ≤ mockTailConst C p m y * (Real.exp (-(π*y))) ^ (n : ℕ) := by
  have hπy : 0 < π * y := by positivity
  set k := p + m - 1 with hk
  have hK₀ : 0 ≤ C * (Nat.factorial (m-1) : ℝ)
      * (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ)) := by
    refine mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
    positivity
  -- the pure poly-absorption core
  have hxk := Real.pow_div_factorial_le_exp (π * y * (n : ℕ)) (by positivity) k
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial k : ℝ))] at hxk
  have hnk : ((n : ℕ) : ℝ) ^ k ≤ (Nat.factorial k : ℝ) / (π*y)^k
      * Real.exp (π * y * (n : ℕ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hπy k)]
    calc ((n:ℕ):ℝ)^k * (π*y)^k = (π * y * (n:ℕ))^k := by rw [mul_pow]; ring
    _ ≤ Real.exp (π*y*(n:ℕ)) * (Nat.factorial k : ℝ) := hxk
    _ = (Nat.factorial k : ℝ) * Real.exp (π*y*(n:ℕ)) := mul_comm _ _
  have hE1 : (Real.exp (-(π*y)))^(n:ℕ) = Real.exp (-(π * y * (n:ℕ)))  := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hE2 : (Real.exp (-(2*π*y)))^(n:ℕ)
      = Real.exp (-(π * y * (n:ℕ))) * Real.exp (-(π * y * (n:ℕ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hcore : ((n:ℕ):ℝ)^k * (Real.exp (-(2*π*y)))^(n:ℕ)
      ≤ ((Nat.factorial k : ℝ) / (π*y)^k) * (Real.exp (-(π*y)))^(n:ℕ) := by
    rw [hE1, hE2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hnk
  -- recombine with the outer constant
  unfold mockMajorant mockTailConst
  exact le_trans (mul_le_mul_of_nonneg_left hcore hK₀) (le_of_eq (by ring))

/-- The complement of `{1,…,N}` in `ℕ+` is a shifted copy of `ℕ`; the geometric series then gives the
    closed form. -/
def tailEquiv (N : ℕ) : ℕ ≃ {x : ℕ+ // x ∉ truncWindow N} where
  toFun i := ⟨⟨N + 1 + i, by omega⟩, fun h => by
    have h' : N + 1 + i ≤ N := mem_truncWindow.1 h
    omega⟩
  invFun x := ((x : ℕ+) : ℕ) - (N + 1)
  left_inv i := by
    show N + 1 + i - (N + 1) = i
    omega
  right_inv x := by
    have hx : N + 1 ≤ ((x : ℕ+) : ℕ) := by
      have hmem := x.prop
      rw [mem_truncWindow] at hmem
      omega
    apply Subtype.ext
    apply PNat.coe_inj.mp
    show N + 1 + (((x : ℕ+) : ℕ) - (N + 1)) = ((x : ℕ+) : ℕ)
    omega

theorem tsum_geometric_tail {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), ρ ^ (((n : ℕ+)) : ℕ)
      = ρ ^ (N + 1) / (1 - ρ) := by
  rw [← Equiv.tsum_eq (tailEquiv N) (fun n => ρ ^ (((n : ℕ+)) : ℕ))]
  have hterm : ∀ i : ℕ, ρ ^ ((((tailEquiv N i : {x : ℕ+ // x ∉ truncWindow N}) : ℕ+)) : ℕ)
      = ρ ^ (N + 1) * ρ ^ i := fun i => by
    show ρ ^ (N + 1 + i) = ρ ^ (N + 1) * ρ ^ i
    rw [pow_add]
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

/-- **The tail bound of the majorant.** `Summable.tsum_mono` with the pointwise bound, then the closed
    form of the geometric tail. -/
theorem mockMajorant_tail_le (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), mockMajorant C p m y ↑n
      ≤ mockTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1)
          / (1 - Real.exp (-(π*y))) := by
  have hρ0 : 0 < Real.exp (-(π*y)) := Real.exp_pos _
  have hρ1 : Real.exp (-(π*y)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < π * y := by positivity
    linarith
  have hgeo : Summable (fun n : ℕ+ => (Real.exp (-(π*y))) ^ (n : ℕ)) := by
    exact
      (summable_geometric_of_lt_one hρ0.le hρ1).comp_injective PNat.coe_injective
  have hsum1 : Summable (fun n : {x : ℕ+ // x ∉ truncWindow N} => mockMajorant C p m y ↑n) :=
    (summable_mockMajorant m hy).subtype _
  have hsum2 : Summable (fun n : {x : ℕ+ // x ∉ truncWindow N} =>
      mockTailConst C p m y * (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ)) :=
    (hgeo.mul_left _).subtype _
  calc ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), mockMajorant C p m y ↑n
      ≤ ∑' (n : {x : ℕ+ // x ∉ truncWindow N}),
          mockTailConst C p m y * (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ) :=
        Summable.tsum_mono hsum1 hsum2 (fun n => mockMajorant_le_geometric C hC p m hy ↑n)
    _ = mockTailConst C p m y
          * ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ) :=
        tsum_mul_left
    _ = mockTailConst C p m y * ((Real.exp (-(π*y))) ^ (N + 1) / (1 - Real.exp (-(π*y)))) := by
        rw [tsum_geometric_tail hρ0.le hρ1 N]
    _ = mockTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1) / (1 - Real.exp (-(π*y))) := by
        ring

/-- **The bound inverts**: `truncationBound ≤ N` gives
    `log(K/(ε(1-ρ)))/(πy) ≤ N < N+1`; multiply by `πy > 0`, exponentiate, and rearrange with
    `0 < 1-ρ`. In the degenerate case `K ≤ 0` the left side is `≤ 0 < ε`. -/
theorem truncationBound_spec (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y ε : ℝ} (hy : 0 < y)
    (hε : 0 < ε) {N : ℕ} (hN : truncationBound C p m y ε ≤ N) :
    mockTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1)
        / (1 - Real.exp (-(π*y))) ≤ ε := by
  have hπy : 0 < π * y := by positivity
  have hρ0 : 0 < Real.exp (-(π*y)) := Real.exp_pos _
  have hρ1 : Real.exp (-(π*y)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h1ρ : 0 < 1 - Real.exp (-(π*y)) := by linarith
  set K := mockTailConst C p m y with hKdef
  rcases le_or_gt K 0 with hK0 | hK0
  · -- degenerate constant: whole expression is ≤ 0 < ε
    have hnum : K * (Real.exp (-(π*y)))^(N+1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK0 (pow_pos hρ0 _).le
    have : K * (Real.exp (-(π*y)))^(N+1) / (1 - Real.exp (-(π*y))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum h1ρ.le
    linarith
  · -- main case: unwind the ⌈…⌉₊
    have hL : Real.log (K / (ε * (1 - Real.exp (-(π*y))))) / (π*y) ≤ (N : ℝ) := by
      have h := hN
      rw [truncationBound, ← hKdef] at h
      exact_mod_cast Nat.ceil_le.mp h
    rw [div_le_iff₀ hπy] at hL
    have harg : 0 < K / (ε * (1 - Real.exp (-(π*y)))) := by positivity
    have hexp : K / (ε * (1 - Real.exp (-(π*y)))) ≤ Real.exp (π*y*((N:ℝ)+1)) := by
      rw [← Real.exp_log harg]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ε * (1 - Real.exp (-(π*y))))] at hexp
    have hpow : (Real.exp (-(π*y)))^(N+1) = (Real.exp (π*y*((N:ℝ)+1)))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      push_cast
      ring_nf
    rw [div_le_iff₀ h1ρ, hpow, mul_inv_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos (π*y*((N:ℝ)+1))]

/-- **An explicit truncation index for `F⁻`.**
    If `truncationBound ≤ N` then the partial sum over `{1,…,N}` is within `ε` of the series.
    `0 ≤ C` comes from `hb 1` (`‖b 1‖ ≤ C·1^p`). -/
theorem local_computability (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : truncationBound C p m τ.im ε ≤ N) :
    ‖mockNonholo b m τ - mockTruncate b m τ (truncWindow N)‖ ≤ ε := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (b 1)) (by simpa using hb 1)
  refine le_trans (norm_mockNonholo_sub_truncate_le b m hm τ hb (truncWindow N)) ?_
  refine le_trans (mockMajorant_tail_le C hC p m τ.im_pos N) ?_
  exact truncationBound_spec C hC p m τ.im_pos hε hN

/-- Weight `k = -10` instance (`m = 11`, shadow `= Δ`): trivial specialization. -/
theorem local_computability_weight_neg10 (b : ℕ+ → ℂ) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : truncationBound C p 11 τ.im ε ≤ N) :
    ‖mockNonholo b 11 τ - mockTruncate b 11 τ (truncWindow N)‖ ≤ ε :=
  local_computability b 11 (by norm_num) τ hb hε hN

/-! ## Checking `truncationBound ≤ N` for concrete data

    `truncationBound` is noncomputable (`Real.log`, `Real.exp`, `π`). These lemmas prove
    `truncationBound ≤ N` for a **literal `N` and rational data**, by reducing it to inequalities on
    quantities that `Enclosures` bounds (`logI`, `piI`, `expI`). -/

/-- **Core inversion** — `truncationBound ≤ N` follows from a `log`-bound: it suffices that the
    log of the tail argument is bounded by `N·(π·y)`. No enclosure needed yet; this is the
    clean reduction of the `⌈…⌉₊` to a checkable real inequality. -/
theorem truncationBound_le_of_log_bound (C : ℝ) (p m : ℕ) {y ε : ℝ} (hy : 0 < y) {N : ℕ}
    (h : Real.log (mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y))))) ≤ (N : ℝ) * (π * y)) :
    truncationBound C p m y ε ≤ N := by
  unfold truncationBound
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0:ℝ) < π * y)]
  exact h

/-! ### The rational tail-constant upper bound (the mechanical enclosure of `mockTailConst`) -/

/-- Rational lower/upper brackets for `π` (from `Real.pi_gt_d6` / `Real.pi_lt_d6`). -/
def piLoQ : ℚ := 3141592 / 1000000
def piHiQ : ℚ := 3141593 / 1000000

theorem piLoQ_le_pi : (piLoQ : ℝ) ≤ π := by rw [piLoQ]; push_cast; linarith [Real.pi_gt_d6]
theorem pi_le_piHiQ : π ≤ (piHiQ : ℝ) := by rw [piHiQ]; push_cast; linarith [Real.pi_lt_d6]

/-- **Rational upper bound on `mockTailConst`** for rational data (`C ≤ Cub`, `y = yq > 0`):
    the sum's `π` is raised to `piHiQ`, the denominator's `π` lowered to `piLoQ`. Fully rational,
    `norm_num`-evaluable — the enclosure that supplies `hargUB` to `truncationBound_le_of_argUB`. -/
def mockTailConstUB (Cub : ℚ) (p m : ℕ) (yq : ℚ) : ℚ :=
  Cub * (Nat.factorial (m-1) : ℚ) * (∑ j ∈ Finset.range m, (4*piHiQ*yq)^j / (Nat.factorial j : ℚ))
    * (Nat.factorial (p+m-1) : ℚ) / (piLoQ*yq)^(p+m-1)

theorem mockTailConst_le_ub (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y : ℝ}
    (Cub yq : ℚ) (hCub : C ≤ (Cub : ℝ)) (hyq_pos : 0 < yq) (hyq : y = (yq : ℝ)) :
    mockTailConst C p m y ≤ (mockTailConstUB Cub p m yq : ℝ) := by
  have hpiLo : (0 : ℝ) < π := Real.pi_pos
  have hyqr : (0 : ℝ) < (yq : ℝ) := by exact_mod_cast hyq_pos
  have hpiHiQ : (0 : ℝ) < (piHiQ : ℝ) := by rw [piHiQ]; norm_num
  have hpiLoQ : (0 : ℝ) < (piLoQ : ℝ) := by rw [piLoQ]; norm_num
  have hCub_nonneg : (0 : ℝ) ≤ (Cub : ℝ) := le_trans hC hCub
  have hyr : (0 : ℝ) < y := by rw [hyq]; exact hyqr
  have h4piy : (0 : ℝ) ≤ 4 * π * y := mul_nonneg (mul_nonneg (by norm_num) hpiLo.le) hyr.le
  have h4Hi : (0 : ℝ) ≤ 4 * (piHiQ : ℝ) * (yq : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hpiHiQ.le) hyqr.le
  have hLoyq_nn : (0 : ℝ) ≤ (piLoQ : ℝ) * (yq : ℝ) := mul_nonneg hpiLoQ.le hyqr.le
  have hLoyq_pos : (0 : ℝ) < (piLoQ : ℝ) * (yq : ℝ) := mul_pos hpiLoQ hyqr
  -- lower bound the denominator power: (piLoQ·yq)^(p+m-1) ≤ (π·y)^(p+m-1), both positive
  have hbase_le : (piLoQ : ℝ) * (yq : ℝ) ≤ π * y := by
    rw [hyq]; exact mul_le_mul_of_nonneg_right piLoQ_le_pi hyqr.le
  have hden_le : ((piLoQ : ℝ) * (yq : ℝ)) ^ (p+m-1) ≤ (π * y) ^ (p+m-1) :=
    pow_le_pow_left₀ hLoyq_nn hbase_le _
  have hden_pos : (0 : ℝ) < ((piLoQ : ℝ) * (yq : ℝ)) ^ (p+m-1) := pow_pos hLoyq_pos _
  -- upper bound the sum: each (4πy)^j ≤ (4·piHiQ·yq)^j
  have hSum : (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ))
      ≤ ∑ j ∈ Finset.range m, (4*(piHiQ : ℝ)*(yq : ℝ))^j / (Nat.factorial j : ℝ) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine pow_le_pow_left₀ h4piy ?_ j
    rw [hyq]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pi_le_piHiQ, hpiLo]) hyqr.le
  have hSum_nonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ) :=
    Finset.sum_nonneg (fun j _ => div_nonneg (pow_nonneg h4piy j) (by positivity))
  have hSUB_nonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.range m, (4*(piHiQ:ℝ)*(yq:ℝ))^j / (Nat.factorial j : ℝ) :=
    Finset.sum_nonneg (fun j _ => div_nonneg (pow_nonneg h4Hi j) (by positivity))
  have hnum_le : C * (Nat.factorial (m-1) : ℝ) * (∑ j ∈ Finset.range m, (4*π*y)^j / (Nat.factorial j : ℝ))
      ≤ (Cub : ℝ) * (Nat.factorial (m-1) : ℝ)
        * (∑ j ∈ Finset.range m, (4*(piHiQ:ℝ)*(yq:ℝ))^j / (Nat.factorial j : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCub (by positivity)) hSum hSum_nonneg
      (mul_nonneg hCub_nonneg (by positivity))
  have hnumU_nonneg : (0 : ℝ) ≤ (Cub : ℝ) * (Nat.factorial (m-1) : ℝ)
      * (∑ j ∈ Finset.range m, (4*(piHiQ:ℝ)*(yq:ℝ))^j / (Nat.factorial j : ℝ)) :=
    mul_nonneg (mul_nonneg hCub_nonneg (by positivity)) hSUB_nonneg
  unfold mockTailConst mockTailConstUB
  rw [← mul_div_assoc]
  push_cast
  refine div_le_div₀ (mul_nonneg hnumU_nonneg (by positivity)) ?_ hden_pos hden_le
  exact mul_le_mul_of_nonneg_right hnum_le (by positivity)

/-- **Rational reduction** — `truncationBound ≤ N` from a rational upper bound `argUB` on the
    tail argument and a rational lower bound `yLB` on `π·y`, via the crude `log x ≤ x − 1`.
    The remaining hypotheses `hargUB`/`harg_pos` are exactly what the enclosure layer supplies
    for concrete rational `(C,p,m,y,ε)` (an upper bound on `mockTailConst` over a lower bound on
    the denominator); the final `hN` is a **pure `ℚ` check** — the discharge is `norm_num`. -/
theorem truncationBound_le_of_argUB (C : ℝ) (p m : ℕ) {y ε : ℝ} (hy : 0 < y)
    (argUB yLB : ℚ) (hyLB_le : (yLB : ℝ) ≤ π * y)
    (harg_pos : 0 < mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y)))))
    (hargUB : mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y)))) ≤ (argUB : ℝ))
    {N : ℕ} (hN : argUB - 1 ≤ (N : ℚ) * yLB) :
    truncationBound C p m y ε ≤ N := by
  refine truncationBound_le_of_log_bound C p m hy ?_
  have hargUB_pos : (0 : ℝ) < (argUB : ℝ) := lt_of_lt_of_le harg_pos hargUB
  have hlog : Real.log (mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y))))) ≤ (argUB : ℝ) - 1 :=
    le_trans (Real.log_le_log harg_pos hargUB) (Real.log_le_sub_one_of_pos hargUB_pos)
  have hN_r : ((argUB : ℝ) - 1) ≤ (N : ℝ) * (yLB : ℝ) := by exact_mod_cast hN
  calc Real.log (mockTailConst C p m y / (ε * (1 - Real.exp (-(π*y)))))
      ≤ (argUB : ℝ) - 1 := hlog
    _ ≤ (N : ℝ) * (yLB : ℝ) := hN_r
    _ ≤ (N : ℝ) * (π * y) := mul_le_mul_of_nonneg_left hyLB_le (Nat.cast_nonneg N)

/-! ## The same for the shadow series `ξ(F⁻)`

  `shadowMajorant C p m y n = (C·(4π)^m) · (n^(p+m) · r^n)` with `r = e^(-2πy)` — the same
  shape as `mockMajorant` with `k' = p+m` (one degree higher: the `(4πn)^m`
  factor is explicit rather than bounded through `Γ`) and `K₀' = C·(4π)^m`. The same three steps apply;
  the inversion is the generic `tailBound_inversion`, so both sides share one proof. -/

/-- **Shadow tail constant**: `K₀'·k'!/(πy)^k'`, `k' = p+m`. -/
noncomputable def shadowTailConst (C : ℝ) (p m : ℕ) (y : ℝ) : ℝ :=
  (C * (4*π)^m) * ((Nat.factorial (p+m) : ℝ) / (π*y)^(p+m))

/-- **Shadow truncation index**: the `⌈…log…⌉` inversion for the `ξ(F⁻)` tail. -/
noncomputable def shadowTruncationBound (C : ℝ) (p m : ℕ) (y ε : ℝ) : ℕ :=
  ⌈Real.log (shadowTailConst C p m y / (ε * (1 - Real.exp (-(π*y))))) / (π*y)⌉₊

/-- Shadow poly-absorption (B1-mirror, `k := p+m`). -/
theorem shadowMajorant_le_geometric (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y : ℝ} (hy : 0 < y)
    (n : ℕ+) :
    shadowMajorant C p m y n ≤ shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (n : ℕ) := by
  have hπy : 0 < π * y := by positivity
  set k := p + m with hk
  have hK₀ : 0 ≤ C * (4*π)^m := mul_nonneg hC (by positivity)
  have hxk := Real.pow_div_factorial_le_exp (π * y * (n : ℕ)) (by positivity) k
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial k : ℝ))] at hxk
  have hnk : ((n : ℕ) : ℝ) ^ k ≤ (Nat.factorial k : ℝ) / (π*y)^k
      * Real.exp (π * y * (n : ℕ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hπy k)]
    calc ((n:ℕ):ℝ)^k * (π*y)^k = (π * y * (n:ℕ))^k := by rw [mul_pow]; ring
    _ ≤ Real.exp (π*y*(n:ℕ)) * (Nat.factorial k : ℝ) := hxk
    _ = (Nat.factorial k : ℝ) * Real.exp (π*y*(n:ℕ)) := mul_comm _ _
  have hE1 : (Real.exp (-(π*y)))^(n:ℕ) = Real.exp (-(π * y * (n:ℕ)))  := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hE2 : (Real.exp (-(2*π*y)))^(n:ℕ)
      = Real.exp (-(π * y * (n:ℕ))) * Real.exp (-(π * y * (n:ℕ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hcore : ((n:ℕ):ℝ)^k * (Real.exp (-(2*π*y)))^(n:ℕ)
      ≤ ((Nat.factorial k : ℝ) / (π*y)^k) * (Real.exp (-(π*y)))^(n:ℕ) := by
    rw [hE1, hE2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hnk
  unfold shadowMajorant shadowTailConst
  exact le_trans (mul_le_mul_of_nonneg_left hcore hK₀) (le_of_eq (by ring))

/-- Shadow majorant tail bound (B3-mirror). -/
theorem shadowMajorant_tail_le (C : ℝ) (hC : 0 ≤ C) (p m : ℕ) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), shadowMajorant C p m y ↑n
      ≤ shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1)
          / (1 - Real.exp (-(π*y))) := by
  have hρ0 : 0 < Real.exp (-(π*y)) := Real.exp_pos _
  have hρ1 : Real.exp (-(π*y)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < π * y := by positivity
    linarith
  have hgeo : Summable (fun n : ℕ+ => (Real.exp (-(π*y))) ^ (n : ℕ)) := by
    exact
      (summable_geometric_of_lt_one hρ0.le hρ1).comp_injective PNat.coe_injective
  have hsum1 : Summable (fun n : {x : ℕ+ // x ∉ truncWindow N} => shadowMajorant C p m y ↑n) :=
    (summable_shadowMajorant m hy).subtype _
  have hsum2 : Summable (fun n : {x : ℕ+ // x ∉ truncWindow N} =>
      shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ)) :=
    (hgeo.mul_left _).subtype _
  calc ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), shadowMajorant C p m y ↑n
      ≤ ∑' (n : {x : ℕ+ // x ∉ truncWindow N}),
          shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ) :=
        Summable.tsum_mono hsum1 hsum2 (fun n => shadowMajorant_le_geometric C hC p m hy ↑n)
    _ = shadowTailConst C p m y
          * ∑' (n : {x : ℕ+ // x ∉ truncWindow N}), (Real.exp (-(π*y))) ^ (((n : ℕ+)) : ℕ) :=
        tsum_mul_left
    _ = shadowTailConst C p m y * ((Real.exp (-(π*y))) ^ (N + 1) / (1 - Real.exp (-(π*y)))) := by
        rw [tsum_geometric_tail hρ0.le hρ1 N]
    _ = shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1) / (1 - Real.exp (-(π*y))) := by
        ring

/-- Generic `⌈log⌉`-inversion (factored so both the mock and shadow sides share one proof;
    any sign of `K` — `Real.log x = log |x|` handles negatives, `K = 0` is trivial). -/
theorem tailBound_inversion {K : ℝ} {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) {N : ℕ}
    (hN : ⌈Real.log (K / (ε * (1 - Real.exp (-(π*y))))) / (π*y)⌉₊ ≤ N) :
    K * (Real.exp (-(π*y))) ^ (N + 1) / (1 - Real.exp (-(π*y))) ≤ ε := by
  have hπy : 0 < π * y := by positivity
  have hρ0 : 0 < Real.exp (-(π*y)) := Real.exp_pos _
  have hρ1 : Real.exp (-(π*y)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h1ρ : 0 < 1 - Real.exp (-(π*y)) := by linarith
  rcases le_or_gt K 0 with hK0 | hK0
  · have hnum : K * (Real.exp (-(π*y)))^(N+1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK0 (pow_pos hρ0 _).le
    have : K * (Real.exp (-(π*y)))^(N+1) / (1 - Real.exp (-(π*y))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum h1ρ.le
    linarith
  · have hL : Real.log (K / (ε * (1 - Real.exp (-(π*y))))) / (π*y) ≤ (N : ℝ) :=
      Nat.ceil_le.mp hN
    rw [div_le_iff₀ hπy] at hL
    have harg : 0 < K / (ε * (1 - Real.exp (-(π*y)))) := by positivity
    have hexp : K / (ε * (1 - Real.exp (-(π*y)))) ≤ Real.exp (π*y*((N:ℝ)+1)) := by
      rw [← Real.exp_log harg]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ε * (1 - Real.exp (-(π*y))))] at hexp
    have hpow : (Real.exp (-(π*y)))^(N+1) = (Real.exp (π*y*((N:ℝ)+1)))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      push_cast
      ring_nf
    rw [div_le_iff₀ h1ρ, hpow, mul_inv_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos (π*y*((N:ℝ)+1))]

/-- The shadow bound inversion (B4-mirror, via the generic lemma). -/
theorem shadowTruncationBound_spec (C : ℝ) (p m : ℕ) {y ε : ℝ} (hy : 0 < y)
    (hε : 0 < ε) {N : ℕ} (hN : shadowTruncationBound C p m y ε ≤ N) :
    shadowTailConst C p m y * (Real.exp (-(π*y))) ^ (N + 1)
        / (1 - Real.exp (-(π*y))) ≤ ε :=
  tailBound_inversion hy hε hN

/-- **Shadow Local Computability Theorem**: the computable truncation index certifies the
    `ξ(F⁻)` shadow series within `ε` — the archimedean-place mirror of `local_computability`.
    Certificate: `(y = Im z, (C,p), m, ε, N ≥ shadowTruncationBound, this proof)`. -/
theorem shadow_local_computability (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : shadowTruncationBound C p m z.im ε ≤ N) :
    ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) z - shadowTruncate b m z (truncWindow N)‖ ≤ ε := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (b 1)) (by simpa using hb 1)
  refine le_trans (norm_xi_sub_shadowTruncate_le b m hm hz hb (truncWindow N)) ?_
  refine le_trans (shadowMajorant_tail_le C hC p m hz N) ?_
  exact shadowTruncationBound_spec C p m hz hε hN

/-- Weight `k = -10` instance of the shadow theorem (`m = 11`, shadow `= Δ`). -/
theorem shadow_local_computability_weight_neg10 (b : ℕ+ → ℂ) {z : ℂ} (hz : 0 < z.im)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : shadowTruncationBound C p 11 z.im ε ≤ N) :
    ‖xi (1 - (11 : ℤ)) (mockNonholoℂ b 11) z - shadowTruncate b 11 z (truncWindow N)‖ ≤ ε :=
  shadow_local_computability b 11 (by norm_num) hz hb hε hN

end SpectralArithmetic.HarmonicMaass.EffectiveMock
