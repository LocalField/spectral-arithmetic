/-
# Critical fugacity: where `Σₖ e^{−βk} Jᵏ` starts to converge

The statement is

  `Z_J(β) = Σₖ e^{−βk} Jᵏ` converges absolutely  ⟺  `ρ(J) < e^β`  ⟺  `β > β_c(J) := log ρ(J)`,

the same shape as `bc_partition_summable_iff` for the Bost–Connes system (`Σ n^{−β}` summable ⟺ `β > 1`).
`1/ρ(J) = e^{−β_c}` is the critical **fugacity** (the radius of convergence in `z = e^{−β}`), not a
temperature. The resolvent `(1 − J)⁻¹` is `Z_J(0)`, so Neumann convergence is `β_c(J) < 0`, i.e.
`ρ(J) < 1`; the Cayley fixed-point equation of `CayleyWellPosed.lean` sits exactly at `β_c = 0`.

Convention: this is the **norm** series `Σ e^{−βk}‖Jᵏ‖` (absolute convergence). The positive transfer
operator `X ↦ JXJᴴ` has spectral radius `ρ(J)²`, hence `β_c = 2 log ρ(J)`.

The same pair of level bounds that fixes the abscissa also fixes the **compute law** (last section):
below the abscissa the iteration count for `log(1/ε)` nats of precision is `~ log(1/ε)/log(1/ρ)`.
-/
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace SpectralArithmetic.CriticalFugacity

open Filter Topology
open scoped ENNReal NNReal

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] [NormOneClass 𝒜]

/-- `ρ(J)ᵏ ≤ ‖Jᵏ‖` for every `k` (the easy half of Gelfand). -/
theorem spectralRadius_pow_le_nnnorm_pow (J : 𝒜) (k : ℕ) :
    spectralRadius ℂ J ^ k ≤ (‖J ^ k‖₊ : ℝ≥0∞) := by
  rcases k with _ | m
  · simp
  · have h := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ J m
    rw [nnnorm_one, ENNReal.coe_one, ENNReal.one_rpow, mul_one] at h
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc spectralRadius ℂ J ^ (m + 1)
        ≤ ((‖J ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / (m + 1) : ℝ)) ^ (m + 1) := pow_le_pow_left₀ zero_le h _
      _ = (‖J ^ (m + 1)‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        push_cast
        rw [one_div, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]

omit [NormOneClass 𝒜] in
/-- Gelfand, in the form both proofs below use: if `ρ(J) < r` then eventually `‖Jᵏ‖ ≤ rᵏ`. -/
theorem eventually_norm_pow_le (J : 𝒜) {r : ℝ} (hρr : spectralRadius ℂ J < ENNReal.ofReal r) :
    ∀ᶠ k : ℕ in atTop, ‖J ^ k‖ ≤ r ^ k := by
  have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius J
  filter_upwards [hg.eventually (gt_mem_nhds hρr), eventually_ge_atTop 1] with k hk hk1
  have hk' : ‖J ^ k‖ ^ (1 / k : ℝ) < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  calc ‖J ^ k‖ = (‖J ^ k‖ ^ (1 / k : ℝ)) ^ (k : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ hkpos.ne',
          Real.rpow_one]
    _ ≤ r ^ k := pow_le_pow_left₀ (by positivity) hk'.le _

/-- **The J-half of the bridge.** The partition series `Σ e^{−βk}‖Jᵏ‖` is summable iff
`ρ(J) < e^β`, i.e. iff `β > β_c(J) = log ρ(J)`. -/
theorem jacobian_partition_summable_iff (J : 𝒜) (β : ℝ) :
    Summable (fun k : ℕ => Real.exp (-β * k) * ‖J ^ k‖) ↔
      spectralRadius ℂ J < ENNReal.ofReal (Real.exp β) := by
  constructor
  · intro hs
    by_contra hge
    push Not at hge
    -- every term is ≥ 1, so the terms cannot tend to 0
    have hterm : ∀ k : ℕ, 1 ≤ Real.exp (-β * k) * ‖J ^ k‖ := by
      intro k
      have h1 : ENNReal.ofReal (Real.exp β) ^ k ≤ (‖J ^ k‖₊ : ℝ≥0∞) :=
        (pow_le_pow_left₀ zero_le hge k).trans (spectralRadius_pow_le_nnnorm_pow J k)
      rw [← ENNReal.ofReal_pow (Real.exp_pos β).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_coe_nnreal, coe_nnnorm] at h1
      have h2 : Real.exp (k * β) ≤ ‖J ^ k‖ := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h1
      calc (1 : ℝ) = Real.exp (-β * k) * Real.exp (k * β) := by rw [← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (-β * k) * ‖J ^ k‖ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    obtain ⟨k, hk⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
    linarith [hterm k]
  · intro hlt
    obtain ⟨r, hr0, hρr, hrβ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hrβ' : r < Real.exp β := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos β)).mp hrβ
    -- Gelfand: eventually ‖Jᵏ‖^{1/k} < r, hence ‖Jᵏ‖ ≤ rᵏ
    have hev : ∀ᶠ k : ℕ in atTop, ‖J ^ k‖ ≤ r ^ k := eventually_norm_pow_le J hρr
    -- comparison with the geometric series of ratio r·e^{−β} < 1
    have hq0 : 0 ≤ r * Real.exp (-β) := by positivity
    have hq1 : r * Real.exp (-β) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos β)]
      exact hrβ'
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq0 hq1) ?_
    filter_upwards [hev] with k hk
    rw [Real.norm_of_nonneg (by positivity), mul_pow, ← Real.exp_nat_mul]
    calc Real.exp (-β * k) * ‖J ^ k‖ ≤ Real.exp (-β * k) * r ^ k :=
          mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = r ^ k * Real.exp (k * -β) := by ring_nf

/-! ## The abscissa lemma: one statement, both halves of the bridge

A partition function grouped by integer energy levels is `Σₖ e^{−βk} mₖ`, with `mₖ ≥ 0` the weight of level `k`.
Its abscissa is the exponential growth rate `g` of the level weights. Below, `g` is pinned by a lower bound
`c·e^{gk} ≤ mₖ` (which forces divergence at and below `g`) and an upper bound `mₖ ≤ e^{(g+ε)k}` eventually,
for every `ε > 0` (which gives convergence above `g`). The J-side is `mₖ = ‖Jᵏ‖`, `g = log ρ(J)`; the
Bost–Connes side is `mₖ = #{n : e^k ≤ n < e^{k+1}}`, `g = 1`. -/

/-- **The abscissa lemma.** -/
theorem abscissa_summable_iff {m : ℕ → ℝ} {g c : ℝ} (hc : 0 < c)
    (hlow : ∀ k : ℕ, c * Real.exp (g * k) ≤ m k)
    (hup : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, m k ≤ Real.exp ((g + ε) * k)) (β : ℝ) :
    Summable (fun k : ℕ => Real.exp (-β * k) * m k) ↔ g < β := by
  constructor
  · intro hs
    by_contra hle
    push Not at hle
    have hterm : ∀ k : ℕ, c ≤ Real.exp (-β * k) * m k := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc c ≤ c * Real.exp ((g - β) * k) := by
            have : 1 ≤ Real.exp ((g - β) * k) := Real.one_le_exp (by nlinarith)
            nlinarith
        _ = Real.exp (-β * k) * (c * Real.exp (g * k)) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-β * k) * m k := mul_le_mul_of_nonneg_left (hlow k) (Real.exp_pos _).le
    obtain ⟨k, hk⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hc)).exists
    linarith [hterm k]
  · intro hlt
    set ε := (β - g) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    have hq0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
    have hq1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq0 hq1) ?_
    filter_upwards [hup ε hεpos] with k hk
    have hm0 : 0 ≤ m k := le_trans (by positivity) (hlow k)
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
    calc Real.exp (-β * k) * m k ≤ Real.exp (-β * k) * Real.exp ((g + ε) * k) :=
          mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = Real.exp (k * -ε) := by rw [← Real.exp_add]; congr 1; rw [hε]; ring

/-- `ρ(J)` is finite, so it is the `ofReal` of its real value. -/
theorem spectralRadius_eq_ofReal_toReal (J : 𝒜) :
    spectralRadius ℂ J = ENNReal.ofReal (spectralRadius ℂ J).toReal :=
  (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) J))).symm

/-- The J-side lower level bound: `1·e^{(log ρ)k} = ρᵏ ≤ ‖Jᵏ‖`. -/
theorem jacobian_level_lower (J : 𝒜) (hρ : 0 < (spectralRadius ℂ J).toReal) (k : ℕ) :
    1 * Real.exp (Real.log (spectralRadius ℂ J).toReal * k) ≤ ‖J ^ k‖ := by
  have h1 := spectralRadius_pow_le_nnnorm_pow J k
  set ρ := (spectralRadius ℂ J).toReal with hρdef
  rw [one_mul, mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
  rw [spectralRadius_eq_ofReal_toReal J, ← hρdef, ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_coe_nnreal,
    coe_nnnorm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h1

/-- The J-side upper level bound (Gelfand): for every `ε > 0`, eventually `‖Jᵏ‖ ≤ e^{(log ρ + ε)k}`. -/
theorem jacobian_level_upper (J : 𝒜) (hρ : 0 < (spectralRadius ℂ J).toReal) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ‖J ^ k‖ ≤ Real.exp ((Real.log (spectralRadius ℂ J).toReal + ε) * k) := by
  intro ε hε
  have hlt : spectralRadius ℂ J < ENNReal.ofReal ((spectralRadius ℂ J).toReal * Real.exp ε) := by
    conv_lhs => rw [spectralRadius_eq_ofReal_toReal J]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (lt_mul_of_one_lt_right hρ (Real.one_lt_exp_iff.mpr hε))
  filter_upwards [eventually_norm_pow_le J hlt] with k hk
  rwa [mul_comm, Real.exp_nat_mul, Real.exp_add, Real.exp_log hρ]

/-- **The J-half as an instance of the abscissa lemma** (for `ρ(J) > 0`): `mₖ = ‖Jᵏ‖`, `g = log ρ(J)`,
`c = 1`. The lower bound is `ρᵏ ≤ ‖Jᵏ‖`; the upper bound is Gelfand's formula. -/
theorem jacobian_partition_summable_iff_abscissa (J : 𝒜) (hρ : 0 < (spectralRadius ℂ J).toReal) (β : ℝ) :
    Summable (fun k : ℕ => Real.exp (-β * k) * ‖J ^ k‖) ↔ Real.log (spectralRadius ℂ J).toReal < β :=
  abscissa_summable_iff one_pos (jacobian_level_lower J hρ) (jacobian_level_upper J hρ) β

/-! ## The Bost–Connes half as an instance of the same lemma

`Σ n^{−β}` grouped by the energy levels `log n ∈ [k, k+1)`. The level boundaries are `N k = ⌈e^k⌉₊`, so level
`k` holds the integers in `[N k, N (k+1))`, and their number `mₖ` grows like `e^k`: `g = 1`. -/

/-- The level boundaries `N k = ⌈e^k⌉₊`. -/
noncomputable def levelEdge (k : ℕ) : ℕ := ⌈Real.exp k⌉₊

/-- The level multiplicities `mₖ = N(k+1) − N(k)`. -/
noncomputable def levelCount (k : ℕ) : ℝ := (levelEdge (k + 1) : ℝ) - levelEdge k

theorem levelEdge_zero : levelEdge 0 = 1 := by simp [levelEdge]

theorem levelEdge_mono : Monotone levelEdge := fun a b hab =>
  Nat.ceil_mono (Real.exp_le_exp.mpr (by exact_mod_cast hab))

theorem le_levelEdge (k : ℕ) : Real.exp k ≤ levelEdge k := Nat.le_ceil _

theorem levelEdge_lt (k : ℕ) : (levelEdge k : ℝ) < Real.exp k + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le

/-- `(e − 2)·e^k ≤ mₖ`. -/
theorem levelCount_lower (k : ℕ) : (Real.exp 1 - 2) * Real.exp (1 * k) ≤ levelCount k := by
  have h1 := le_levelEdge (k + 1)
  have h2 := levelEdge_lt k
  have hk1 : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (Nat.cast_nonneg k)
  have hsplit : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp k := by
    rw [← Real.exp_add]; push_cast; ring_nf
  rw [one_mul, levelCount]
  rw [hsplit] at h1
  nlinarith

/-- `mₖ ≤ e·e^k`. -/
theorem levelCount_upper (k : ℕ) : levelCount k ≤ Real.exp 1 * Real.exp k := by
  have h1 := levelEdge_lt (k + 1)
  have h2 := le_levelEdge k
  have hk1 : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (Nat.cast_nonneg k)
  have hsplit : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp k := by
    rw [← Real.exp_add]; push_cast; ring_nf
  rw [levelCount]
  rw [hsplit] at h1
  linarith

/-- The block decomposition of a partial sum: `Σ_{n ∈ [1, N K)} f n = Σ_{k < K} Σ_{n ∈ [N k, N (k+1))} f n`. -/
theorem sum_Ico_levelEdge (f : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.Ico 1 (levelEdge K), f n
      = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n := by
  induction K with
  | zero => simp [levelEdge_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive]
    · rw [← levelEdge_zero]; exact levelEdge_mono (Nat.zero_le K)
    · exact levelEdge_mono (Nat.le_succ K)

/-- For nonnegative terms, a series is summable iff its level sums are. -/
theorem summable_iff_summable_levels {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Summable f ↔ Summable (fun k => ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n) := by
  have hb : ∀ k, 0 ≤ ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n :=
    fun k => Finset.sum_nonneg fun n _ => hf n
  have hrange : ∀ K, ∑ n ∈ Finset.range (levelEdge K), f n = f 0 + ∑ n ∈ Finset.Ico 1 (levelEdge K), f n := by
    intro K
    have h0 : 1 ≤ levelEdge K := by rw [← levelEdge_zero]; exact levelEdge_mono (Nat.zero_le K)
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) h0, Finset.sum_Ico_succ_top
      (Nat.zero_le 0), Finset.Ico_self, Finset.sum_empty, zero_add]
  constructor
  · intro hs
    refine summable_of_sum_range_le hb (c := ∑' n, f n + f 0) fun K => ?_
    rw [← sum_Ico_levelEdge]
    have := (hrange K).symm ▸ (hs.sum_le_tsum (Finset.range (levelEdge K)) fun n _ => hf n)
    linarith [hf 0]
  · intro hs
    refine summable_of_sum_range_le hf (c := f 0 + ∑' k, ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n)
      fun M => ?_
    have hM : M ≤ levelEdge M := by
      have h1 : (M : ℝ) + 1 ≤ Real.exp M := by
        have := Real.add_one_le_exp (M : ℝ); linarith
      have h2 := le_levelEdge M
      exact_mod_cast (show (M : ℝ) ≤ levelEdge M by linarith)
    calc ∑ n ∈ Finset.range M, f n ≤ ∑ n ∈ Finset.range (levelEdge M), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun n _ _ => hf n
      _ = f 0 + ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n := by
          rw [hrange, sum_Ico_levelEdge]
      _ ≤ f 0 + ∑' k, ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), f n := by
          gcongr; exact hs.sum_le_tsum _ fun k _ => hb k

/-- **The Bost–Connes partition function as an instance of the abscissa lemma**: `g = 1`, `c = e − 2`.
Same conclusion as `bc_partition_summable_iff` (`HarmonicMaass/PhaseTransition.lean`), now derived from the
same statement as the J-half. -/
theorem bc_partition_summable_iff_abscissa (β : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-β)) ↔ 1 < β := by
  have hf : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-β) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  rcases le_or_gt β 0 with hβ | hβ
  · -- β ≤ 0: every term with n ≥ 1 is ≥ 1, so no summability; and 1 < β fails
    refine ⟨fun hs => ?_, fun h => absurd h (by linarith)⟩
    exfalso
    obtain ⟨n, hn⟩ := ((hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).and
      (eventually_ge_atTop 1)).exists
    have : (1 : ℝ) ≤ (n : ℝ) ^ (-β) :=
      Real.one_le_rpow (by exact_mod_cast hn.2) (by linarith)
    linarith [hn.1]
  · have hc : 0 < Real.exp 1 - 2 := by have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    rw [summable_iff_summable_levels hf]
    -- the level sums are squeezed between e^{−β}·e^{−βk}·mₖ and e^{−βk}·mₖ
    have hbound : ∀ k : ℕ,
        Real.exp (-β) * (Real.exp (-β * k) * levelCount k)
          ≤ ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), (n : ℝ) ^ (-β) ∧
        ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), (n : ℝ) ^ (-β) ≤ Real.exp (-β * k) * levelCount k := by
      intro k
      have hcard : ((Finset.Ico (levelEdge k) (levelEdge (k + 1))).card : ℝ) = levelCount k := by
        rw [Nat.card_Ico, Nat.cast_sub (levelEdge_mono (Nat.le_succ k)), levelCount]
      have hterm : ∀ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)),
          Real.exp (-β) * Real.exp (-β * k) ≤ (n : ℝ) ^ (-β) ∧ (n : ℝ) ^ (-β) ≤ Real.exp (-β * k) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hlo : Real.exp k ≤ n := (le_levelEdge k).trans (by exact_mod_cast hn.1)
        have hhi : (n : ℝ) < Real.exp ((k + 1 : ℕ) : ℝ) := Nat.lt_ceil.mp hn.2
        have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hlo
        have hlog_lo : (k : ℝ) ≤ Real.log n := by rw [← Real.log_exp k]; exact Real.log_le_log (Real.exp_pos _) hlo
        have hlog_hi : Real.log n < (k : ℝ) + 1 := by
          have := Real.log_lt_log hnpos hhi; rw [Real.log_exp] at this; push_cast at this; exact this
        rw [Real.rpow_def_of_pos hnpos]
        constructor
        · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        · exact Real.exp_le_exp.mpr (by nlinarith)
      constructor
      · calc Real.exp (-β) * (Real.exp (-β * k) * levelCount k)
            = ∑ _n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), Real.exp (-β) * Real.exp (-β * k) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
          _ ≤ _ := Finset.sum_le_sum fun n hn => (hterm n hn).1
      · calc ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), (n : ℝ) ^ (-β)
            ≤ ∑ _n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), Real.exp (-β * k) :=
              Finset.sum_le_sum fun n hn => (hterm n hn).2
          _ = Real.exp (-β * k) * levelCount k := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hlev : ∀ k : ℕ, 0 ≤ Real.exp (-β * k) * levelCount k := fun k =>
      mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) (levelCount_lower k))
    rw [← abscissa_summable_iff hc levelCount_lower ?_ β]
    · constructor
      · intro hs
        have := (hs.mul_left (Real.exp β))
        refine Summable.of_nonneg_of_le hlev (fun k => ?_) this
        calc Real.exp (-β * k) * levelCount k
            = Real.exp β * (Real.exp (-β) * (Real.exp (-β * k) * levelCount k)) := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp β * ∑ n ∈ Finset.Ico (levelEdge k) (levelEdge (k + 1)), (n : ℝ) ^ (-β) :=
              mul_le_mul_of_nonneg_left (hbound k).1 (Real.exp_pos _).le
      · intro hs
        exact Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg fun n _ => hf n) (fun k => (hbound k).2) hs
    · intro ε hε
      filter_upwards [eventually_ge_atTop ⌈1 / ε⌉₊] with k hk
      have hk' : 1 ≤ ε * k := by
        have := (Nat.ceil_le.mp hk); rw [div_le_iff₀ hε] at this; linarith
      calc levelCount k ≤ Real.exp 1 * Real.exp k := levelCount_upper k
        _ = Real.exp (1 + k) := by rw [Real.exp_add]
        _ ≤ Real.exp ((1 + ε) * k) := Real.exp_le_exp.mpr (by nlinarith)

/-! ## The compute law: the same two bounds fix the iteration count

Below the abscissa (`g < 0`, a contraction) the level weights are error
bounds: `‖z_k − z*‖ ≤ ‖Jᵏ‖·‖z_0 − z*‖` for `z ↦ Jz + b`. The iteration count for `L = log(1/ε)` nats of
precision is the first passage of `mₖ` below `e^{−L}` (`firstPassage`), and the lower/upper pair that fixes
the abscissa also fixes its growth: `N(L)/L → 1/(−g)` (`firstPassage_div_tendsto`). On the J-side
`−g = log(1/ρ)`, so `N(ε) ~ log(1/ε)/log(1/ρ)` (`jacobian_computeLaw`, `jacobian_computeLaw_eps`): the
solve costs `1/log(1/ρ)` iterations per nat, and the cost diverges as `ρ → 1`, i.e. `β_c(J) → 0`, the
critical point where the Cayley fixed-point equation sits (`CayleyWellPosed.lean`). -/

/-- The first `k` with `mₖ ≤ e^{−L}` (`0` if there is none). -/
noncomputable def firstPassage (m : ℕ → ℝ) (L : ℝ) : ℕ := sInf {k : ℕ | m k ≤ Real.exp (-L)}

/-- If `mₖ ≤ e^{−sk}` for `k ≥ K`, the passage below `e^{−L}` has happened by `K + ⌈L/s⌉`. -/
theorem passage_mem {m : ℕ → ℝ} {s : ℝ} (hs : 0 < s) {K : ℕ}
    (hK : ∀ k ≥ K, m k ≤ Real.exp (-(s * k))) (L : ℝ) :
    K + ⌈L / s⌉₊ ∈ {k : ℕ | m k ≤ Real.exp (-L)} := by
  refine (hK _ (Nat.le_add_right _ _)).trans (Real.exp_le_exp.mpr ?_)
  have h1 : L / s ≤ ⌈L / s⌉₊ := Nat.le_ceil _
  have h2 : ((⌈L / s⌉₊ : ℕ) : ℝ) ≤ ((K + ⌈L / s⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have h3 : L ≤ s * ((K + ⌈L / s⌉₊ : ℕ) : ℝ) :=
    calc L = s * (L / s) := by field_simp
      _ ≤ s * ((K + ⌈L / s⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (h1.trans h2) hs.le
  linarith

/-- **Upper bound**: if `mₖ ≤ e^{−sk}` for `k ≥ K`, then `N(L) ≤ K + L/s + 1` for `L ≥ 0`. -/
theorem firstPassage_le {m : ℕ → ℝ} {s : ℝ} (hs : 0 < s) {K : ℕ}
    (hK : ∀ k ≥ K, m k ≤ Real.exp (-(s * k))) {L : ℝ} (hL : 0 ≤ L) :
    (firstPassage m L : ℝ) ≤ K + L / s + 1 := by
  have hle : firstPassage m L ≤ K + ⌈L / s⌉₊ := Nat.sInf_le (passage_mem hs hK L)
  calc (firstPassage m L : ℝ) ≤ ((K + ⌈L / s⌉₊ : ℕ) : ℝ) := by exact_mod_cast hle
    _ = K + (⌈L / s⌉₊ : ℝ) := by push_cast; ring
    _ ≤ K + (L / s + 1) := by gcongr; exact (Nat.ceil_lt_add_one (div_nonneg hL hs.le)).le
    _ = K + L / s + 1 := by ring

/-- **Lower bound**: if `c·e^{gk} ≤ mₖ` and the passage happens, then `(L + log c)/(−g) ≤ N(L)`. -/
theorem le_firstPassage {m : ℕ → ℝ} {g c : ℝ} (hg : g < 0) (hc : 0 < c)
    (hlow : ∀ k : ℕ, c * Real.exp (g * k) ≤ m k) {L : ℝ}
    (hne : {k : ℕ | m k ≤ Real.exp (-L)}.Nonempty) :
    (L + Real.log c) / (-g) ≤ firstPassage m L := by
  have hmem : firstPassage m L ∈ {k : ℕ | m k ≤ Real.exp (-L)} := Nat.sInf_mem hne
  set N := firstPassage m L
  have h1 : c * Real.exp (g * N) ≤ Real.exp (-L) := (hlow N).trans hmem
  have h2 : Real.log c + g * N ≤ -L := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The compute law.** Under the abscissa bounds with `g < 0`, `N(L)/L → 1/(−g)`. -/
theorem firstPassage_div_tendsto {m : ℕ → ℝ} {g c : ℝ} (hg : g < 0) (hc : 0 < c)
    (hlow : ∀ k : ℕ, c * Real.exp (g * k) ≤ m k)
    (hup : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, m k ≤ Real.exp ((g + ε) * k)) :
    Tendsto (fun L : ℝ => (firstPassage m L : ℝ) / L) atTop (𝓝 (1 / -g)) := by
  have hga : 0 < -g := by linarith
  -- `hup` at `ε < −g` is a decay bound at rate `s = −(g + ε) > 0`
  have hrate : ∀ ε, 0 < ε → ε < -g →
      ∃ K : ℕ, ∀ k ≥ K, m k ≤ Real.exp (-(-(g + ε) * k)) := by
    intro ε hε _
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hup ε hε)
    exact ⟨K, fun k hk => by rw [neg_mul, neg_neg]; exact hK k hk⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower: `N(L)/L ≥ 1/(−g) + (log c/(−g))·L⁻¹ → 1/(−g)`
    have hlim : Tendsto (fun L : ℝ => 1 / -g + Real.log c / -g * L⁻¹) atTop (𝓝 (1 / -g)) := by
      have := (tendsto_const_nhds (x := 1 / -g)).add
        ((tendsto_const_nhds (x := Real.log c / -g)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
      rwa [mul_zero, add_zero] at this
    obtain ⟨K, hK⟩ := hrate (-g / 2) (by linarith) (by linarith)
    filter_upwards [(tendsto_order.1 hlim).1 a ha, eventually_gt_atTop 0] with L hL hLpos
    refine hL.trans_le ?_
    have h := le_firstPassage hg hc hlow ⟨_, passage_mem (by linarith) hK L⟩
    rw [le_div_iff₀ hLpos]
    calc (1 / -g + Real.log c / -g * L⁻¹) * L = (L + Real.log c) / -g := by field_simp; ring
      _ ≤ _ := h
  · -- upper: pick `ε` with `1/(−(g + ε)) < b`; then `N(L)/L ≤ (K + 1)·L⁻¹ + 1/s → 1/s < b`
    have hb0 : 0 < b := lt_trans (by positivity) hb
    have hbinv : 1 / b < -g := (one_div_lt hga hb0).mp hb
    set ε := (-g - 1 / b) / 2 with hεdef
    have hb1 : 0 < 1 / b := by positivity
    have hε : 0 < ε := by rw [hεdef]; linarith
    have hεg : ε < -g := by rw [hεdef]; linarith
    set s := -(g + ε) with hsdef
    have hs : 1 / b < s := by rw [hsdef, hεdef]; linarith
    have hs0 : 0 < s := lt_trans hb1 hs
    have hsb : 1 / s < b := (one_div_lt hb0 hs0).mp hs
    obtain ⟨K, hK⟩ := hrate ε hε hεg
    have hlim : Tendsto (fun L : ℝ => ((K : ℝ) + 1) * L⁻¹ + 1 / s) atTop (𝓝 (1 / s)) := by
      have := ((tendsto_const_nhds (x := (K : ℝ) + 1)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).add
        (tendsto_const_nhds (x := 1 / s))
      rwa [mul_zero, zero_add] at this
    filter_upwards [(tendsto_order.1 hlim).2 b hsb, eventually_gt_atTop 0] with L hL hLpos
    refine lt_of_le_of_lt ?_ hL
    rw [div_le_iff₀ hLpos]
    calc (firstPassage m L : ℝ) ≤ K + L / s + 1 := firstPassage_le hs0 hK hLpos.le
      _ = (((K : ℝ) + 1) * L⁻¹ + 1 / s) * L := by field_simp; ring

/-- **The compute law for the Jacobian**: for `0 < ρ(J) < 1`, the iterations needed to bring `‖Jᵏ‖` below
`e^{−L}` grow like `L/log(1/ρ)`. -/
theorem jacobian_computeLaw (J : 𝒜) (hρ : 0 < (spectralRadius ℂ J).toReal)
    (hρ1 : (spectralRadius ℂ J).toReal < 1) :
    Tendsto (fun L : ℝ => (firstPassage (fun k => ‖J ^ k‖) L : ℝ) / L) atTop
      (𝓝 (1 / Real.log (1 / (spectralRadius ℂ J).toReal))) := by
  have hg : Real.log (spectralRadius ℂ J).toReal < 0 := Real.log_neg hρ hρ1
  have h := firstPassage_div_tendsto hg one_pos (jacobian_level_lower J hρ) (jacobian_level_upper J hρ)
  rwa [one_div (spectralRadius ℂ J).toReal, Real.log_inv]

/-- **The same law in `ε`**: with `N(ε) = firstPassage (log(1/ε))`, `N(ε)/log(1/ε) → 1/log(1/ρ)` as
`ε → 0⁺`. -/
theorem jacobian_computeLaw_eps (J : 𝒜) (hρ : 0 < (spectralRadius ℂ J).toReal)
    (hρ1 : (spectralRadius ℂ J).toReal < 1) :
    Tendsto (fun ε : ℝ => (firstPassage (fun k => ‖J ^ k‖) (Real.log (1 / ε)) : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (1 / Real.log (1 / (spectralRadius ℂ J).toReal))) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact (jacobian_computeLaw J hρ hρ1).comp hlog

/-- `ρ(½) = ½` in `ℂ`. -/
theorem spectralRadius_half_toReal : (spectralRadius ℂ (2⁻¹ : ℂ)).toReal = 2⁻¹ := by
  have hσ : spectrum ℂ (2⁻¹ : ℂ) = {2⁻¹} := by simpa using spectrum.scalar_eq (𝕜 := ℂ) (A := ℂ) 2⁻¹
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]
  simp only [iSup_union, iSup_singleton]
  simp

/-- The hypotheses of the compute law can be met: for `J = ½` it reads `N(L)/L → 1/log 2`. -/
example : Tendsto (fun L : ℝ => (firstPassage (fun k => ‖(2⁻¹ : ℂ) ^ k‖) L : ℝ) / L) atTop
    (𝓝 (1 / Real.log 2)) := by
  have h := jacobian_computeLaw (2⁻¹ : ℂ) (by rw [spectralRadius_half_toReal]; norm_num)
    (by rw [spectralRadius_half_toReal]; norm_num)
  simpa [spectralRadius_half_toReal] using h

end SpectralArithmetic.CriticalFugacity
