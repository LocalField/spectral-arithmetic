import Mathlib.Algebra.Tropical.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import SpectralArithmetic.FiniteDim.Gibbs

/-! # Maslov dequantization: the max-plus limit of log-sum-exp and of the free energy

Maslov dequantization deforms `(ℝ₊, +, ×)` along `Φ_h : x ↦ h·log x` into
`(ℝ, ⊕_h, +)` with `a ⊕_h b = h·log(e^{a/h} + e^{b/h})`. As `h → 0⁺` the deformed sum tends to
`max`, and the max-plus (tropical) semiring appears. In statistical mechanics `h = 1/β`.

* **The deformed sum**
  * `deqAdd`, with
    `max_le_deqAdd`/`deqAdd_le`: `max a b ≤ a ⊕_h b ≤ max a b + h·log 2`;
  * `deqAdd_tendsto`: `a ⊕_h b → max a b` as `h → 0⁺`;
  * `max_eq_tropical`: the limit is Mathlib's tropical sum on `OrderDual ℝ` (Mathlib's
    `Tropical` is min-plus; max-plus is its order dual);
  * `deq_mul`, `add_deqAdd`: `Φ_h` carries `×` to `+` exactly, and `+` distributes over `⊕_h`.
    So `(ℝ, ⊕_h, +)` is a semiring for every `h ≠ 0`, not only in the limit.
* **Log-sum-exp and the free energy**
  * `logSumExp_bounds`: `max xᵢ ≤ (1/β)·log ∑ᵢ e^{β xᵢ} ≤ max xᵢ + (log N)/β`, with
    `logSumExp_tendsto` its limit;
  * `freeEnergy_bounds`: for the partition function `Z` of `FiniteDim/Gibbs.lean`,
    `⨅ λᵢ − (log N)/β ≤ F_β ≤ ⨅ λᵢ` with `F_β = −(1/β)·log Z`, and `freeEnergy_deq`: `F_β → ⨅ λᵢ`
    as `β → ∞`. The error `(log N)/β` is explicit.
* **Two-state Legendre formula** [CC09]
  * `log_exp_add_exp_isGreatest`: `log(e^a + e^b) = max_{x∈[0,1]} S(x) + x a + (1−x) b`, with
    `S(x) = −x log x − (1−x) log(1−x)`;
  * the maximum is attained at the Gibbs weight `x₀ = e^a/(e^a + e^b)`.
  * This is `⊕_1` written as a Legendre transform: max-plus with an entropy term added gives back
    ordinary addition.

[CC09] A. Connes and C. Consani, *Characteristic 1, entropy and the absolute point*,
arXiv:0911.3537, where the formula appears in the construction of Witt rings in characteristic one.

**Scope.**
* This is not deformation quantization. `h` deforms *arithmetic* into an idempotent semiring; it is not
  Planck's constant on a Poisson algebra.
* The Legendre formula is proved for **two** states only.
* `freeEnergy_deq` is about the finite spectral sum `Z`, not the Bost–Connes `ζ(β)`. At finite `N` there is no
  phase transition (`FiniteDim/Gibbs.lean`), and the max-plus regime is `β ≫ log N`.
-/

namespace SpectralArithmetic.Dequantization

open Real Filter Topology

/-! ## The deformed sum and its max-plus limit -/

/-- Maslov's deformed sum `a ⊕_h b = h·log(e^{a/h} + e^{b/h})`, the pullback of `+` on `ℝ₊`
along `Φ_h = h·log`. -/
noncomputable def deqAdd (h a b : ℝ) : ℝ := h * Real.log (Real.exp (a / h) + Real.exp (b / h))

theorem max_le_deqAdd {h : ℝ} (hh : 0 < h) (a b : ℝ) : max a b ≤ deqAdd h a b := by
  have hpos : 0 < Real.exp (a / h) + Real.exp (b / h) := by positivity
  have key : max a b / h ≤ Real.log (Real.exp (a / h) + Real.exp (b / h)) := by
    rw [Real.le_log_iff_exp_le hpos]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; linarith [Real.exp_pos (a / h)]
    · rw [max_eq_left hab]; linarith [Real.exp_pos (b / h)]
  have h2 := mul_le_mul_of_nonneg_left key hh.le
  have h3 : h * (max a b / h) = max a b := by field_simp
  unfold deqAdd
  linarith

theorem deqAdd_le {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    deqAdd h a b ≤ max a b + h * Real.log 2 := by
  have hpos : 0 < Real.exp (a / h) + Real.exp (b / h) := by positivity
  have ha : Real.exp (a / h) ≤ Real.exp (max a b / h) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) hh.le)
  have hb : Real.exp (b / h) ≤ Real.exp (max a b / h) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) hh.le)
  have hlog : Real.log (Real.exp (a / h) + Real.exp (b / h)) ≤ Real.log 2 + max a b / h := by
    calc Real.log (Real.exp (a / h) + Real.exp (b / h))
        ≤ Real.log (2 * Real.exp (max a b / h)) := Real.log_le_log hpos (by linarith)
      _ = Real.log 2 + max a b / h := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  have h2 := mul_le_mul_of_nonneg_left hlog hh.le
  have h3 : h * (Real.log 2 + max a b / h) = max a b + h * Real.log 2 := by field_simp; ring
  unfold deqAdd
  linarith

/-- The bound of `deqAdd_le` is attained at `a = b`: `a ⊕_h a = a + h·log 2`. -/
theorem deqAdd_self {h : ℝ} (hh : h ≠ 0) (a : ℝ) : deqAdd h a a = a + h * Real.log 2 := by
  unfold deqAdd
  rw [← two_mul, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, mul_add]
  field_simp
  ring

/-- **Dequantization.** `a ⊕_h b → max a b` as `h → 0⁺`. -/
theorem deqAdd_tendsto (a b : ℝ) :
    Tendsto (fun h => deqAdd h a b) (𝓝[>] 0) (𝓝 (max a b)) := by
  have hup : Tendsto (fun h : ℝ => max a b + h * Real.log 2) (𝓝[>] 0) (𝓝 (max a b)) := by
    have hc : Continuous (fun h : ℝ => max a b + h * Real.log 2) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh using max_le_deqAdd hh a b
  · filter_upwards [self_mem_nhdsWithin] with h hh using deqAdd_le hh a b

/-- The limit is the **max-plus** sum: Mathlib's tropical addition on `OrderDual ℝ`. -/
theorem max_eq_tropical (a b : ℝ) :
    max a b = OrderDual.ofDual (MinTropical.untrop
      (MinTropical.trop (OrderDual.toDual a) + MinTropical.trop (OrderDual.toDual b))) := by
  simp [MinTropical.untrop_add]

/-- `Φ_h = h·log` carries multiplication to addition exactly, for every `h ≠ 0`. -/
theorem deq_mul {h : ℝ} (hh : h ≠ 0) (a b : ℝ) :
    h * Real.log (Real.exp (a / h) * Real.exp (b / h)) = a + b := by
  rw [← Real.exp_add, Real.log_exp]
  field_simp

/-- `+` distributes over `⊕_h`: the deformed structure is a semiring before the limit. -/
theorem add_deqAdd {h : ℝ} (hh : h ≠ 0) (a b c : ℝ) :
    a + deqAdd h b c = deqAdd h (a + b) (a + c) := by
  have hpos : 0 < Real.exp (b / h) + Real.exp (c / h) := by positivity
  have hsplit : Real.exp ((a + b) / h) + Real.exp ((a + c) / h)
      = Real.exp (a / h) * (Real.exp (b / h) + Real.exp (c / h)) := by
    rw [add_div, add_div, Real.exp_add, Real.exp_add]; ring
  unfold deqAdd
  rw [hsplit, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, mul_add]
  field_simp

/-! ## Log-sum-exp and the free energy, with an explicit error -/

section LogSumExp

variable {n : Type*} [Fintype n] [Nonempty n]

/-- **Log-sum-exp with an explicit error.**
`max xᵢ ≤ (1/β)·log ∑ᵢ e^{β xᵢ} ≤ max xᵢ + (log N)/β` for `β > 0`. -/
theorem logSumExp_bounds (x : n → ℝ) {β : ℝ} (hβ : 0 < β) :
    (⨆ i, x i) ≤ (1 / β) * Real.log (∑ i, Real.exp (β * x i)) ∧
      (1 / β) * Real.log (∑ i, Real.exp (β * x i))
        ≤ (⨆ i, x i) + Real.log (Fintype.card n) / β := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := x)
  set M := ⨆ i, x i with hM
  have hle : ∀ i, x i ≤ M := fun i => le_ciSup (Set.finite_range x).bddAbove i
  have hS : 0 < ∑ i, Real.exp (β * x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hlow : Real.exp (β * M) ≤ ∑ i, Real.exp (β * x i) := by
    rw [← hi₀]
    exact Finset.single_le_sum (f := fun i => Real.exp (β * x i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hup : ∑ i, Real.exp (β * x i) ≤ (Fintype.card n) * Real.exp (β * M) := by
    calc ∑ i, Real.exp (β * x i) ≤ ∑ _i : n, Real.exp (β * M) :=
          Finset.sum_le_sum fun i _ =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle i) hβ.le)
      _ = (Fintype.card n) * Real.exp (β * M) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : β * M ≤ Real.log (∑ i, Real.exp (β * x i)) := (Real.le_log_iff_exp_le hS).mpr hlow
  have hL2 : Real.log (∑ i, Real.exp (β * x i)) ≤ Real.log (Fintype.card n) + β * M := by
    calc Real.log (∑ i, Real.exp (β * x i))
        ≤ Real.log ((Fintype.card n) * Real.exp (β * M)) := Real.log_le_log hS hup
      _ = Real.log (Fintype.card n) + β * M := by
          rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor
  · rw [show (1 / β) * Real.log (∑ i, Real.exp (β * x i))
        = Real.log (∑ i, Real.exp (β * x i)) / β by ring, le_div_iff₀ hβ]
    linarith
  · rw [show (1 / β) * Real.log (∑ i, Real.exp (β * x i))
        = Real.log (∑ i, Real.exp (β * x i)) / β by ring, div_le_iff₀ hβ]
    have : (M + Real.log (Fintype.card n) / β) * β = β * M + Real.log (Fintype.card n) := by
      field_simp
    linarith

/-- `(1/β)·log ∑ᵢ e^{β xᵢ} → max xᵢ` as `β → ∞`. -/
theorem logSumExp_tendsto (x : n → ℝ) :
    Tendsto (fun β => (1 / β) * Real.log (∑ i, Real.exp (β * x i))) atTop (𝓝 (⨆ i, x i)) := by
  have hup : Tendsto (fun β : ℝ => (⨆ i, x i) + Real.log (Fintype.card n) / β) atTop
      (𝓝 (⨆ i, x i)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun β : ℝ => β) atTop atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ using (logSumExp_bounds x hβ).1
  · filter_upwards [eventually_gt_atTop 0] with β hβ using (logSumExp_bounds x hβ).2

end LogSumExp

section FreeEnergy

open SpectralArithmetic.FiniteDim

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

/-- **Free energy versus ground energy.**
`⨅ λᵢ − (log N)/β ≤ −(1/β)·log Z(β) ≤ ⨅ λᵢ` for `β > 0`. -/
theorem freeEnergy_bounds {β : ℝ} (hβ : 0 < β) :
    (⨅ i, hH.eigenvalues i) - Real.log (Fintype.card n) / β ≤ -(1 / β) * Real.log (Z hH β) ∧
      -(1 / β) * Real.log (Z hH β) ≤ ⨅ i, hH.eigenvalues i := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := hH.eigenvalues)
  set m := ⨅ i, hH.eigenvalues i with hm
  have hle : ∀ i, m ≤ hH.eigenvalues i := fun i => ciInf_le (Set.finite_range _).bddBelow i
  have hS : 0 < Z hH β := Z_pos hH β
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hlow : Real.exp (-β * m) ≤ Z hH β := by
    rw [← hi₀]
    exact Finset.single_le_sum (f := fun i => Real.exp (-β * hH.eigenvalues i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hup : Z hH β ≤ (Fintype.card n) * Real.exp (-β * m) := by
    calc Z hH β = ∑ i, Real.exp (-β * hH.eigenvalues i) := rfl
      _ ≤ ∑ _i : n, Real.exp (-β * m) :=
          Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (by nlinarith [hle i])
      _ = (Fintype.card n) * Real.exp (-β * m) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : -β * m ≤ Real.log (Z hH β) := (Real.le_log_iff_exp_le hS).mpr hlow
  have hL2 : Real.log (Z hH β) ≤ Real.log (Fintype.card n) + -β * m := by
    calc Real.log (Z hH β) ≤ Real.log ((Fintype.card n) * Real.exp (-β * m)) :=
          Real.log_le_log hS hup
      _ = Real.log (Fintype.card n) + -β * m := by
          rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hF : -(1 / β) * Real.log (Z hH β) = -Real.log (Z hH β) / β := by ring
  constructor
  · rw [hF, le_div_iff₀ hβ]
    have : (m - Real.log (Fintype.card n) / β) * β = m * β - Real.log (Fintype.card n) := by
      field_simp
    linarith
  · rw [hF, div_le_iff₀ hβ]
    linarith

/-- **Dequantization of the free energy.** `F_β = −(1/β)·log Z(β) → ⨅ λᵢ` as `β → ∞`:
the free energy tends to the ground energy. -/
theorem freeEnergy_deq :
    Tendsto (fun β => -(1 / β) * Real.log (Z hH β)) atTop (𝓝 (⨅ i, hH.eigenvalues i)) := by
  have hlow : Tendsto (fun β : ℝ => (⨅ i, hH.eigenvalues i) - Real.log (Fintype.card n) / β)
      atTop (𝓝 (⨅ i, hH.eigenvalues i)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun β : ℝ => β) atTop atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ using (freeEnergy_bounds hH hβ).1
  · filter_upwards [eventually_gt_atTop 0] with β hβ using (freeEnergy_bounds hH hβ).2

end FreeEnergy

/-! ## The two-state Legendre formula [CC09] -/

/-- The one-term Gibbs inequality behind the formula: for `Z > 0` and `y ≥ 0`,
`−y log y + y c ≤ e^c/Z − y + y log Z` (from `log t ≤ t − 1`). -/
theorem negMulLog_add_mul_le {Z : ℝ} (hZ : 0 < Z) (c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    negMulLog y + y * c ≤ Real.exp c / Z - y + y * Real.log Z := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [negMulLog_zero, zero_mul, add_zero, sub_zero]
    positivity
  · have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp c / (y * Z) by positivity)
    rw [Real.log_div (Real.exp_pos c).ne' (by positivity), Real.log_exp,
      Real.log_mul hy.ne' hZ.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hy.le
    have h3 : y * (Real.exp c / (y * Z) - 1) = Real.exp c / Z - y := by field_simp
    have h4 : y * (c - (Real.log y + Real.log Z)) = y * c - y * Real.log y - y * Real.log Z := by
      ring
    rw [h3, h4] at h2
    rw [Real.negMulLog]
    linarith

/-- Every two-state trial value is at most `log(e^a + e^b)`. -/
theorem twoState_le (a b : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    negMulLog x + negMulLog (1 - x) + x * a + (1 - x) * b
      ≤ Real.log (Real.exp a + Real.exp b) := by
  have hZ : 0 < Real.exp a + Real.exp b := by positivity
  have ha := negMulLog_add_mul_le hZ a hx0
  have hb := negMulLog_add_mul_le hZ b (sub_nonneg.mpr hx1)
  have hsum : Real.exp a / (Real.exp a + Real.exp b) + Real.exp b / (Real.exp a + Real.exp b)
      = 1 := by field_simp
  linarith

/-- The Gibbs weight `x₀ = e^a/(e^a + e^b)` attains `log(e^a + e^b)`. -/
theorem twoState_gibbs (a b : ℝ) :
    negMulLog (Real.exp a / (Real.exp a + Real.exp b))
        + negMulLog (1 - Real.exp a / (Real.exp a + Real.exp b))
        + Real.exp a / (Real.exp a + Real.exp b) * a
        + (1 - Real.exp a / (Real.exp a + Real.exp b)) * b
      = Real.log (Real.exp a + Real.exp b) := by
  have hZ : 0 < Real.exp a + Real.exp b := by positivity
  have h1 : 1 - Real.exp a / (Real.exp a + Real.exp b)
      = Real.exp b / (Real.exp a + Real.exp b) := by field_simp; ring
  rw [h1]
  simp only [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  field_simp
  ring

/-- **The free-energy formula of [CC09]**, two states:
`log(e^a + e^b) = max_{x ∈ [0,1]} (S(x) + x a + (1−x) b)` with
`S(x) = −x log x − (1−x) log(1−x)`, attained at the Gibbs weight. -/
theorem log_exp_add_exp_isGreatest (a b : ℝ) :
    IsGreatest ((fun x => negMulLog x + negMulLog (1 - x) + x * a + (1 - x) * b) '' Set.Icc 0 1)
      (Real.log (Real.exp a + Real.exp b)) := by
  have hZ : 0 < Real.exp a + Real.exp b := by positivity
  refine ⟨⟨Real.exp a / (Real.exp a + Real.exp b), ⟨by positivity, ?_⟩, twoState_gibbs a b⟩, ?_⟩
  · rw [div_le_one hZ]; linarith [Real.exp_pos b]
  · rintro _ ⟨x, hx, rfl⟩
    exact twoState_le a b hx.1 hx.2

end SpectralArithmetic.Dequantization
