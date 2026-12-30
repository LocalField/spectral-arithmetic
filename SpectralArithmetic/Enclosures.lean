import SpectralArithmetic.WindowCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Size

set_option maxHeartbeats 1600000

/-! # Enclosures — rational interval bounds for `π`, `exp`, `log` and `γ`

Enclosures for use with `WindowCertificate`:

- `piI` — π (from Mathlib's `Real.pi_gt_d6`/`pi_lt_d6` digit bounds);
- `expQ q prec` — `Real.exp q` at a rational point: `Real.exp_bound` partial-sum-plus-tail
  on the range-reduced argument `q/2^k` (`k = (⌈|q|⌉₊).size`, so `|q/2^k| ≤ 1`), then the
  interval `pow` undoes the reduction (`exp q = exp(q/2^k)^(2^k)`);
- `expI I prec` — `exp` over an interval argument, by monotonicity of `exp` (endpoint
  evaluations);
- `boltzI n βI prec` — the Boltzmann weight `e^(−2πnβ)` for `β` in a rational interval,
  with certified π;
- a coarse enclosure of `log` over a positive interval, and of the Euler–Mascheroni constant `γ`.

`prec` is a number of terms: enclosures are sound for every `prec`, only their width varies. -/

namespace SpectralArithmetic.Window

open QInterval

/-! ## π -/

/-- π enclosed to six digits. -/
def piI : QInterval :=
  ⟨3141592/1000000, 3141593/1000000, by norm_num⟩

theorem piI_contains : piI.contains Real.pi := by
  simp only [contains, piI]
  constructor
  · have h := Real.pi_gt_d6
    norm_num at h ⊢
    linarith
  · have h := Real.pi_lt_d6
    norm_num at h ⊢
    linarith

/-! ## exp at a rational point -/

/-- Rational partial sum of the exponential series. -/
def expPartial (q : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, q ^ m / m.factorial

/-- Rational form of `Real.exp_bound`'s tail estimate. -/
def expErr (q : ℚ) (n : ℕ) : ℚ :=
  |q| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ)))

theorem expErr_nonneg (q : ℚ) (n : ℕ) : 0 ≤ expErr q n := by
  unfold expErr
  refine mul_nonneg (pow_nonneg (abs_nonneg _) _) (div_nonneg (by positivity) ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `exp` enclosure for a SMALL rational argument (`|q| ≤ 1`), `prec+1` series terms. -/
def expSmall (q : ℚ) (prec : ℕ) : QInterval :=
  (pure (expPartial q (prec + 1))).pad (expErr q (prec + 1)) (expErr_nonneg _ _)

theorem expSmall_contains {q : ℚ} (hq : |q| ≤ 1) (prec : ℕ) :
    (expSmall q prec).contains (Real.exp q) := by
  have hb := Real.exp_bound (x := (q : ℝ)) (by exact_mod_cast hq) (n := prec + 1) (by omega)
  have hsum : ((expPartial q (prec + 1) : ℚ) : ℝ)
      = ∑ m ∈ Finset.range (prec + 1), (q : ℝ) ^ m / m.factorial := by
    unfold expPartial
    push_cast
    rfl
  have herr : ((expErr q (prec + 1) : ℚ) : ℝ)
      = |(q : ℝ)| ^ (prec + 1)
        * (((prec + 1 : ℕ).succ : ℝ) / (((prec + 1).factorial : ℝ) * ((prec + 1 : ℕ) : ℝ))) := by
    unfold expErr
    push_cast
    ring
  refine pad_contains_of_dist (pure_contains _) (expErr_nonneg _ _) ?_
  rw [hsum, herr]
  exact hb

/-- Range-reduction exponent: `2^(scaleFactor q) ≥ |q|`. -/
def scaleFactor (q : ℚ) : ℕ := (⌈|q|⌉₊).size

theorem abs_div_two_pow_le_one (q : ℚ) : |q / 2 ^ scaleFactor q| ≤ 1 := by
  have h2 : (0 : ℚ) < 2 ^ scaleFactor q := by positivity
  have h1 : |q| ≤ (⌈|q|⌉₊ : ℚ) := Nat.le_ceil _
  have hsz : (⌈|q|⌉₊ : ℚ) ≤ (2 : ℚ) ^ scaleFactor q := by
    have := (Nat.lt_size_self ⌈|q|⌉₊).le
    exact_mod_cast this
  rw [abs_div, abs_of_pos h2, div_le_one h2]
  linarith

/-- `exp` enclosure at an arbitrary rational point. -/
def expQ (q : ℚ) (prec : ℕ) : QInterval :=
  (expSmall (q / 2 ^ scaleFactor q) prec).pow (2 ^ scaleFactor q)

theorem expQ_contains (q : ℚ) (prec : ℕ) : (expQ q prec).contains (Real.exp q) := by
  have hsmall := expSmall_contains (abs_div_two_pow_le_one q) prec
  have hpow := pow_contains hsmall (2 ^ scaleFactor q)
  have hexp : Real.exp q
      = (Real.exp ((q / 2 ^ scaleFactor q : ℚ) : ℝ)) ^ (2 ^ scaleFactor q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  unfold expQ
  rw [hexp]
  exact hpow

/-! ## exp over an interval argument (monotonicity) -/

/-- `exp` enclosure over an interval argument: evaluate at the endpoints. -/
def expI (I : QInterval) (prec : ℕ) : QInterval where
  lo := (expQ I.lo prec).lo
  hi := (expQ I.hi prec).hi
  hle := by
    have h1 := expQ_contains I.lo prec
    have h2 := expQ_contains I.hi prec
    have hm : Real.exp I.lo ≤ Real.exp I.hi :=
      Real.exp_le_exp.mpr (by exact_mod_cast I.hle)
    have hcast : (((expQ I.lo prec).lo : ℚ) : ℝ) ≤ (((expQ I.hi prec).hi : ℚ) : ℝ) :=
      le_trans h1.1 (le_trans hm h2.2)
    exact Rat.cast_le.mp hcast

theorem expI_contains {I : QInterval} {x : ℝ} (hx : I.contains x) (prec : ℕ) :
    (expI I prec).contains (Real.exp x) := by
  obtain ⟨h1, h2⟩ := hx
  have hlo := expQ_contains I.lo prec
  have hhi := expQ_contains I.hi prec
  refine ⟨?_, ?_⟩
  · show ((expQ I.lo prec).lo : ℝ) ≤ Real.exp x
    exact le_trans hlo.1 (Real.exp_le_exp.mpr h1)
  · show Real.exp x ≤ ((expQ I.hi prec).hi : ℝ)
    exact le_trans (Real.exp_le_exp.mpr h2) hhi.2

/-! ## log over a positive interval

  Crude but sound two-sided enclosure from the elementary bounds
  `1 − 1/x ≤ log x ≤ x − 1` (`Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos`).
  Loose far from `x = 1`: for example `log 10 ∈ [0.9, 9]`. A tighter version would use the series bound
  `Real.abs_log_sub_add_sum_range_le` after range reduction, as `expQ` does. -/

/-- `log` enclosure over a strictly-positive interval (`0 < I.lo`).
    `logI = [1 − 1/I.lo, I.hi − 1]`. -/
def logI (I : QInterval) (hlo : 0 < I.lo) : QInterval where
  lo := 1 - I.lo⁻¹
  hi := I.hi - 1
  hle := by
    have hsq : I.lo + I.lo⁻¹ - 2 = (I.lo - 1) ^ 2 / I.lo := by field_simp; ring
    have h2 : (2 : ℚ) ≤ I.lo + I.lo⁻¹ := by
      have : 0 ≤ (I.lo - 1) ^ 2 / I.lo := by positivity
      linarith [hsq ▸ this]
    nlinarith [I.hle, h2, hlo]

theorem logI_contains {I : QInterval} (hlo : 0 < I.lo) {x : ℝ} (h : I.contains x) :
    (logI I hlo).contains (Real.log x) := by
  obtain ⟨h1, h2⟩ := h
  have hlo_r : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
  have hxpos : 0 < x := lt_of_lt_of_le hlo_r h1
  refine ⟨?_, ?_⟩
  · -- 1 − 1/I.lo ≤ 1 − 1/x ≤ log x
    have hlb := Real.one_sub_inv_le_log_of_pos hxpos
    have hinv : x⁻¹ ≤ (I.lo : ℝ)⁻¹ := inv_anti₀ hlo_r h1
    simp only [logI]
    push_cast
    linarith
  · -- log x ≤ x − 1 ≤ I.hi − 1
    have hub := Real.log_le_sub_one_of_pos hxpos
    simp only [logI]
    push_cast
    linarith

/-! ## The Euler–Mascheroni constant

  Coarse rational enclosure `γ ∈ [1/2, 2/3]` from Mathlib's `one_half_lt_eulerMascheroniConstant`
  / `eulerMascheroniConstant_lt_two_thirds`. -/

/-- γ enclosed in `[1/2, 2/3]`. -/
def gammaI : QInterval := ⟨1/2, 2/3, by norm_num⟩

theorem gammaI_contains : gammaI.contains Real.eulerMascheroniConstant := by
  refine ⟨?_, ?_⟩
  · have := Real.one_half_lt_eulerMascheroniConstant; simp only [gammaI]; push_cast; linarith
  · have := Real.eulerMascheroniConstant_lt_two_thirds; simp only [gammaI]; push_cast; linarith


/-! ## The Boltzmann weight — the archimedean KMS-window entry -/

/-- Enclosure of `e^(−2πnβ)` for `β` in a rational interval (certified π). -/
def boltzI (n : ℕ) (βI : QInterval) (prec : ℕ) : QInterval :=
  expI ((pure (-(2 * (n : ℚ)))).mul (piI.mul βI)) prec

theorem boltzI_contains {βI : QInterval} {β : ℝ} (hβ : βI.contains β) (n : ℕ) (prec : ℕ) :
    (boltzI n βI prec).contains (Real.exp (-(2 * Real.pi * n * β))) := by
  have harg := mul_contains (pure_contains (-(2 * (n : ℚ)))) (mul_contains piI_contains hβ)
  have h := expI_contains harg prec
  have hcongr : Real.exp (((-(2 * (n : ℚ)) : ℚ) : ℝ) * (Real.pi * β))
      = Real.exp (-(2 * Real.pi * n * β)) := by
    congr 1
    push_cast
    ring
  rw [hcongr] at h
  exact h

end SpectralArithmetic.Window
