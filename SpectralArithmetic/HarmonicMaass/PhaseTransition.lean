import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

namespace SpectralArithmetic.HarmonicMaass

/-- The Bost–Connes partition function `Σ n^{−β}` converges iff `β > 1`. -/
theorem bc_partition_summable_iff (β : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-β)) ↔ 1 < β := by
  rw [Real.summable_nat_rpow]
  constructor
  · intro h
    linarith
  · intro h
    linarith

-- The predicate changes across `β = 1`.
example : ¬ Summable (fun n : ℕ => (n : ℝ) ^ (-(1/2 : ℝ))) := by
  rw [bc_partition_summable_iff]
  norm_num

example : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
  rw [bc_partition_summable_iff]
  norm_num

end SpectralArithmetic.HarmonicMaass
