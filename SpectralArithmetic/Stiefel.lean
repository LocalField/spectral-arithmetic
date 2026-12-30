/- # The Stiefel manifold `V_k(ℝⁿ)`

The set of matrices `W` with `Wᵀ W = I_k`, its subspace topology, and the condensed set it defines
through `Pyknotic.continuousShadow`. No smooth structure is constructed.
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import SpectralArithmetic.Pyknotic

namespace SpectralArithmetic.Stiefel

open Matrix

variable (n k : ℕ)

/-! ## 1. The Stiefel manifold as a subset of matrices -/

/-- `Stiefel n k = { W ∈ ℝ^{n×k} | Wᵀ W = I_k }`. -/
def Stiefel : Set (Matrix (Fin n) (Fin k) ℝ) :=
  { W | Wᵀ * W = (1 : Matrix (Fin k) (Fin k) ℝ) }

@[simp]
theorem mem_Stiefel_iff (W : Matrix (Fin n) (Fin k) ℝ) :
    W ∈ Stiefel n k ↔ Wᵀ * W = 1 := Iff.rfl

theorem one_mem_Stiefel : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Stiefel n n := by
  simp [Stiefel, transpose_one]

/-! ## 2. Topology on the Stiefel manifold.

Inherits the subspace topology from `Matrix (Fin n) (Fin k) ℝ`, so that the condensed set below comes
from the topology and not from `Condensed.discrete`. -/

instance : TopologicalSpace (↥(Stiefel n k)) := inferInstance

/-! ## 3. Dimension

`stiefelDim n k = nk − k(k+1)/2` is the dimension of `V_k(ℝⁿ)` as a manifold. It is recorded as a
number; the manifold structure is not formalized here. -/

def stiefelDim : ℕ := n * k - k * (k + 1) / 2

/-! ## 4. The condensed set -/

/-- The condensed set of `Stiefel n k`, from its topology (not `Condensed.discrete`). -/
noncomputable def StiefelCond : CondensedSet :=
  SpectralArithmetic.Pyknotic.continuousShadow ↥(Stiefel n k)

end SpectralArithmetic.Stiefel
