/-
# The pseudo-unitary Cayley transform

The version of `CayleyTransform.lean` for a metric `η`. With `η = 1` the Cayley transform lands in the
orthogonal group `O(n)`; for an indefinite `η` it lands in the pseudo-orthogonal group `O(p,q)`.

The formula is the standard `(1 − X)(1 + X)⁻¹`, and `η` does not appear in it. The metric enters only
through the condition that the generator is `η`-skew. `Uᵀ η U = η` needs only that condition and the
invertibility of `1 + X`: neither `ηᵀ = η` nor `η² = 1`.
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing

namespace SpectralArithmetic.PseudoUnitary

open Matrix

variable {n : ℕ}

/-! ## 1. Indefinite metric, pseudo-unitary group, η-skew generators -/

/-- `η` is an indefinite signature metric: symmetric and involutory (`η² = 1`).

`cayley_mem_pseudoUnitary` below assumes neither, so it applies to any `η`, in particular to a positive
definite Gram matrix. In that case `⟪x,y⟫_η = xᴴ η y` is a genuine inner product and `U` is an isometry
of it. -/
structure SignatureMatrix (η : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : ηᵀ = η
  involutory : η * η = 1

/-- The pseudo-orthogonal group over `ℝ`: `U` preserves the metric `η`. -/
def IsPseudoUnitary (η U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * η * U = η

/-- `X` is `η`-skew-adjoint (the Lie algebra `𝔬(p,q)`): `Xᵀ η + η X = 0`. -/
def IsEtaSkew (η X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Xᵀ * η + η * X = 0

/-! ## 2. The (standard) Cayley map — η-free formula -/

/-- The standard Cayley transform `(1 − X)(1 + X)⁻¹`. No `η` inside; the metric only selects the
skew generators. Identical formula to `CayleyTransform.cayley` at scale `α = 1`. -/
noncomputable def cayley (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - X) * (1 + X)⁻¹

/-! ## 3. Preservation of the indefinite metric -/

/-- **Pseudo-Unitary Cayley.** For an `η`-skew generator `X` with `1 + X` invertible, the Cayley
transform `(1 − X)(1 + X)⁻¹` preserves `η`. Needs only η-skewness + invertibility — neither
symmetry nor involutivity of `η`. Generalizes `CayleyTransform.cayley_mem_orthogonal` (`η = 1`). -/
theorem cayley_mem_pseudoUnitary
    (η X : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsEtaSkew η X)
    (hinv : IsUnit (1 + X).det) :
    IsPseudoUnitary η (cayley X) := by
  unfold IsPseudoUnitary cayley
  -- η-skew as a rewrite: Xᵀ η = -(η X)
  have hXη : Xᵀ * η = -(η * X) := eq_neg_of_add_eq_zero_left hX
  set N := (1 + X : Matrix (Fin n) (Fin n) ℝ) with hN
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hinv
  have hNinvT : (N⁻¹)ᵀ * Nᵀ = 1 := by
    rw [← Matrix.transpose_mul, hNinv, Matrix.transpose_one]
  -- key sandwich identity: Mᵀ η M = Nᵀ η N  (both = η - η X²)
  have hkey : (1 - X)ᵀ * η * (1 - X) = Nᵀ * η * N := by
    rw [hN]
    simp only [transpose_sub, transpose_add, transpose_one, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [hXη]
    noncomm_ring
  rw [Matrix.transpose_mul]
  calc (N⁻¹)ᵀ * (1 - X)ᵀ * η * ((1 - X) * N⁻¹)
      = (N⁻¹)ᵀ * ((1 - X)ᵀ * η * (1 - X)) * N⁻¹ := by noncomm_ring
    _ = (N⁻¹)ᵀ * (Nᵀ * η * N) * N⁻¹ := by rw [hkey]
    _ = ((N⁻¹)ᵀ * Nᵀ) * η * (N * N⁻¹) := by noncomm_ring
    _ = 1 * η * 1 := by rw [hNinvT, hNinv]
    _ = η := by rw [Matrix.one_mul, Matrix.mul_one]

/-- The orthogonal case is `η = 1`: η-skew becomes ordinary skew `Xᵀ = -X`, and pseudo-unitary
becomes orthogonal `Uᵀ U = 1`. (Sanity link to `CayleyTransform.lean`.) -/
theorem isEtaSkew_one_iff (X : Matrix (Fin n) (Fin n) ℝ) :
    IsEtaSkew 1 X ↔ Xᵀ = -X := by
  unfold IsEtaSkew
  rw [Matrix.mul_one, Matrix.one_mul, add_eq_zero_iff_eq_neg]

end SpectralArithmetic.PseudoUnitary
