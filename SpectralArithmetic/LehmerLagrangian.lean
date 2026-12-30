import SpectralArithmetic.Irreducibility
import SpectralArithmetic.ReciprocalPrimary
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The symplectic action of Lehmer's matrix over the field of two elements -/

namespace LehmerLagrangian

open Matrix

abbrev Index := Fin 5 ⊕ Fin 5
abbrev V := Index → ZMod 2

/-- Reduction of Lehmer's integral matrix in its original symplectic basis. -/
def M : Matrix Index Index (ZMod 2) := lehmerMatrix.map (Int.castRingHom (ZMod 2))

/-- The induced linear action on ten binary coordinates. -/
noncomputable def A : Module.End (ZMod 2) V := M.toLin'

/-- The standard symplectic form in the same coordinates. -/
noncomputable def B : LinearMap.BilinForm (ZMod 2) V := (J (Fin 5) (ZMod 2)).toBilin'

theorem B_nondegenerate : B.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    (isUnit_det_J (Fin 5) (ZMod 2)).ne_zero

theorem B_isAlt : B.IsAlt := by
  intro x
  rw [B, Matrix.toBilin'_apply', J, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, mul_comm, CharTwo.add_self_eq_zero]

theorem B_isRefl : B.IsRefl := B_isAlt.isRefl

theorem M_symplectic : Mᵀ * J (Fin 5) (ZMod 2) * M = J (Fin 5) (ZMod 2) := by
  let f := Int.castRingHom (ZMod 2)
  have hJ : (J (Fin 5) ℤ).map f = J (Fin 5) (ZMod 2) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [J, Matrix.map_apply, Matrix.one_apply, apply_ite, f]
  have h := congrArg f.mapMatrix (SymplecticGroup.mem_iff'.mp lehmerMatrix_mem)
  simpa only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map, hJ, M] using h

theorem A_preserves_B (x y : V) : B (A x) (A y) = B x y := by
  change B.comp A A x y = B x y
  rw [B, A, Matrix.toBilin'_comp, M_symplectic]

theorem A_charpoly : A.charpoly = lehmerPoly.map (Int.castRingHom (ZMod 2)) := by
  rw [A, Matrix.charpoly_toLin', M, Matrix.charpoly_map, lehmerMatrix_charpoly]

theorem finrank_V : Module.finrank (ZMod 2) V = 10 := by
  simp [V, Index]

/-- The reciprocal quintics of the binary Lehmer action cut out transverse Lagrangian
subspaces, each of dimension five with respect to the standard symplectic form. -/
theorem lehmer_mod2_transverse_lagrangians :
    let f := lehmerTrace.map (Int.castRingHom (ZMod 2))
    let U := LinearMap.ker (Polynomial.aeval A f)
    let W := LinearMap.ker (Polynomial.aeval A f.reverse)
    IsCompl U W ∧ B.orthogonal U = U ∧ B.orthogonal W = W ∧
      Module.finrank (ZMod 2) U = 5 ∧ Module.finrank (ZMod 2) W = 5 := by
  let f := lehmerTrace.map (Int.castRingHom (ZMod 2))
  obtain ⟨hf0, hcop, hprod⟩ := Irreducibility.lehmerPoly_mod2_reciprocal_factors
  obtain ⟨hcompl, hU, hW, hrank⟩ :=
    ReciprocalPrimary.lagrangian_primary_of_charpoly B A f B_nondegenerate
      A_preserves_B hf0 hcop (A_charpoly.trans hprod)
  have hdim := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_V] at hdim
  dsimp only [f] at hrank hdim
  exact ⟨hcompl, hU, hW, by omega, by omega⟩

end LehmerLagrangian
