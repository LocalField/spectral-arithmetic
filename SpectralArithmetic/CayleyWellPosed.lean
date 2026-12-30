/-
# When the Cayley fixed-point equation is well posed

The convention is `cayley α A = (αI − A)(αI + A)⁻¹` (`CayleyTransform.lean`).

For a skew `A` the Cayley map `U = cayley 1 A` is orthogonal (`cayley_mem_orthogonal`), so its spectral
radius is exactly 1. The Neumann series `Σ Uᵏ` is therefore never summable, and the resolvent `(1 − U)⁻¹`
of the deep-equilibrium (DEQ) equation exists **off** the spectrum rather
than by convergence. This file makes that exact:

* `isUnit_det_one_add_of_isSkew` — `1 + A` is always invertible for real skew `A` (`xᵀ(1 + A)x = xᵀx`).
* `one_sub_cayley_one` — `1 − U = 2·A·(1 + A)⁻¹`.
* `isUnit_one_sub_cayley_one_iff` — **the DEQ is well-posed iff `A` is nonsingular.**
* `inv_one_sub_cayley_one` — the closed-form resolvent `(1 − U)⁻¹ = ½·(1 + A)·A⁻¹`.

So the conditioning of the equilibrium is a function of `A`'s smallest singular value, and the
condition `ρ(U) < 1` (Neumann) never holds: well-posedness is `σ_min(1 − U) > 0`, not `ρ < 1`.
-/
import SpectralArithmetic.CayleyTransform
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace SpectralArithmetic.Cayley

open Matrix

variable {n : ℕ}

/-- For a real skew matrix `A`, `1 + A` is invertible: if `(1 + A)v = 0` then
`0 = v ⬝ (1 + A)v = v ⬝ v + v ⬝ Av = v ⬝ v`, since `v ⬝ Av = 0` for skew `A`. -/
theorem isUnit_det_one_add_of_isSkew {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSkew A) :
    IsUnit (1 + A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hskew : v ⬝ᵥ (A *ᵥ v) = 0 := by
    have h1 : v ⬝ᵥ (A *ᵥ v) = (v ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec v A v
    have h2 : v ᵥ* A = -(A *ᵥ v) := by
      have : v ᵥ* A = v ᵥ* (Aᵀ)ᵀ := by rw [transpose_transpose]
      rw [this, Matrix.vecMul_transpose, hA, Matrix.neg_mulVec]
    rw [h2, neg_dotProduct] at h1
    rw [dotProduct_comm] at h1 ⊢
    linarith
  have hsum : v ⬝ᵥ ((1 + A) *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew, add_zero]
  rw [hAv, dotProduct_zero] at hsum
  exact hv (dotProduct_self_eq_zero.mp hsum.symm)

/-- **`1 − U = 2·A·(1 + A)⁻¹`** for `U = cayley 1 A`, whenever `1 + A` is invertible. -/
theorem one_sub_cayley_one {A : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit (1 + A).det) :
    1 - cayley 1 A = (2 : ℝ) • (A * (1 + A)⁻¹) := by
  have hN : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  unfold cayley
  rw [one_smul]
  calc 1 - (1 - A) * (1 + A)⁻¹ = (1 + A) * (1 + A)⁻¹ - (1 - A) * (1 + A)⁻¹ := by rw [hN]
    _ = ((1 + A) - (1 - A)) * (1 + A)⁻¹ := by rw [← Matrix.sub_mul]
    _ = (2 : ℝ) • (A * (1 + A)⁻¹) := by
      rw [show (1 + A) - (1 - A) = (2 : ℝ) • A by rw [two_smul]; abel, Matrix.smul_mul]

/-- **The DEQ is well-posed iff `A` is nonsingular**: `1 − cayley 1 A` is a unit exactly when `A` is
(given `1 + A` invertible, which holds for every skew `A` by `isUnit_det_one_add_of_isSkew`). -/
theorem isUnit_one_sub_cayley_one_iff {A : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit (1 + A).det) :
    IsUnit (1 - cayley 1 A).det ↔ IsUnit A.det := by
  rw [one_sub_cayley_one h, det_smul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  have hN : (1 + A).det ≠ 0 := h.ne_zero
  simp only [isUnit_iff_ne_zero, ne_eq, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    false_and, false_or, inv_eq_zero, hN, or_false]

/-- **The closed-form resolvent** at the critical point: `(1 − U)⁻¹ = ½·(1 + A)·A⁻¹`. -/
theorem inv_one_sub_cayley_one {A : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit (1 + A).det)
    (hA : IsUnit A.det) :
    (1 - cayley 1 A)⁻¹ = (1 / 2 : ℝ) • ((1 + A) * A⁻¹) := by
  rw [one_sub_cayley_one h]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcomm : A * (1 + A)⁻¹ * ((1 + A) * A⁻¹) = 1 := by
    calc A * (1 + A)⁻¹ * ((1 + A) * A⁻¹) = A * ((1 + A)⁻¹ * (1 + A)) * A⁻¹ := by noncomm_ring
      _ = A * A⁻¹ := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hA
  rw [hcomm]
  norm_num

/-- Both sides of the equivalence occur. `A = 0` is skew and singular, so `U = 1` and `1 − U = 0` is not a
unit; the rotation generator `[[0, −1], [1, 0]]` is skew and nonsingular. -/
example : ¬ IsUnit (1 - cayley 1 (0 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [isUnit_one_sub_cayley_one_iff (by simp)]
  simp [Matrix.det_zero]

end SpectralArithmetic.Cayley
