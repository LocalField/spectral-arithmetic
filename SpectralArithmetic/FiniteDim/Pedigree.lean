import SpectralArithmetic.FiniteDim.KroneckerSpectral
import SpectralArithmetic.FiniteDim.ArakiFiniteDim
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # `logRelModular` is the operator logarithm of `relModular`

`ArakiFiniteDim.lean` *defines* `logRelModular ρψ ρφ a := matLog ρψ * a - a * matLog ρφ` and builds
`arakiEntropy` on it. This file proves that this map is the logarithm of the
relative modular operator `relModular : a ↦ ρψ a ρφ⁻¹` (`logRelModular_eq_operator_log`).

**Proof.** `relModular` is a superoperator on `Matrix N N ℂ`, and `matLog` is defined on matrices. Under `vec`,
`relModular` is multiplication by the matrix `M := (ρφ⁻¹)ᵀ ⊗ₖ ρψ` (`relModularMat_mulVec_vec`), so its logarithm
is `matLog M`. `matLog_kronecker` splits that, `matLog_transpose` and `matLog_inv` give the first factor, and the
`vec` identities turn the result back into `logRelModular`.

The transpose comes from Mathlib's convention
`kronecker_mulVec_vec (A) (X) (B) : (B ⊗ₖ A) *ᵥ vec X = vec (A * X * Bᵀ)`: landing on
`ρψ * X * ρφ⁻¹` requires `Bᵀ = ρφ⁻¹`, i.e. `B = (ρφ⁻¹)ᵀ`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! ## §1 The transpose of a unitary conjugation -/

/-- `(star u)ᵀ`, bundled as a unitary. This is the change of basis that diagonalises `Mᵀ` when `u`
diagonalises `M`. -/
noncomputable def transposeUnitary (u : unitary (Matrix N N ℂ)) : unitary (Matrix N N ℂ) :=
  ⟨(star u : Matrix N N ℂ)ᵀ, by
    have h₁ : star ((star u : Matrix N N ℂ)ᵀ) = (u : Matrix N N ℂ)ᵀ := by
      ext i j; simp [star_eq_conjTranspose, conjTranspose_apply, transpose_apply]
    rw [Unitary.mem_iff, h₁, ← transpose_mul, ← transpose_mul]
    constructor
    · rw [Unitary.star_mul_self_of_mem u.2, transpose_one]
    · rw [Unitary.mul_star_self_of_mem u.2, transpose_one]⟩

@[simp]
theorem transposeUnitary_coe (u : unitary (Matrix N N ℂ)) :
    (transposeUnitary u : Matrix N N ℂ) = (star u : Matrix N N ℂ)ᵀ := rfl

@[simp]
theorem star_transposeUnitary_coe (u : unitary (Matrix N N ℂ)) :
    (star (transposeUnitary u) : Matrix N N ℂ) = (u : Matrix N N ℂ)ᵀ := by
  ext i j; simp [transposeUnitary, star_eq_conjTranspose, conjTranspose_apply, transpose_apply]

/-- **The one transpose identity.** Transposing a unitary conjugation is again a unitary
conjugation, by `transposeUnitary`. Everything else in this file is a corollary. -/
theorem transpose_conj_unitary (u : unitary (Matrix N N ℂ)) (D : Matrix N N ℂ) :
    ((u : Matrix N N ℂ) * D * (star u : Matrix N N ℂ))ᵀ
      = (transposeUnitary u : Matrix N N ℂ) * Dᵀ * (star (transposeUnitary u) : Matrix N N ℂ) := by
  rw [star_transposeUnitary_coe, transposeUnitary_coe, transpose_mul, transpose_mul, mul_assoc]

/-! ## §2 `matLog` under transpose and inverse -/

/-- `matLog` commutes with transpose. Both sides are the *same* unitary conjugation of the same
diagonal — `transpose_conj_unitary` applied to the spectral decomposition, twice. -/
theorem matLog_transpose {M : Matrix N N ℂ} (hM : M.PosDef) :
    matLog (Mᵀ) = (matLog M)ᵀ := by
  have hspec : M
      = (hM.isHermitian.eigenvectorUnitary : Matrix N N ℂ)
        * diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ))
        * (star hM.isHermitian.eigenvectorUnitary : Matrix N N ℂ) := by
    conv_lhs => rw [hM.isHermitian.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def, mul_assoc]
  have hdiagT : (diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ)))ᵀ
      = diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℝ) : ℂ)) := diagonal_transpose _
  -- LHS: transpose the decomposition, then read the calculus off the new basis.
  have hL : matLog (Mᵀ)
      = (transposeUnitary hM.isHermitian.eigenvectorUnitary : Matrix N N ℂ)
        * diagonal (fun i => (Real.log (hM.isHermitian.eigenvalues i) : ℂ))
        * (star (transposeUnitary hM.isHermitian.eigenvectorUnitary) : Matrix N N ℂ) := by
    show cfc Real.log (Mᵀ) = _
    conv_lhs => rw [hspec, transpose_conj_unitary, hdiagT]
    exact cfc_of_conj_diagonal _ Real.log _
  -- RHS: transpose the log's own decomposition — the same expression.
  rw [hL, matLog_eq_conj_diagonal hM, transpose_conj_unitary, diagonal_transpose]

/-- `matLog` of an inverse negates: `log (M⁻¹) = − log M`. -/
theorem matLog_inv {M : Matrix N N ℂ} (hM : M.PosDef) :
    matLog (M⁻¹) = - matLog M := by
  set U := (hM.isHermitian.eigenvectorUnitary : Matrix N N ℂ) with hU
  set lam := hM.isHermitian.eigenvalues with hlam
  have hspec : M = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hM.isHermitian.spectral_theorem]
    simp [hU, hlam, Unitary.conjStarAlgAut_apply, Function.comp_def, mul_assoc]
  have hne : ∀ i, ((lam i : ℝ) : ℂ) ≠ 0 := fun i => by
    simpa using (ne_of_gt (hM.eigenvalues_pos i))
  -- The inverse is the same conjugation with inverted eigenvalues.
  have hcancel : (fun i => ((lam i : ℝ) : ℂ) * (((lam i : ℝ) : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
    funext i; exact mul_inv_cancel₀ (hne i)
  have hinv : M⁻¹ = U * diagonal (fun i => (((lam i : ℝ) : ℂ))⁻¹) * star U := by
    apply Matrix.inv_eq_right_inv
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U,
      Unitary.star_mul_self_of_mem hM.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal, hcancel,
      diagonal_one, Matrix.one_mul,
      Unitary.mul_star_self_of_mem hM.isHermitian.eigenvectorUnitary.2]
  rw [hinv]
  have hcfc := cfc_of_conj_diagonal hM.isHermitian.eigenvectorUnitary Real.log
      (fun i => (lam i)⁻¹)
  have hcast : (fun i => (((lam i : ℝ)⁻¹ : ℝ) : ℂ)) = fun i => (((lam i : ℝ) : ℂ))⁻¹ := by
    funext i; push_cast; ring
  rw [hcast] at hcfc
  show cfc Real.log _ = _
  rw [hcfc, matLog_eq_conj_diagonal hM]
  have hlog : (fun i => (Real.log ((lam i)⁻¹) : ℂ)) = fun i => -((Real.log (lam i) : ℝ) : ℂ) := by
    funext i; rw [Real.log_inv]; push_cast; ring
  rw [hlog, ← diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]

/-! ## §3 The vectorised relative modular operator -/

/-- The matrix that `relModular` becomes under `vec`. -/
noncomputable def relModularMat (ρψ ρφ : Matrix N N ℂ) : Matrix (N × N) (N × N) ℂ :=
  (ρφ⁻¹)ᵀ ⊗ₖ ρψ

/-- **The intertwiner.** Under `vec`, `relModular` is multiplication by `relModularMat`.
The transpose in `relModularMat` is what `kronecker_mulVec_vec` requires. -/
theorem relModularMat_mulVec_vec (ρψ ρφ a : Matrix N N ℂ) :
    (relModularMat ρψ ρφ) *ᵥ (vec a) = vec (relModular ρψ ρφ a) := by
  rw [relModularMat, relModular, kronecker_mulVec_vec, transpose_transpose, mul_assoc]

/-- `relModularMat` is positive definite, which is the hypothesis
`matLog_kronecker` needs. -/
theorem relModularMat_posDef {ρψ ρφ : Matrix N N ℂ} (hψ : ρψ.PosDef) (hφ : ρφ.PosDef) :
    (relModularMat ρψ ρφ).PosDef :=
  Matrix.PosDef.kronecker (hφ.inv.transpose) hψ

/-! ## §4 The logarithm -/

/-- Under vectorisation, `logRelModular` *is* the logarithm of the relative
modular operator: `(matLog (relModularMat ρψ ρφ)) *ᵥ vec a = vec (logRelModular ρψ ρφ a)`. -/
theorem logRelModular_eq_operator_log {ρψ ρφ : Matrix N N ℂ}
    (hψ : ρψ.PosDef) (hφ : ρφ.PosDef) (a : Matrix N N ℂ) :
    (matLog (relModularMat ρψ ρφ)) *ᵥ (vec a) = vec (logRelModular ρψ ρφ a) := by
  -- Split the log across the Kronecker product, with the transpose factor handled by §2.
  rw [relModularMat,
    matLog_kronecker (hφ.inv.transpose) hψ,
    matLog_transpose hφ.inv, matLog_inv hφ]
  -- Devectorise each summand.
  rw [Matrix.add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec]
  simp only [transpose_transpose, transpose_one, Matrix.one_mul, Matrix.mul_one,
    transpose_neg, Matrix.mul_neg]
  rw [← vec_add, logRelModular]
  congr 1
  abel

end SpectralArithmetic.FiniteDim
