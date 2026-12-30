import SpectralArithmetic.FiniteDim.Covariance

/-! # The continuous functional calculus reads off any diagonalization

* **`cfc_diagonal`**: `cfc f (diagonal d) = diagonal (f ∘ d)`, for every `f`;
* **`cfc_of_conj_diagonal`**: `cfc f (U · diagonal d · U*) = U · diagonal (f∘d) · U*` for `U`
  unitary. The calculus reads off an *arbitrary* unitary diagonalization, not just Mathlib's
  eigenbasis.

**Why the proof uses uniqueness.** Unfolding `Matrix.IsHermitian.cfc_eq` gives `U · diagonal(f∘eigenvalues) · U*`
with `U = eigenvectorUnitary (diagonal d)`. When `d` has repeated entries, that unitary is arbitrary on each
eigenspace, and the eigenvalues are the entries only up to a sort. So the proof goes through *uniqueness* of the
calculus instead: the star-algebra homomorphism `g ↦ diagonal (g ∘ d)` is continuous and sends
`id ↦ diagonal d`, so it is `cfcHom`.

The ℝ-spectrum of a matrix is finite (`Matrix.finite_real_spectrum`), hence discrete, so *every* `f` is continuous
on it (`continuousOn_of_finite_spectrum`) and `cfc_diagonal` needs no hypothesis on `f`.

`cfc_diagonal` is the case `U = 1`. The Kronecker case (`matLog_kronecker` in `KroneckerSpectral.lean`) is
`U = U_A ⊗ₖ U_B`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every real function is continuous on the ℝ-spectrum of a matrix, because that spectrum is
finite (`Matrix.finite_real_spectrum`), hence discrete. This removes the continuity side condition
from every spectral computation below. -/
theorem continuousOn_of_finite_spectrum (f : ℝ → ℝ) (a : Matrix n n ℂ) :
    ContinuousOn f (spectrum ℝ a) := by
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_of_discreteTopology

/-- Each diagonal entry lies in the ℝ-spectrum: `diagonal (d·) - (d i)•1` has a zero on its
diagonal, so its determinant vanishes and it is not a unit. -/
theorem diag_mem_spectrum (d : n → ℝ) (i : n) :
    (d i) ∈ spectrum ℝ (diagonal (fun j => (d j : ℂ))) := by
  rw [spectrum.mem_iff]; intro hu
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  apply hu.ne_zero
  have heq : algebraMap ℝ (Matrix n n ℂ) (d i) - diagonal (fun j => (d j : ℂ))
      = diagonal (fun j => ((d i : ℂ) - (d j : ℂ))) := by
    ext j k; by_cases h : j = k
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h]
  rw [heq, det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **The uniqueness witness.** The star-algebra hom `g ↦ diagonal (g ∘ d)` — evaluate a function
on the spectrum at each diagonal entry, then re-diagonalize. `cfcHom` uniqueness (below) forces the
continuous functional calculus to equal this, which is what makes `cfc_diagonal` degeneracy-proof:
this hom never mentions eigenvalue multiplicity. -/
noncomputable def diagEvalHom (d : n → ℝ) :
    C((spectrum ℝ (diagonal (fun j => (d j : ℂ)))), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun g := diagonal (fun i => ((g ⟨d i, diag_mem_spectrum d i⟩ : ℝ) : ℂ))
  map_one' := by ext j k; simp [diagonal_apply, Matrix.one_apply]
  map_mul' g h := by
    ext j k; simp only [diagonal_mul_diagonal, diagonal_apply, ContinuousMap.mul_apply]
    by_cases hjk : j = k <;> simp [hjk]
  map_zero' := by ext j k; simp [diagonal_apply]
  map_add' g h := by
    ext j k; simp only [diagonal_apply, ContinuousMap.add_apply]
    by_cases hjk : j = k <;> simp [hjk]
  commutes' r := by
    ext j k; simp only [Algebra.algebraMap_eq_smul_one, diagonal_apply]
    by_cases hjk : j = k <;> simp [hjk]
  map_star' g := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp [Complex.conj_ofReal]

theorem diagEvalHom_continuous (d : n → ℝ) : Continuous (diagEvalHom d) :=
  Continuous.matrix_diagonal (continuous_pi fun _ =>
    Complex.continuous_ofReal.comp (continuous_eval_const _))

/-- **`cfc f (diagonal d) = diagonal (f ∘ d)`** — unconditional. Proved by CFC uniqueness
(`cfcHom = diagEvalHom d`), so repeated eigenvalues never enter: the arbitrary intra-eigenspace
rotation of a degenerate diagonal is invisible to the hom. The continuity side condition is
discharged for free by finiteness of the spectrum. -/
theorem cfc_diagonal (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  have hsa : IsSelfAdjoint (diagonal (fun j => (d j : ℂ))) := by
    rw [isSelfAdjoint_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  have hkey : cfcHom hsa = diagEvalHom d :=
    cfcHom_eq_of_continuous_of_map_id hsa (diagEvalHom d) (diagEvalHom_continuous d)
      (by show diagonal _ = _; ext j k; simp [diagEvalHom])
  rw [cfc_apply f _ hsa (continuousOn_of_finite_spectrum f _), hkey]
  show diagonal _ = _
  ext j k; by_cases hjk : j = k <;> simp [hjk]

/-- **The continuous functional calculus reads off any unitary diagonalization.** If
`A = U · diagonal d · U*` with `U` unitary and `d` real, then `cfc f A = U · diagonal (f∘d) · U*`.

`cfc_diagonal` is `U = 1`, and `matLog_kronecker` is `U = U_A ⊗ₖ U_B` on the explicit joint eigenbasis. The proof is
`cfc_conj_unitary` (`Covariance.lean`) followed by `cfc_diagonal`. -/
theorem cfc_of_conj_diagonal (u : unitary (Matrix n n ℂ)) (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f ((u : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * (star u : Matrix n n ℂ))
      = (u : Matrix n n ℂ) * diagonal (fun i => (f (d i) : ℂ)) * (star u : Matrix n n ℂ) := by
  have hd : IsSelfAdjoint (diagonal (fun i => (d i : ℂ))) := by
    rw [isSelfAdjoint_iff, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [cfc_conj_unitary u f _ hd (continuousOn_of_finite_spectrum f _), cfc_diagonal]

end SpectralArithmetic.FiniteDim
