import SpectralArithmetic.FiniteDim.SpectralDiagonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The spectral decomposition of a Kronecker product, and `matLog` across `⊗ₖ`

If `A = U Dₐ U*` and `B = V D_b V*`, then `A ⊗ₖ B` is diagonalized by the explicit unitary `U ⊗ₖ V`, with
eigenvalues `aᵢ·bⱼ` (`isHermitian_kronecker_spectral`).

* `matLog_kronecker`: `matLog (A ⊗ₖ B) = matLog A ⊗ₖ 1 + 1 ⊗ₖ matLog B`. It is `cfc_of_conj_diagonal`
  (`SpectralDiagonal.lean`) at that unitary, plus `Real.log_mul`. Since the joint eigenbasis is written down, no
  simultaneous-diagonalization theorem is needed.
* `umegaki_kronecker`: Umegaki relative entropy is additive across `⊗ₖ`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-! ## §1 The joint eigenbasis as a bundled unitary -/

/-- The Kronecker product of two unitaries, bundled into `unitary`. This is the explicit joint
diagonalizer — the object whose existence the general commuting case has to *prove* and the
Kronecker case gets to *write down*. -/
noncomputable def kronUnitary (u : unitary (Matrix m m ℂ)) (v : unitary (Matrix n n ℂ)) :
    unitary (Matrix (m × n) (m × n) ℂ) :=
  ⟨(u : Matrix m m ℂ) ⊗ₖ (v : Matrix n n ℂ), Matrix.kronecker_mem_unitary u.2 v.2⟩

@[simp]
theorem kronUnitary_coe (u : unitary (Matrix m m ℂ)) (v : unitary (Matrix n n ℂ)) :
    (kronUnitary u v : Matrix (m × n) (m × n) ℂ)
      = (u : Matrix m m ℂ) ⊗ₖ (v : Matrix n n ℂ) := rfl

/-- `star` distributes over `⊗ₖ`. (`conjTranspose_kronecker` in `star` clothing — the form the
`unitary`-bundled statements below actually need.) -/
@[simp]
theorem star_kronecker (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    star (X ⊗ₖ Y) = star X ⊗ₖ star Y := by
  simp [star_eq_conjTranspose, conjTranspose_kronecker]

@[simp]
theorem star_kronUnitary_coe (u : unitary (Matrix m m ℂ)) (v : unitary (Matrix n n ℂ)) :
    (star (kronUnitary u v) : Matrix (m × n) (m × n) ℂ)
      = (star u : Matrix m m ℂ) ⊗ₖ (star v : Matrix n n ℂ) := by
  simp [kronUnitary]

/-- `A ⊗ₖ B` is Hermitian when both factors are. -/
theorem isHermitian_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, hA.eq, hB.eq]

/-! ## §2 A Kronecker product of spectral decompositions is a spectral decomposition -/

/-- **The Kronecker spectral theorem.** `(U Dₐ U*) ⊗ₖ (V D_b V*) = (U⊗ₖV) (Dₐ⊗ₖD_b) (U⊗ₖV)*`, with
`Dₐ⊗ₖD_b` diagonal carrying the *products* `aᵢ·bⱼ`.

Both `matLog_kronecker` and the additivity of the relative entropy
(`S(ρ₁⊗ρ₂‖σ₁⊗σ₂) = S₁ + S₂`) follow from it. It is stated for arbitrary
Hermitian `A, B`. -/
theorem isHermitian_kronecker_spectral {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ⊗ₖ B
      = (kronUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary : Matrix (m × n) (m × n) ℂ)
        * diagonal (fun ij : m × n =>
            ((hA.eigenvalues ij.1 * hB.eigenvalues ij.2 : ℝ) : ℂ))
        * (star (kronUnitary hA.eigenvectorUnitary hB.eigenvectorUnitary) :
            Matrix (m × n) (m × n) ℂ) := by
  simp only [kronUnitary_coe, star_kronUnitary_coe, star_kronecker]
  conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
  congr 1
  funext ij
  simp [Function.comp_def, Complex.ofReal_mul]

/-! ## §3 `matLog` across the Kronecker product -/

/-- `matLog` read off the eigenbasis: `matLog A = U · diagonal (log ∘ eigenvalues) · U*`.
`PosDef` is what makes the `log` meaningful (positive eigenvalues). -/
theorem matLog_eq_conj_diagonal {A : Matrix m m ℂ} (hA : A.PosDef) :
    matLog A
      = (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
        * diagonal (fun i => (Real.log (hA.isHermitian.eigenvalues i) : ℂ))
        * (star hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) := by
  have hspec : A
      = (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
        * diagonal (fun i => ((hA.isHermitian.eigenvalues i : ℝ) : ℂ))
        * (star hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def, mul_assoc]
  show cfc Real.log A = _
  conv_lhs => rw [hspec]
  exact cfc_of_conj_diagonal _ Real.log _

/-- **`matLog` is additive across `⊗ₖ`**, in the two-sided-embedding form:
`matLog (A ⊗ₖ B) = matLog A ⊗ₖ 1 + 1 ⊗ₖ matLog B`.

Put `A ⊗ₖ B` in its explicit joint eigenbasis (§2), let `cfc_of_conj_diagonal` read the calculus off
that basis, split the scalar with `Real.log_mul` (both eigenvalue families are
positive), then push the unitary back through `⊗ₖ`. -/
theorem matLog_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    matLog (A ⊗ₖ B)
      = matLog A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ matLog B := by
  classical
  set U := (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) with hU
  set V := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hV
  set a := hA.isHermitian.eigenvalues with ha
  set b := hB.isHermitian.eigenvalues with hb
  -- Step 1: the joint eigenbasis, then the calculus reads off it.
  have hspec := isHermitian_kronecker_spectral hA.isHermitian hB.isHermitian
  show cfc Real.log (A ⊗ₖ B) = _
  conv_lhs => rw [hspec]
  rw [cfc_of_conj_diagonal (kronUnitary hA.isHermitian.eigenvectorUnitary
      hB.isHermitian.eigenvectorUnitary) Real.log (fun ij : m × n => a ij.1 * b ij.2)]
  simp only [kronUnitary_coe, star_kronecker]
  -- Step 2: scalar split `log (aᵢ bⱼ) = log aᵢ + log bⱼ`, licensed by positivity.
  have hsplit : (fun ij : m × n => ((Real.log (a ij.1 * b ij.2) : ℝ) : ℂ))
      = fun ij : m × n => ((Real.log (a ij.1) : ℝ) : ℂ) + ((Real.log (b ij.2) : ℝ) : ℂ) := by
    funext ij
    rw [Real.log_mul (ne_of_gt (hA.eigenvalues_pos ij.1)) (ne_of_gt (hB.eigenvalues_pos ij.2))]
    push_cast
    ring
  rw [hsplit]
  -- Step 3: split the diagonal into the two embeddings.
  have hdiag : diagonal (fun ij : m × n =>
        ((Real.log (a ij.1) : ℝ) : ℂ) + ((Real.log (b ij.2) : ℝ) : ℂ))
      = diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) ⊗ₖ (1 : Matrix n n ℂ)
        + (1 : Matrix m m ℂ) ⊗ₖ diagonal (fun j => ((Real.log (b j) : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_one, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal, ← diagonal_add]
    simp
  rw [hdiag, mul_add, add_mul]
  -- Step 4: push the unitary through `⊗ₖ` on each summand.
  congr 1
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    congr 1
    · exact (matLog_eq_conj_diagonal hA).symm
    · rw [Matrix.mul_one]
      exact Unitary.mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.2
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    congr 1
    · rw [Matrix.mul_one]
      exact Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.2
    · exact (matLog_eq_conj_diagonal hB).symm

/-! ## §4 Umegaki additivity across `⊗ₖ`

`S(ρ₁⊗ρ₂ ‖ σ₁⊗σ₂) = S(ρ₁‖σ₁) + S(ρ₂‖σ₂)` for states. -/

/-- `⊗ₖ` distributes over subtraction on the left. -/
theorem sub_kronecker (A B : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j; simp [sub_mul]

/-- `⊗ₖ` distributes over subtraction on the right. -/
theorem kronecker_sub (A : Matrix m m ℂ) (B C : Matrix n n ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j; simp [mul_sub]

/-- **Umegaki relative entropy is additive across `⊗ₖ`.**
`S(ρ₁⊗ρ₂ ‖ σ₁⊗σ₂) = S(ρ₁‖σ₁) + S(ρ₂‖σ₂)`.

Only the `ρ`'s need unit trace: the `σ`'s enter solely through `matLog σ`, never through a trace.
The proof uses `matLog_kronecker` on both arguments, regroups the four
`⊗ₖ` terms, distributes `ρ₁ ⊗ₖ ρ₂` through, and then `trace_kronecker` turns each summand into a
product of traces, where the unit-trace hypotheses remove the other factor. -/
theorem umegaki_kronecker {ρ₁ σ₁ : Matrix m m ℂ} {ρ₂ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosDef) (hσ₁ : σ₁.PosDef) (hρ₂ : ρ₂.PosDef) (hσ₂ : σ₂.PosDef)
    (hρ₁tr : ρ₁.trace = 1) (hρ₂tr : ρ₂.trace = 1) :
    umegaki (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) = umegaki ρ₁ σ₁ + umegaki ρ₂ σ₂ := by
  unfold umegaki
  rw [matLog_kronecker hρ₁ hρ₂, matLog_kronecker hσ₁ hσ₂]
  have key : (ρ₁ ⊗ₖ ρ₂)
        * ((matLog ρ₁ ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ matLog ρ₂)
           - (matLog σ₁ ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ matLog σ₂))
      = (ρ₁ * (matLog ρ₁ - matLog σ₁)) ⊗ₖ ρ₂
        + ρ₁ ⊗ₖ (ρ₂ * (matLog ρ₂ - matLog σ₂)) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_sub,
      sub_kronecker, kronecker_sub]
    abel
  rw [key, Matrix.trace_add, trace_kronecker, trace_kronecker, hρ₁tr, hρ₂tr,
    mul_one, one_mul, Complex.add_re]

end SpectralArithmetic.FiniteDim
