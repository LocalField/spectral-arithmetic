import SpectralArithmetic.Dynamical
import Mathlib.NumberTheory.Real.GoldenRatio

/-! # A symplectic matrix with a Salem characteristic polynomial and a Pisot dilatation

`IsSalemMonodromy M` (`Dynamical.lean`) says that `M` is a symplectic integer matrix whose *characteristic*
polynomial satisfies `IsSalemPoly`. This file shows that the dilatation of such an `M` need not be a Salem
number, and that reciprocity of the characteristic polynomial does not exclude a Pisot dilatation. There are
two explicit witnesses:

* `pisotMatrix2 ∈ Sp(2, ℤ)` with `charpoly = X² − 3X + 1`. The polynomial is reciprocal by
  `symplectic_charpoly_reverse` (`pisotQuad_reverse_eq`), and its dominant root `λ = φ² = (3+√5)/2` is Pisot.
  It fails `IsSalemPoly` only because that definition asks for a root with `‖z‖ = 1`.
* `pisotMatrix ∈ Sp(4, ℤ)` with `charpoly = (X²−3X+1)(X−1)²`. It satisfies `IsSalemMonodromy`, with the
  condition on the circle included, and its dilatation is the same Pisot `λ` (`not_isSalem_pisotLam`).

**Why.** `IsSalemPoly` asks for a root on the unit circle *somewhere in the polynomial*, and
`IsSalemMonodromy` applies it to `charpoly`, which need not be `minpoly`. Here the root on the circle comes from
the factor `(X−1)²`, on which the matrix acts as the identity, and says nothing about the conjugates of `λ`.

`IsSalem` is not affected, since it is stated with `minpoly`. To make `IsSalemMonodromy` imply that the
dilatation is Salem one could ask for `Irreducible M.charpoly`, or for a conjugate of `λ` on the circle.
-/

open Polynomial Matrix

namespace SalemPisotGap

/-! ## 1. The number `λ = φ² = (3+√5)/2` and its conjugate

Taking `λ` as `φ + 1` rather than `(3+√5)/2` lets Mathlib's `GoldenRatio` file carry all the
arithmetic: `Real.goldenRatio_add_goldenConj`, `Real.goldenRatio_mul_goldenConj`, `one_lt_gold`. -/

/-- The dilatation `λ = φ² = φ + 1 = (3+√5)/2 ≈ 2.618`. -/
noncomputable def pisotLam : ℝ := Real.goldenRatio + 1

/-- Its Galois conjugate `ψ² = ψ + 1 = (3−√5)/2 ≈ 0.382`, strictly inside the unit disk — which is
precisely what makes `pisotLam` **Pisot**. -/
noncomputable def pisotConj : ℝ := Real.goldenConj + 1

theorem pisotLam_eq_gold_sq : pisotLam = Real.goldenRatio ^ 2 := by
  rw [pisotLam, Real.goldenRatio_sq]

theorem one_lt_pisotLam : 1 < pisotLam := by
  have := Real.goldenRatio_pos
  rw [pisotLam]; linarith

theorem pisotLam_pos : 0 < pisotLam := lt_trans one_pos one_lt_pisotLam

/-- `0 < ψ + 1` — from `-1 < ψ`. -/
theorem pisotConj_pos : 0 < pisotConj := by
  have := Real.neg_one_lt_goldenConj
  rw [pisotConj]; linarith

/-- `ψ + 1 < 1` — from `ψ < 0`. This is the Pisot condition: the only conjugate is *inside* the
open unit disk, so there is no root on the circle. -/
theorem pisotConj_lt_one : pisotConj < 1 := by
  have := Real.goldenConj_neg
  rw [pisotConj]; linarith

theorem pisotConj_ne_one : pisotConj ≠ 1 := ne_of_lt pisotConj_lt_one

theorem pisotLam_ne_one : pisotLam ≠ 1 := ne_of_gt one_lt_pisotLam

/-- `λ + λ' = 3`. -/
theorem pisotLam_add_conj : pisotLam + pisotConj = 3 := by
  have := Real.goldenRatio_add_goldenConj
  rw [pisotLam, pisotConj]; linarith

/-- `λ · λ' = 1` — the two roots are inverse to each other, which is the reciprocity of `X²−3X+1`
showing up at the level of numbers. -/
theorem pisotLam_mul_conj : pisotLam * pisotConj = 1 := by
  have h := Real.goldenRatio_mul_goldenConj
  have hs := Real.goldenRatio_add_goldenConj
  rw [pisotLam, pisotConj]; nlinarith [h, hs]

/-! ## 2. The minimal polynomial `X² − 3X + 1`, and why `λ` is not Salem -/

/-- `X² − 3X + 1` — the minimal polynomial of `λ`. Monic, reciprocal, and with **no root on the
unit circle**: its two roots are `λ ≈ 2.618` and `λ' ≈ 0.382`. -/
noncomputable def pisotQuad : ℤ[X] := X ^ 2 - 3 * X + 1

theorem pisotQuad_monic : pisotQuad.Monic := by
  unfold pisotQuad
  monicity!

/-- The complex factorisation `X² − 3X + 1 = (X − λ)(X − λ')`. -/
theorem pisotQuad_map_eq :
    pisotQuad.map (Int.castRingHom ℂ)
      = (X - C (pisotLam : ℂ)) * (X - C (pisotConj : ℂ)) := by
  have hsum : (pisotLam : ℂ) + (pisotConj : ℂ) = 3 := by
    rw [← Complex.ofReal_add, pisotLam_add_conj]; norm_num
  have hprod : (pisotLam : ℂ) * (pisotConj : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, pisotLam_mul_conj]; norm_num
  have hexp : (X - C (pisotLam : ℂ)) * (X - C (pisotConj : ℂ))
      = X ^ 2 - C ((pisotLam : ℂ) + (pisotConj : ℂ)) * X
        + C ((pisotLam : ℂ) * (pisotConj : ℂ)) := by
    rw [map_add, map_mul]; ring
  rw [hexp, hsum, hprod, pisotQuad]
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, map_ofNat]

theorem pisotQuad_map_ne_zero : pisotQuad.map (Int.castRingHom ℂ) ≠ 0 := by
  rw [pisotQuad_map_eq]
  exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

/-- The root multiset of `X² − 3X + 1` over `ℂ` is exactly `{λ, λ'}`. -/
theorem pisotQuad_roots :
    (pisotQuad.map (Int.castRingHom ℂ)).roots = {(pisotLam : ℂ), (pisotConj : ℂ)} := by
  rw [pisotQuad_map_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

/-- **No root of `X² − 3X + 1` lies on the unit circle.** `‖λ‖ = λ > 1` and `‖λ'‖ = λ' < 1`. This
is the whole content of "`λ` is Pisot, not Salem". -/
theorem pisotQuad_no_circle_root :
    ∀ z ∈ (pisotQuad.map (Int.castRingHom ℂ)).roots, ‖z‖ ≠ 1 := by
  intro z hz
  rw [pisotQuad_roots] at hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pisotLam_pos]
    exact pisotLam_ne_one
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pisotConj_pos]
    exact pisotConj_ne_one

/-- `λ` is an algebraic integer, witnessed by `X² − 3X + 1`. -/
theorem pisotLam_aeval : aeval pisotLam pisotQuad = 0 := by
  have hsum := pisotLam_add_conj
  have hprod := pisotLam_mul_conj
  have hz : pisotLam ^ 2 - 3 * pisotLam + 1 = 0 := by nlinarith [hsum, hprod]
  rw [pisotQuad]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
  exact hz

theorem pisotLam_isIntegral : IsIntegral ℤ pisotLam :=
  ⟨pisotQuad, pisotQuad_monic, pisotLam_aeval⟩

/-- **`λ` is not a Salem number.** `minpoly ℤ λ` divides `X² − 3X + 1`, so its complex roots are a
sub-multiset of `{λ, λ'}` — and neither has modulus `1`. Hence `IsSalemPoly (minpoly ℤ λ)` fails at
its circle clause, and `IsSalem λ` fails with it.

Note this needs no identification of `minpoly` and no irreducibility argument: divisibility plus
`roots.le_of_dvd` is enough, because the obstruction is inherited by every divisor. -/
theorem not_isSalem_pisotLam : ¬ IsSalem pisotLam := by
  rintro ⟨-, -, hsalem⟩
  obtain ⟨-, -, lam, -, -, -, z, hzmem, hznorm⟩ := hsalem
  have hdvd : minpoly ℤ pisotLam ∣ pisotQuad :=
    minpoly.isIntegrallyClosed_dvd pisotLam_isIntegral pisotLam_aeval
  have hdvdC : (minpoly ℤ pisotLam).map (Int.castRingHom ℂ)
      ∣ pisotQuad.map (Int.castRingHom ℂ) := Polynomial.map_dvd _ hdvd
  have hle := Polynomial.roots.le_of_dvd pisotQuad_map_ne_zero hdvdC
  exact pisotQuad_no_circle_root z (Multiset.mem_of_le hle hzmem) hznorm

/-! ## 3. The `g = 1` witness: reciprocity does not exclude Pisot

`pisotMatrix2` is the hyperbolic `!![2,1;1,1] ∈ SL(2,ℤ) = Sp(2,ℤ)`, written in Mathlib's `l ⊕ l`
indexing. Its characteristic polynomial is reciprocal by `symplectic_charpoly_reverse`, and its dominant root is
Pisot. -/

/-- `charpoly !![2,1;1,1] = X² − 3X + 1` — trace `3`, determinant `1`. -/
theorem charpoly_hyperbolic :
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).charpoly = pisotQuad := by
  rw [Matrix.charpoly, Matrix.det_fin_two, pisotQuad]
  simp
  ring

/-- `charpoly 1 = (X − 1)²` on `Fin 2`: the identity factor, which supplies the root on the circle in §4. -/
theorem charpoly_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly = (X - 1) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    one_ne_zero, Polynomial.C_1, Polynomial.C_0]
  ring

/-- The hyperbolic element of `Sp(2, ℤ)`, in `l ⊕ l` indexing. -/
noncomputable def pisotMatrix2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks !![2] !![1] !![1] !![1]

theorem pisotMatrix2_mem : pisotMatrix2 ∈ Matrix.symplecticGroup (Fin 1) ℤ := by
  rw [SymplecticGroup.mem_iff]
  decide

theorem pisotMatrix2_reindex :
    Matrix.reindex finSumFinEquiv finSumFinEquiv pisotMatrix2
      = (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

theorem pisotMatrix2_charpoly : pisotMatrix2.charpoly = pisotQuad := by
  rw [← Matrix.charpoly_reindex finSumFinEquiv pisotMatrix2, pisotMatrix2_reindex,
    charpoly_hyperbolic]

theorem pisotMatrix2_det : pisotMatrix2.det = 1 := by decide

/-- **A reciprocal characteristic polynomial with a Pisot root.** `X² − 3X + 1` is the characteristic polynomial
of an element of `Sp(2, ℤ)`, so `symplectic_charpoly_reverse` proves it reciprocal, and its
dominant root is Pisot (`not_isSalem_pisotLam`). -/
theorem pisotQuad_reverse_eq : pisotQuad.reverse = pisotQuad := by
  rw [← pisotMatrix2_charpoly]
  exact symplectic_charpoly_reverse pisotMatrix2_mem pisotMatrix2_det

/-! ## 4. The `g = 2` witness — `IsSalemMonodromy` holds, `IsSalem` fails

`pisotMatrix` is the image of `pisotMatrix2` under the standard `Sp(2,ℤ) × Sp(2,ℤ) ↪ Sp(4,ℤ)`,
with the identity in the second factor. In Mathlib's `l ⊕ l` indexing the two factors interleave,
so the blocks are diagonal rather than the matrix being block-diagonal; `swapEquiv` undoes the
interleaving for the charpoly computation. -/

/-- `pisotMatrix ∈ Sp(4, ℤ)`: `x₁ ↦ 2x₁ + y₁`, `y₁ ↦ x₁ + y₁`, and `x₂, y₂` fixed. -/
noncomputable def pisotMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks !![2, 0; 0, 1] !![1, 0; 0, 0] !![1, 0; 0, 0] !![1, 0; 0, 1]

theorem pisotMatrix_mem : pisotMatrix ∈ Matrix.symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff]
  decide

/-- The de-interleaving permutation `(x₁, x₂, y₁, y₂) ↦ (x₁, y₁, x₂, y₂)`. -/
def swapFn : (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) :=
  Sum.elim (fun i => ![Sum.inl 0, Sum.inr 0] i) (fun i => ![Sum.inl 1, Sum.inr 1] i)

theorem swapFn_involutive : Function.Involutive swapFn := by
  intro x
  rcases x with i | i <;> fin_cases i <;> rfl

/-- The de-interleaving as an `Equiv`, for `Matrix.charpoly_reindex`. -/
def swapEquiv : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 ⊕ Fin 2) := swapFn_involutive.toPerm

/-- After de-interleaving, `pisotMatrix` is block-diagonal: the hyperbolic `SL(2,ℤ)` factor and the
identity. -/
theorem pisotMatrix_reindex :
    Matrix.reindex swapEquiv swapEquiv pisotMatrix
      = Matrix.fromBlocks !![2, 1; 1, 1] 0 0 1 := by
  decide

/-- The witness polynomial `(X² − 3X + 1)(X − 1)² = X⁴ − 5X³ + 8X² − 5X + 1`. -/
noncomputable def witnessPoly : ℤ[X] := pisotQuad * (X - 1) ^ 2

/-- **`charpoly pisotMatrix = (X² − 3X + 1)(X − 1)²`.** -/
theorem pisotMatrix_charpoly : pisotMatrix.charpoly = witnessPoly := by
  rw [← Matrix.charpoly_reindex swapEquiv pisotMatrix, pisotMatrix_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, charpoly_hyperbolic, charpoly_one_fin_two, witnessPoly]

theorem pisotMatrix_det : pisotMatrix.det = 1 := by decide

theorem witnessPoly_monic : witnessPoly.Monic := by
  rw [witnessPoly]
  exact pisotQuad_monic.mul (by simpa using (monic_X_sub_C (1 : ℤ)).pow 2)

/-- Reciprocity, taken **from the symplectic shadow theorem itself** rather than computed. This is
the point of the whole file: the theorem the "Pisot→Salem" framing leans on fires here, on a
Pisot witness. -/
theorem witnessPoly_reverse : witnessPoly.reverse = witnessPoly := by
  rw [← pisotMatrix_charpoly]
  exact symplectic_charpoly_reverse pisotMatrix_mem pisotMatrix_det

theorem witnessPoly_map_ne_zero : witnessPoly.map (Int.castRingHom ℂ) ≠ 0 := by
  intro h
  exact witnessPoly_monic.ne_zero
    ((Polynomial.map_eq_zero_iff (f := Int.castRingHom ℂ) Int.cast_injective).mp h)

/-- The complex factorisation of the witness. -/
theorem witnessPoly_map_eq :
    witnessPoly.map (Int.castRingHom ℂ)
      = ((X - C (pisotLam : ℂ)) * (X - C (pisotConj : ℂ))) * (X - C (1 : ℂ)) ^ 2 := by
  rw [witnessPoly, Polynomial.map_mul, pisotQuad_map_eq, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_one]

/-- The root multiset of the witness: `{λ, λ'}` from the hyperbolic block, `{1, 1}` from the
identity block. -/
theorem witnessPoly_roots :
    (witnessPoly.map (Int.castRingHom ℂ)).roots
      = {(pisotLam : ℂ), (pisotConj : ℂ)} + 2 • ({1} : Multiset ℂ) := by
  have hne1 : ((X - C (pisotLam : ℂ)) * (X - C (pisotConj : ℂ))) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hne2 : ((X - C (1 : ℂ)) ^ 2) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [witnessPoly_map_eq, roots_mul (mul_ne_zero hne1 hne2), roots_pow, roots_X_sub_C]
  congr 1
  rw [roots_mul hne1, roots_X_sub_C, roots_X_sub_C]
  rfl

theorem witnessPoly_aeval_pisotLam : aeval (pisotLam : ℂ) witnessPoly = 0 := by
  have hmem : (pisotLam : ℂ) ∈ (witnessPoly.map (Int.castRingHom ℂ)).roots := by
    rw [witnessPoly_roots]
    exact Multiset.mem_add.mpr (Or.inl (by simp))
  have hroot : (witnessPoly.map (Int.castRingHom ℂ)).IsRoot (pisotLam : ℂ) :=
    (Polynomial.mem_roots witnessPoly_map_ne_zero).mp hmem
  have heval : Polynomial.eval₂ (Int.castRingHom ℂ) (pisotLam : ℂ) witnessPoly = 0 := by
    rw [Polynomial.eval₂_eq_eval_map]; exact hroot
  rw [Polynomial.aeval_def, algebraMap_int_eq]
  exact heval

/-- The dichotomy clause, at `λ` explicitly: `λ'` and `1` are in the closed disk, and `λ` is `λ`. -/
theorem witnessPoly_dichotomy :
    ∀ z ∈ (witnessPoly.map (Int.castRingHom ℂ)).roots,
      ‖z‖ ≤ 1 ∨ z = (pisotLam : ℂ) := by
  intro z hz
  rw [witnessPoly_roots] at hz
  rcases Multiset.mem_add.mp hz with h | h
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inr rfl
    · left
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pisotConj_pos]
      exact le_of_lt pisotConj_lt_one
  · rw [Multiset.mem_nsmul, Multiset.mem_singleton] at h
    obtain ⟨-, rfl⟩ := h
    left
    simp

/-- The circle root, donated by `(X − 1)²`. -/
theorem witnessPoly_circle_root :
    ∃ z ∈ (witnessPoly.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := by
  refine ⟨1, ?_, by simp⟩
  rw [witnessPoly_roots]
  exact Multiset.mem_add.mpr
    (Or.inr (Multiset.mem_nsmul.mpr ⟨by norm_num, Multiset.mem_singleton.mpr rfl⟩))

/-- **`IsSalemPoly (charpoly pisotMatrix)`** — every clause, including the circle root. -/
theorem witnessPoly_isSalemPoly : IsSalemPoly witnessPoly :=
  ⟨witnessPoly_monic, witnessPoly_reverse, pisotLam, one_lt_pisotLam,
    witnessPoly_aeval_pisotLam, witnessPoly_dichotomy, witnessPoly_circle_root⟩

/-- **`IsSalemMonodromy pisotMatrix`.** -/
theorem pisotMatrix_isSalemMonodromy : IsSalemMonodromy pisotMatrix := by
  refine ⟨pisotMatrix_mem, ?_⟩
  rw [pisotMatrix_charpoly]
  exact witnessPoly_isSalemPoly

/-! ## 5. The gap -/

/-- There is a symplectic integer matrix satisfying `IsSalemMonodromy`
whose dilatation, the unique root of its characteristic polynomial outside the closed unit disk,
is **not a Salem number**. A reciprocal `charpoly` with a root on the circle is weaker than Salem-ness of the
spectral radius. -/
theorem isSalemMonodromy_not_isSalem_dilatation :
    ∃ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (lam : ℝ),
      IsSalemMonodromy M ∧
      1 < lam ∧
      aeval (lam : ℂ) M.charpoly = 0 ∧
      (∀ z ∈ (M.charpoly.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 ∨ z = (lam : ℂ)) ∧
      ¬ IsSalem lam := by
  refine ⟨pisotMatrix, pisotLam, pisotMatrix_isSalemMonodromy, one_lt_pisotLam, ?_, ?_,
    not_isSalem_pisotLam⟩
  · rw [pisotMatrix_charpoly]; exact witnessPoly_aeval_pisotLam
  · rw [pisotMatrix_charpoly]; exact witnessPoly_dichotomy

end SalemPisotGap
