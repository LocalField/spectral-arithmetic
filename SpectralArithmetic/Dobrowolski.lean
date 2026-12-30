import SpectralArithmetic.BandEdge
import SpectralArithmetic.Irreducibility
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Algebra.Polynomial.Expand

/-! # Dobrowolski's resultant constraint, in matrix form

**What this file proves.** For an integer `d×d` matrix `M` and a prime `p`, the
**Dobrowolski integer** `Δ_p(M) := det (χ_{M^p}(M))` satisfies

* `pow_card_dvd_det_aeval_charpoly_pow`: `p^d ∣ Δ_p(M)`, and
* `dobrowolski_bound`: if `χ_M` and `χ_{M^p}` are coprime over `ℚ`, then `p^d ≤ |Δ_p(M)|`.

Over `ℂ`, `Δ_p(M) = ∏ᵢ χ_{M^p}(λᵢ) = ∏ᵢⱼ (λᵢ − λⱼ^p) = ±Res(χ_M, χ_{M^p})`. That is Dobrowolski's
`Res(P, P_p)`, with `P_p = ∏ (x − αⱼ^p)`. The file states everything for `Δ_p` directly and does not use
the identity with the resultant.

**The proof is three lines of algebra:**
* Frobenius congruence: `χ_{M^p} ≡ χ_M (mod p)`, from `ZMod.charpoly_pow_card`.
* Cayley–Hamilton: `χ_M(M) = 0`.
* So `χ_{M^p}(M) = p·N` for an integer matrix `N`, and `Δ_p(M) = p^d · det N`.

Dobrowolski's argument works with the roots `αᵢ` in the ring of integers. In matrix form that is unnecessary.

**What it says about roots.** For the normalised root distribution `μ` of
`χ_M`, `log|Δ_p| = d² ∫∫ log|x^p − y| dμ dμ`. So `dobrowolski_bound` is the integer side of the bilinear
constraint `∫∫ log|x^p − y| dμ dμ ≥ (log p)/d`, the order-`1/d` information that linear (Smyth-type)
relaxations cannot see. It holds for every integer matrix in `BandEdge.lean`.

**Witness: the bound is attained.** `lehmerMatrix_dobrowolski_tight`: `|Δ₂(lehmerMatrix)| = 2¹⁰` exactly.
* So Lehmer's polynomial meets Dobrowolski's bound with **equality** at `p = 2`.
* Computed with sympy, not proved here: `Δ₃ = 3¹⁰` exactly, and `Δ₅ = 9 · 5¹⁰`.
* The p = 2 proof never expands a `10×10` determinant:
  * `expand_two_charpoly_sq` gives `χ_{M²}` from `χ_M(X)·χ_M(−X)`;
  * `χ_{M²}(M) = 2·N′` by `decide`;
  * `N′` has an explicit integer inverse, so `|det N′| = 1`.

**A gap in each degree.**
* `exists_mahlerMeasure_gap`: for each `d`, a gap `c_d > 1` below which no integer polynomial of degree `≤ d` has
  Mahler measure. It comes from Mathlib's `finite_mahlerMeasure_le`, stated on `ℤ[X]`, so no Weil height is used.
* `mahlerMeasure_lehmerPoly` / `lehmerMatrix_mahlerMeasure`: `M(χ_lehmerMatrix) = λ` exactly (simple Salem root,
  via separability), and `c₁₀ ≤ λ`.
* Nothing here is uniform in `d`. That is `LehmerReciprocal` (`BandEdge.lean`).

**Not claimed.** This does not bound `M(χ_M)` from below. Dobrowolski's theorem also needs an analytic step,
an upper bound for `|Res(P, P_p)|` in terms of `M(P)`, and a choice of `p ~ log d`. Neither is here. The file
supplies the arithmetic input only.
-/

open Polynomial Matrix

section Dobrowolski

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- **Frobenius congruence for integer matrices:** `χ_{M^p} ≡ χ_M (mod p)`. -/
theorem charpoly_pow_map_zmod (M : Matrix n n ℤ) (p : ℕ) [Fact p.Prime] :
    (M ^ p).charpoly.map (Int.castRingHom (ZMod p))
      = M.charpoly.map (Int.castRingHom (ZMod p)) := by
  rw [← charpoly_map, ← charpoly_map, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
    ZMod.charpoly_pow_card]

/-- The congruence as a divisibility in `ℤ[X]`. -/
theorem C_dvd_charpoly_pow_sub (M : Matrix n n ℤ) (p : ℕ) [Fact p.Prime] :
    C (p : ℤ) ∣ (M ^ p).charpoly - M.charpoly := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun f => f.coeff i) (charpoly_pow_map_zmod M p)
  simp only [coeff_map, eq_intCast] at h
  rw [coeff_sub, Int.cast_sub, h, sub_self]

/-- `χ_{M^p}(M)` is `p` times an integer matrix (Cayley–Hamilton kills the `χ_M` part). -/
theorem aeval_charpoly_pow_eq_smul (M : Matrix n n ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ N : Matrix n n ℤ, aeval M (M ^ p).charpoly = (p : ℤ) • N := by
  obtain ⟨h, hh⟩ := C_dvd_charpoly_pow_sub M p
  refine ⟨aeval M h, ?_⟩
  have e : (M ^ p).charpoly = M.charpoly + C (p : ℤ) * h := by rw [← hh]; ring
  rw [e, map_add, aeval_self_charpoly, zero_add, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- **Dobrowolski's divisibility, matrix form:** `p^d ∣ det χ_{M^p}(M)`. -/
theorem pow_card_dvd_det_aeval_charpoly_pow (M : Matrix n n ℤ) (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ^ Fintype.card n ∣ (aeval M (M ^ p).charpoly).det := by
  obtain ⟨N, hN⟩ := aeval_charpoly_pow_eq_smul M p
  rw [hN, det_smul]
  exact dvd_mul_right _ _

/-- Evaluating an integer polynomial commutes with casting the matrix to `ℚ`. -/
theorem aeval_map_intCast (M : Matrix n n ℤ) (g : ℤ[X]) :
    aeval (M.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))
      = (aeval M g).map (Int.castRingHom ℚ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℤ ℚ).mapMatrix (m := n)) M g
  rw [AlgHom.mapMatrix_apply] at h
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact h

/-- Coprimality of `χ_M` and `g` over `ℚ` makes `g(M)` invertible, so `det g(M) ≠ 0`. -/
theorem det_aeval_ne_zero_of_isCoprime (M : Matrix n n ℤ) (g : ℤ[X])
    (hcop : IsCoprime (M.charpoly.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    (aeval M g).det ≠ 0 := by
  set Mq := M.map (Int.castRingHom ℚ)
  obtain ⟨a, b, hab⟩ := hcop
  have hχ : aeval Mq (M.charpoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [← charpoly_map]; exact aeval_self_charpoly Mq
  have h1 : aeval Mq b * aeval Mq (g.map (Int.castRingHom ℚ)) = 1 := by
    have := congrArg (aeval Mq) hab
    rwa [map_add, map_mul, map_mul, hχ, mul_zero, zero_add, map_one] at this
  intro h0
  have h2 := congrArg det h1
  rw [det_mul, det_one, aeval_map_intCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0,
    map_zero, mul_zero] at h2
  exact zero_ne_one h2

/-- **Dobrowolski's bound, matrix form.** If `χ_M` and `χ_{M^p}` are coprime over `ℚ` (no eigenvalue is
the `p`-th power of an eigenvalue), then `p^d ≤ |det χ_{M^p}(M)| = |Res(χ_M, χ_{M^p})|`. -/
theorem dobrowolski_bound (M : Matrix n n ℤ) (p : ℕ) [Fact p.Prime]
    (hcop : IsCoprime (M.charpoly.map (Int.castRingHom ℚ))
      ((M ^ p).charpoly.map (Int.castRingHom ℚ))) :
    (p : ℤ) ^ Fintype.card n ≤ |(aeval M (M ^ p).charpoly).det| := by
  have hne := det_aeval_ne_zero_of_isCoprime M _ hcop
  exact Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (pow_card_dvd_det_aeval_charpoly_pow M p))

/-- **`χ_{M²}` from `χ_M`:** `χ_{M²}(X²) = (−1)^d · χ_M(X) · χ_M(−X)`, from
`X² − M² = (X − M)(X + M)`. -/
theorem expand_two_charpoly_sq (M : Matrix n n ℤ) :
    expand ℤ 2 (M ^ 2).charpoly
      = (-1) ^ Fintype.card n * (M.charpoly * M.charpoly.comp (-X)) := by
  set A : Matrix n n ℤ[X] := M.map (C : ℤ →+* ℤ[X])
  set S : Matrix n n ℤ[X] := Matrix.scalar n (X : ℤ[X])
  have hS : ∀ B : Matrix n n ℤ[X], Commute S B := fun B => scalar_commute X (Commute.all X) B
  have hcm : ∀ N : Matrix n n ℤ, charmatrix N = S - N.map (C : ℤ →+* ℤ[X]) := by
    intro N; rfl
  -- expand the determinant entrywise
  have hexp : expand ℤ 2 (M ^ 2).charpoly = ((S - A) * (S + A)).det := by
    rw [Matrix.charpoly, AlgHom.map_det]
    congr 1
    have hsq : (S - A) * (S + A) = S * S - A * A := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, (hS A).eq]; abel
    rw [hsq]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [S, A, Matrix.mul_apply, Matrix.scalar_apply, sq]
    · simp [S, A, Matrix.mul_apply, Matrix.scalar_apply, hij, sq]
  -- det (S + A) in terms of χ_M(−X)
  have hneg : M.charpoly.comp (-X) = (-1) ^ Fintype.card n * (S + A).det := by
    have h := (compRingHom (-X : ℤ[X])).map_det (charmatrix M)
    rw [← Matrix.charpoly] at h
    simp only [coe_compRingHom] at h
    rw [h, ← det_neg]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S, A, Matrix.scalar_apply]; ring
    · simp [S, A, Matrix.scalar_apply, hij]
  have hu : ((-1 : ℤ[X]) ^ Fintype.card n) * (-1) ^ Fintype.card n = 1 := by
    rw [← mul_pow]; simp
  rw [hexp, det_mul, ← hcm, ← Matrix.charpoly, hneg]
  linear_combination (-(M.charpoly * (S + A).det)) * hu

end Dobrowolski

/-! ### Witness: Lehmer's polynomial attains the bound at `p = 2` -/

/-- `L₂ := χ_{M²}` for `M = lehmerMatrix`, i.e. `∏ (x − αᵢ²)` over the roots of Lehmer's polynomial. -/
noncomputable def lehmerPoly2 : ℤ[X] :=
  X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 - X + 1

theorem lehmerMatrix_sq_charpoly : (lehmerMatrix ^ 2).charpoly = lehmerPoly2 := by
  apply Polynomial.expand_injective (show 0 < 2 by norm_num)
  rw [expand_two_charpoly_sq, lehmerMatrix_charpoly, lehmerPoly, lehmerPoly2]
  simp only [Fintype.card_sum, Fintype.card_fin]
  simp [map_add, map_sub, expand_X, map_one]
  ring

/-- `χ_{M²}(M) / 2` for `M = lehmerMatrix`, computed with sympy and checked below by `decide`. -/
def lehmerDobN : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  fromBlocks
    !![-2, 3, -2, 1, -1; 3, -1, 2, -1, 1; -2, 2, 0, 1, -1; 1, -1, 1, 1, 1; -1, 1, -1, 1, 0]
    !![3, -2, 2, -1, 1; -2, 3, -1, 1, -1; 2, -1, 2, 0, 1; -1, 1, 0, 2, 0; 1, -1, 1, 0, 1]
    !![-3, 2, -2, 1, -1; 2, -3, 1, -1, 1; -2, 1, -2, 0, -1; 1, -1, 0, -2, 0; -1, 1, -1, 0, -1]
    !![3, -2, 1, -1, 1; -2, 2, -2, 0, -1; 1, -2, 1, -2, 0; -1, 0, -2, -1, -1; 1, -1, 0, -1, 1]

/-- The integer inverse of `lehmerDobN`. -/
def lehmerDobNInv : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  fromBlocks
    !![1, -1, -1, -1, -1; -1, -1, -3, -4, -1; -1, -3, -4, -7, -2; -1, -4, -7, -9, -4; -1, -1, -2, -4, 1]
    !![-1, 0, -1, -1, 0; 0, -2, -2, -3, -1; -1, -2, -4, -5, -2; -1, -3, -5, -8, -2; 0, -1, -2, -2, -2]
    !![1, 0, 1, 1, 0; 0, 2, 2, 3, 1; 1, 2, 4, 5, 2; 1, 3, 5, 8, 2; 0, 1, 2, 2, 2]
    !![0, 1, 0, 1, 0; 1, 1, 2, 2, 1; 0, 2, 3, 4, 1; 1, 2, 4, 6, 2; 0, 1, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem aeval_lehmerMatrix_lehmerPoly2 :
    aeval lehmerMatrix lehmerPoly2 = (2 : ℤ) • lehmerDobN := by
  simp only [lehmerPoly2, map_add, map_sub, map_pow, aeval_X, map_one]
  decide

theorem lehmerDobN_mul_inv : lehmerDobN * lehmerDobNInv = 1 := by decide

/-- **Lehmer's polynomial attains Dobrowolski's bound at `p = 2`:** `|Res(L, L₂)| = 2¹⁰`. -/
theorem lehmerMatrix_dobrowolski_tight :
    |(aeval lehmerMatrix (lehmerMatrix ^ 2).charpoly).det| = 2 ^ 10 := by
  have hu : lehmerDobN.det * lehmerDobNInv.det = 1 := by
    rw [← det_mul, lehmerDobN_mul_inv, det_one]
  rw [lehmerMatrix_sq_charpoly, aeval_lehmerMatrix_lehmerPoly2, det_smul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;>
    simp [h, Fintype.card_sum, Fintype.card_fin]

/-! ### The per-degree gap (Northcott), and Lehmer's polynomial attached to `mahlerMeasure`

Mathlib's Northcott theorem `Polynomial.finite_mahlerMeasure_le` is stated on `ℤ[X]`, so it composes with
`χ_M` directly; no Weil height is involved. It gives a gap for each degree: integer polynomials of degree
`≤ d` have Mahler measure `≤ 1` or `≥ c_d > 1`. This is the formal content of "each finite degree is a finite
check". It says **nothing uniform in `d`**, which is the whole of Lehmer's problem (`LehmerReciprocal`). -/

/-- **Per-degree gap.** For each `d` there is `c_d > 1` such that every integer polynomial of degree `≤ d`
with Mahler measure `> 1` has Mahler measure `≥ c_d`. -/
theorem exists_mahlerMeasure_gap (d : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ P : ℤ[X], P.natDegree ≤ d →
      1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
        c ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  classical
  set m : ℤ[X] → ℝ := fun P => (P.map (Int.castRingHom ℂ)).mahlerMeasure with hm
  have hS := Polynomial.finite_mahlerMeasure_le d (2 : NNReal)
  have hT : (m '' ({P : ℤ[X] | P.natDegree ≤ d ∧ (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)}
      ∩ {P | 1 < m P})).Finite := (hS.subset Set.inter_subset_left).image m
  set F : Finset ℝ := insert 2 hT.toFinset
  have hne : F.Nonempty := Finset.insert_nonempty _ _
  refine ⟨F.min' hne, ?_, ?_⟩
  · have hmem := F.min'_mem hne
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; norm_num
    · obtain ⟨P, ⟨-, hP⟩, hPm⟩ := (Set.Finite.mem_toFinset hT).mp h
      rw [← hPm]; exact hP
  · intro P hdeg hgt
    by_cases hle : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2
    · apply Finset.min'_le
      refine Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hT).mpr ⟨P, ⟨⟨hdeg, ?_⟩, hgt⟩, rfl⟩)
      exact_mod_cast hle
    · exact (Finset.min'_le F 2 (Finset.mem_insert_self _ _)).trans (le_of_lt (not_le.mp hle))

/-- Lehmer's polynomial is separable over `ℂ` (irreducible over `ℤ`, monic, characteristic zero). -/
theorem lehmerPoly_map_complex_separable : (lehmerPoly.map (Int.castRingHom ℂ)).Separable := by
  have hmon : lehmerPoly.Monic := lehmerPoly_isSalem.1
  have hQ : Irreducible (lehmerPoly.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp
      Irreducibility.lehmerPoly_irreducible
  have hsep := hQ.separable.map (f := Rat.castHom ℂ)
  rwa [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
    RingHom.ext_int _ _] at hsep

/-- **Attachment: `M(L) = λ`, Lehmer's number, as Mathlib's `mahlerMeasure`.** The Salem root `λ > 1` is
simple (separability) and every other root has norm `≤ 1` (`IsSalemPoly`), so `∏ max(1, |z|) = λ`. -/
theorem mahlerMeasure_lehmerPoly :
    ∃ lam : ℝ, 1 < lam ∧ aeval (lam : ℂ) lehmerPoly = 0 ∧
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure = lam := by
  classical
  obtain ⟨hmon, -, lam, hlam1, hroot, hdich, -⟩ := lehmerPoly_isSalem
  refine ⟨lam, hlam1, hroot, ?_⟩
  have hpne : lehmerPoly.map (Int.castRingHom ℂ) ≠ 0 := (hmon.map _).ne_zero
  have hmem : (lam : ℂ) ∈ (lehmerPoly.map (Int.castRingHom ℂ)).roots := by
    rw [Polynomial.mem_roots hpne, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def]; exact hroot
  have hcount : (lehmerPoly.map (Int.castRingHom ℂ)).roots.count (lam : ℂ) = 1 :=
    Multiset.count_eq_one_of_mem (Polynomial.nodup_roots lehmerPoly_map_complex_separable) hmem
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hmon.map _).leadingCoeff, norm_one, one_mul,
    Multiset.prod_map_eq_pow_single (lam : ℂ), hcount, pow_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith), max_eq_right hlam1.le]
  intro z hz hzr
  rcases hdich z hzr with h | h
  · exact max_eq_left h
  · exact absurd h hz

/-- `lehmerMatrix` attached: its charpoly has Mahler measure exactly Lehmer's number, and the degree-10
gap `c₁₀` of `exists_mahlerMeasure_gap` is at most that (Lehmer verified in degree 10 says `c₁₀ = λ`;
that verification is a finite search, not proved here). -/
theorem lehmerMatrix_mahlerMeasure :
    ∃ lam : ℝ, 1 < lam ∧ (lehmerMatrix.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = lam ∧
      ∀ c : ℝ, (∀ P : ℤ[X], P.natDegree ≤ 10 → 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure →
        c ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure) → c ≤ lam := by
  obtain ⟨lam, hlam1, -, hM⟩ := mahlerMeasure_lehmerPoly
  refine ⟨lam, hlam1, by rw [lehmerMatrix_charpoly, hM], fun c hc => ?_⟩
  have hdeg : lehmerPoly.natDegree ≤ 10 := by
    rw [← lehmerMatrix_charpoly, charpoly_natDegree_eq_dim]; simp
  have := hc lehmerPoly hdeg (by rw [hM]; exact hlam1)
  rwa [hM] at this
