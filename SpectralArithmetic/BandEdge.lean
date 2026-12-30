import SpectralArithmetic.Dynamical
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.MahlerMeasure

/-! # The band edge: integer symmetric matrices and Lehmer's number

**What this file proves.** Lehmer's polynomial `L` is realised by an
integer symmetric `5×5` matrix `B` through `L(z) = z⁵ χ_B(z + 1/z)`, and this file makes that
mechanism general. Every square integer `B` gives a `2g×2g` integer matrix `traceMatrix B`
(`= fromBlocks 0 (-1) 1 B`, the shape `lehmerMatrix` already had), and:

1. `traceMatrix_mem_iff` — `traceMatrix B ∈ Sp(g, ℤ) ↔ B` symmetric (an iff, not just ⇐).
2. `traceMatrix_add_inv` — `M + M⁻¹ = B ⊕ B`. So `B` is the self-adjoint "trace" of `M`.
3. `traceMatrix_charpoly` — `charpoly (traceMatrix B) = poly_of_trace (charpoly B) g`, for every
   `B`. The block reduction is the one `lehmerMatrix_charpoly` used, with `lehmerB` abstracted;
   the new content is `det_trace_reduction` (homogenised charpoly), proved by evaluation at the
   nonzero rationals.
4. `isSymm_charpoly_root_im_eq_zero` — symmetric ⇒ every complex root of `charpoly B` is real.
   This is the hypothesis `hall` of `is_salem_poly_of_trace_poly_roots`. It does not give `hloc` (every
   real root in `(−2,2)` or `= y₀`), which still needs a root count.
5. `mahlerMeasure_poly_of_trace_eq_one_iff` — for monic `q` of degree `g`,
   `M(poly_of_trace q g) = 1 ↔` every complex root of `q` is real and in `[−2, 2]`. No realness
   hypothesis on `q`: a root `w` off `[−2,2]` always yields a root of `p` off the circle. The
   boundary `|y| = 2` is `fiber_on_circle_closed` (`fiber_on_circle` in `Dynamical` is strict).
   Specialised to symmetric `B`: `isSymm_mahlerMeasure_traceMatrix_eq_one_iff` (Mahler measure 1
   ↔ spec `B ⊂ [−2, 2]`), with Kronecker (`isSymm_traceMatrix_root_pow_eq_one`) and the strict
   bound (`isSymm_one_lt_mahlerMeasure_traceMatrix`) on either side.

**Design rule.** Statements quantify over the Mahler measure of `charpoly`, never over
`IsSalemMonodromy` or a dilatation. The gap shown in `SalemPisotGap.lean` (cyclotomic factors
donating circle roots) is then harmless: cyclotomic factors contribute `1` to `M`.

**McKee–Smyth is stated, not proved** (`McKeeSmythLehmer`). Their proof is a classification of
cyclotomic matrices. `mcKeeSmythLehmer_sharp` shows that the stated bound is attained (by `lehmerB`), so
the constant cannot be raised. Source: McKee & Smyth, *Integer symmetric matrices of small spectral radius
and small Mahler measure*, IMRN 2012 (arXiv:0907.0371).

**E₁₀ (orthogonal realisation).** For any square `C`, the bipartite Coxeter element
`bipartiteCoxeter C` preserves `bipartiteGram C = [[2, −C], [−Cᵀ, 2]]`, satisfies
`W + W⁻¹ = (CCᵀ−2) ⊕ (CᵀC−2)`, and `charpoly W = poly_of_trace (charpoly (CCᵀ − 2)) g`. So the
orthogonal realisation reduces to the **same** band-edge determinant as the symplectic one, with
`B = CCᵀ − 2`. For `C = e10C` (the `T_{2,3,7}` graph, bipartitioned) this gives
`charpoly e10Coxeter = lehmerPoly`, with `e10Gram` even, symmetric, `det = −1`. The band-edge
matrix is `lehmerB` itself, relabelled, so `e10_bandEdge_charpoly` is a reindexing of
`lehmerB_charpoly` rather than a second cofactor expansion.

**How the pieces relate.**
- `lehmerB_eq_e10_bandEdge_submatrix`: `lehmerB` is E₁₀'s band-edge matrix `CCᵀ − 2` up to the relabelling
  `e10Sigma`. So the symplectic and the orthogonal realisation are built from one integer symmetric matrix.
- `traceMatrix lehmerB ∈ Sp(10, ℤ)` for the standard `J`, and `e10Coxeter ∈ O(e10Gram)`. `e10Coxeter` is
  also symplectic, for the intersection form `V − Vᵀ` of the Seifert form `V = bipartiteSeifert C`
  (`bipartiteCoxeter_skew`, for every `C`). `bipartiteSeifert_mul_bipartiteCoxeter` (`W = −V⁻¹Vᵀ`)
  identifies `−e10Coxeter` with the monodromy of the (−2,3,7) pretzel knot (Hironaka; Thurston's
  construction on E₁₀). The signature `(9,1)` of `e10Gram` is not proved here.
- `e10Gram55 = G·(S + 1)` is even, symmetric, of determinant `−1` and preserved by `e10Coxeter`, and
  `e10P55ᵀ · e10Gram55 · e10P55 = U^⊕5` with `det e10P55 = −1`. So `lehmerPoly` is the characteristic
  polynomial of an isometry of `U^⊕5 = II_{5,5}`, explicitly. The general mechanism is the `G·h(S)` lemma
  (`bipartiteGram_mul_aeval_isSymm`, `bipartiteCoxeter_isometry_aeval`).
- The hypothesis `IsSymm` in `McKeeSmythLehmer` is not vacuous. Without it every monic `q` is a
  characteristic polynomial (companion matrix), so the statement becomes Lehmer's problem for reciprocal
  polynomials, which is open. That statement is named `LehmerReciprocal`, and the symmetric case follows
  from it (`mcKeeSmythLehmer_of_lehmerReciprocal`). -/

open Polynomial Matrix

section BandEdge

variable {l : Type*} [DecidableEq l] [Fintype l]

/-- The symplectic trace realisation of a square integer matrix. -/
def traceMatrix (B : Matrix l l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ :=
  fromBlocks 0 (-1) 1 B

/-- `lehmerMatrix` is the trace realisation of `lehmerB`, definitionally. -/
theorem lehmerMatrix_eq_traceMatrix : lehmerMatrix = traceMatrix lehmerB := rfl

/-- **Step 1.** `M_B ∈ Sp(g, ℤ)` exactly when `B` is symmetric: `M J Mᵀ = [[0,−1],[1,B−Bᵀ]]`. -/
theorem traceMatrix_mem_iff (B : Matrix l l ℤ) :
    traceMatrix B ∈ symplecticGroup l ℤ ↔ B.IsSymm := by
  rw [SymplecticGroup.mem_iff, traceMatrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have hnn : -(-1 : Matrix l l ℤ) = 1 := neg_neg 1
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, zero_add, add_zero, neg_zero, transpose_zero, transpose_one,
    transpose_neg, fromBlocks_inj, hnn, true_and, ← sub_eq_add_neg, sub_eq_zero]
  simp only [zero_sub, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem traceMatrix_mul_inv (B : Matrix l l ℤ) : traceMatrix B * fromBlocks B 1 (-1) 0 = 1 := by
  have hnn : -(-1 : Matrix l l ℤ) = 1 := neg_neg 1
  rw [traceMatrix, fromBlocks_multiply, ← fromBlocks_one]
  simp [hnn]

theorem traceMatrix_inv (B : Matrix l l ℤ) : (traceMatrix B)⁻¹ = fromBlocks B 1 (-1) 0 :=
  Matrix.inv_eq_right_inv (traceMatrix_mul_inv B)

/-- **Step 2.** `M_B + M_B⁻¹ = B ⊕ B`: the band-edge operator is the trace of the monodromy. -/
theorem traceMatrix_add_inv (B : Matrix l l ℤ) :
    traceMatrix B + (traceMatrix B)⁻¹ = fromBlocks B 0 0 B := by
  rw [traceMatrix_inv, traceMatrix, fromBlocks_add]
  simp

/-- Block reduction of `charpoly (traceMatrix B)` to the `g×g` determinant
`det(1 + X(X − B)) = det((X²+1) − X B)`. Same proof as `lehmerMatrix_charpoly`, with `lehmerB`
abstracted: the `−1` block is a `ℤ[X]`-unit, so a `det = 1` lower-triangular left-multiply and
`det_fromBlocks_one₂₂` collapse the `2g×2g` determinant. No fraction field. -/
theorem traceMatrix_charpoly_eq_det (B : Matrix l l ℤ) :
    (traceMatrix B).charpoly
      = ((1 : Matrix l l ℤ[X]) + (X : ℤ[X]) • ((X : ℤ[X]) • 1 - B.map (C : ℤ →+* ℤ[X]))).det := by
  have hneg : -(((-1 : Matrix l l ℤ)).map ⇑(C : ℤ →+* ℤ[X])) = (1 : Matrix l l ℤ[X]) := by
    ext i j; simp [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
  have hchar : charmatrix (traceMatrix B)
      = fromBlocks ((X : ℤ[X]) • (1 : Matrix l l ℤ[X])) 1 (-1)
          ((X : ℤ[X]) • (1 : Matrix l l ℤ[X]) - B.map (C : ℤ →+* ℤ[X])) := by
    rw [charmatrix, RingHom.mapMatrix_apply, traceMatrix, fromBlocks_map,
        Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        ← fromBlocks_one (l := l) (m := l) (α := ℤ[X]), fromBlocks_smul,
        sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [Matrix.map_zero, Matrix.map_one, hneg, sub_eq_add_neg]
  set D : Matrix l l ℤ[X] := (X : ℤ[X]) • 1 - B.map (C : ℤ →+* ℤ[X]) with hD
  have hmul : (fromBlocks (1 : Matrix l l ℤ[X]) 0 (1 - D) 1) * charmatrix (traceMatrix B)
            = fromBlocks ((X : ℤ[X]) • 1) 1 ((1 - D) * ((X : ℤ[X]) • 1) - 1) 1 := by
    rw [hchar, fromBlocks_multiply]; simp [sub_eq_add_neg]
  have hLdet : (fromBlocks (1 : Matrix l l ℤ[X]) 0 (1 - D) 1).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have hcp : (traceMatrix B).charpoly
           = (fromBlocks ((X : ℤ[X]) • 1) 1 ((1 - D) * ((X : ℤ[X]) • 1) - 1) 1).det := by
    rw [Matrix.charpoly, ← hmul, det_mul, hLdet, one_mul]
  rw [hcp, det_fromBlocks_one₂₂]
  congr 1
  rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_sub]; abel

/-- The homogenised charpoly identity `det((X²+1) − X B) = poly_of_trace (charpoly B) g`.
Proved by evaluation: both sides are integer polynomials agreeing at every nonzero rational `x`,
where the left side is `x^g · det((x + 1/x) − B)` (`det_smul`) and the right side is
`eval_poly_of_trace`. -/
theorem det_trace_reduction (B : Matrix l l ℤ) :
    ((1 : Matrix l l ℤ[X]) + (X : ℤ[X]) • ((X : ℤ[X]) • 1 - B.map (C : ℤ →+* ℤ[X]))).det
      = poly_of_trace B.charpoly (Fintype.card l) := by
  have hev : ∀ (x : ℚ) (p : ℤ[X]), eval x (p.map (Int.castRingHom ℚ)) = aeval x p := by
    intro x p; rw [eval_map, aeval_def, algebraMap_int_eq]
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := ({0} : Set ℚ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
  intro x hx
  have hx0 : x ≠ 0 := hx
  simp only [Set.mem_setOf_eq, hev]
  rw [eval_poly_of_trace (charpoly_natDegree_eq_dim B).le x hx0, AlgHom.map_det]
  have hmat : (aeval x).mapMatrix
        ((1 : Matrix l l ℤ[X]) + (X : ℤ[X]) • ((X : ℤ[X]) • 1 - B.map (C : ℤ →+* ℤ[X])))
      = x • (Matrix.scalar l (x + x⁻¹) - B.map (Int.castRingHom ℚ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; field_simp; ring
    · simp [hij]
  rw [hmat, det_smul, ← eval_charpoly, charpoly_map, eval_map, aeval_def, algebraMap_int_eq]

/-- **Step 3.** `charpoly (traceMatrix B) = poly_of_trace (charpoly B) g`, for every square `B`. -/
theorem traceMatrix_charpoly (B : Matrix l l ℤ) :
    (traceMatrix B).charpoly = poly_of_trace B.charpoly (Fintype.card l) := by
  rw [traceMatrix_charpoly_eq_det, det_trace_reduction]

/-- `charpoly lehmerB = lehmerTrace`. (`lehmerMatrix_charpoly` does not use it: it goes straight to the
tridiagonal determinant.) -/
theorem lehmerB_charpoly : lehmerB.charpoly = lehmerTrace := by
  rw [Matrix.charpoly, lehmerTrace]
  have hc : charmatrix lehmerB
      = !![X + 1, -1, 0, 0, 0; -1, X, -1, 0, 0; 0, -1, X, -1, 0;
           0, 0, -1, X - 1, -1; 0, 0, 0, -1, X + 1] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lehmerB]
  rw [hc]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_of_le_castSucc,
        Fin.succAbove_of_castSucc_lt]
  ring

theorem lehmerB_isSymm : lehmerB.IsSymm := by
  unfold Matrix.IsSymm; decide

/-- **Step 4.** A symmetric integer matrix has only real characteristic roots (via
`IsHermitian.charpoly_eq` over `ℂ`). This is `hall` for the decision procedure. -/
theorem isSymm_charpoly_root_im_eq_zero {B : Matrix l l ℤ} (hB : B.IsSymm) {w : ℂ}
    (hw : aeval w B.charpoly = 0) : w.im = 0 := by
  have hH : (B.map (Int.castRingHom ℂ)).IsHermitian := by
    ext i j; simp [conjTranspose_apply, hB.apply]
  rw [aeval_def, algebraMap_int_eq, ← eval_map, ← charpoly_map, hH.charpoly_eq, eval_prod,
    Finset.prod_eq_zero_iff] at hw
  obtain ⟨i, -, hi⟩ := hw
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi]; simp

/-- **Closed fiber.** `|y| ≤ 2` ⇒ every root of `z² − y z + 1` is on the unit circle. Extends
`fiber_on_circle` to the boundary `y = ±2`, where the fiber is the double root `z = ±1`. -/
theorem fiber_on_circle_closed {y : ℝ} (hy : |y| ≤ 2) {z : ℂ}
    (hz : z ^ 2 - (y : ℂ) * z + 1 = 0) : ‖z‖ = 1 := by
  have hre : z.re ^ 2 - z.im ^ 2 - y * z.re + 1 = 0 := by
    have h := congrArg Complex.re hz
    simpa [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im] using h
  have him : (2 * z.re - y) * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h
    linear_combination h
  rw [abs_le] at hy
  have hnsq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.mp him with h | h
    · have ha : z.re = y / 2 := by linarith
      nlinarith [ha]
    · rw [h] at hre ⊢
      have hy2 : y ^ 2 ≤ 4 := by nlinarith
      have hsq : (z.re - y / 2) ^ 2 = y ^ 2 / 4 - 1 := by linear_combination hre
      have hzero : (z.re - y / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have ha : z.re = y / 2 := by nlinarith [pow_eq_zero_iff (n := 2) (a := z.re - y / 2)]
      have hy4 : y ^ 2 = 4 := by nlinarith
      rw [ha]; nlinarith
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hnsq
  have hnn := norm_nonneg z
  nlinarith [h2, hnn]

/-- **Step 5.** `M(poly_of_trace q g) = 1` iff every complex root of `q` is real and in `[−2, 2]`.
(⇒) a trace root `w` lifts to a fiber `{z, 1/z}` of roots of `p`; Mahler `= 1` bounds both by `1`,
so `|z| = 1` and `w = z + z̄ = 2 Re z`. (⇐) each root `z` of `p` has trace `z + 1/z` in `[−2, 2]`,
so `fiber_on_circle_closed` puts it on the circle and `M = ∏ max(1, |z|) = 1`. -/
theorem mahlerMeasure_poly_of_trace_eq_one_iff {q : ℤ[X]} {g : ℕ} (hq : q.natDegree ≤ g)
    (hlead : q.coeff g = 1) :
    ((poly_of_trace q g).map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∀ w : ℂ, aeval w q = 0 → w.im = 0 ∧ |w.re| ≤ 2 := by
  set p := poly_of_trace q g with hp
  have hmon : p.Monic := poly_of_trace_monic hlead
  have hp0 : aeval (0 : ℂ) p = 1 := by rw [hp, eval_zero_poly_of_trace, hlead, map_one]
  have hpne : p.map (Int.castRingHom ℂ) ≠ 0 := (hmon.map _).ne_zero
  have hroot_iff : ∀ z : ℂ, z ∈ (p.map (Int.castRingHom ℂ)).roots ↔ aeval z p = 0 := fun z => by
    rw [Polynomial.mem_roots hpne, IsRoot, eval_map, aeval_def, algebraMap_int_eq]
  constructor
  · intro h w hw
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) (n := 2) (by norm_num)
    set z : ℂ := (w + s) / 2 with hzdef
    have hquad : z ^ 2 - w * z + 1 = 0 := by rw [hzdef]; linear_combination hs / 4
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0] at hquad; simp at hquad
    have hsum : z + z⁻¹ = w := by
      field_simp; linear_combination hquad
    have hroot : ∀ u : ℂ, u ≠ 0 → u + u⁻¹ = w → ‖u‖ ≤ 1 := by
      intro u hu0 hu
      have hpu : aeval u p = 0 := by
        rw [hp, eval_poly_of_trace hq u hu0, hu, hw, mul_zero]
      refine norm_root_le_one_of_mahlerMeasure_eq_one h ?_
      rw [mem_aroots']
      exact ⟨by rwa [algebraMap_int_eq], hpu⟩
    have h1 : ‖z‖ ≤ 1 := hroot z hz0 hsum
    have h2 : ‖z⁻¹‖ ≤ 1 := hroot z⁻¹ (inv_ne_zero hz0) (by rw [inv_inv, add_comm]; exact hsum)
    have hnorm : ‖z‖ = 1 := by
      rw [norm_inv] at h2
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have : 1 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        have : 1 < ‖z‖⁻¹ := one_lt_inv₀ hpos |>.mpr hlt
        linarith
      linarith
    have hinv : z⁻¹ = (starRingEnd ℂ) z := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
    rw [← hsum, hinv, Complex.add_conj]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    have := Complex.abs_re_le_norm z
    rw [hnorm] at this
    rw [abs_mul]; norm_num; linarith
  · intro hall
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hmon.map _).leadingCoeff, norm_one, one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hzp : aeval z p = 0 := (hroot_iff z).mp hz
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, hp0] at hzp; exact one_ne_zero hzp
    obtain ⟨him, hle⟩ := hall (z + z⁻¹) (by
      rw [hp, eval_poly_of_trace hq z hz0] at hzp
      exact (mul_eq_zero.mp hzp).resolve_left (pow_ne_zero g hz0))
    have hreal : z + z⁻¹ = ((z + z⁻¹).re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im (z + z⁻¹)]
      rw [him]; simp
    have hfib : z ^ 2 - (((z + z⁻¹).re : ℝ) : ℂ) * z + 1 = 0 := by
      rw [← hreal]; field_simp; ring
    rw [fiber_on_circle_closed hle hfib, max_self]

theorem charpoly_coeff_card (B : Matrix l l ℤ) : B.charpoly.coeff (Fintype.card l) = 1 := by
  rw [← charpoly_natDegree_eq_dim B]; exact charpoly_monic B

/-- **Step 5, symmetric form.** For symmetric `B`, the trace realisation has Mahler measure `1`
iff every eigenvalue of `B` lies in `[−2, 2]` (McKee–Smyth's "cyclotomic matrix"). -/
theorem isSymm_mahlerMeasure_traceMatrix_eq_one_iff {B : Matrix l l ℤ} (hB : B.IsSymm) :
    ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∀ y : ℝ, aeval y B.charpoly = 0 → |y| ≤ 2 := by
  rw [traceMatrix_charpoly, mahlerMeasure_poly_of_trace_eq_one_iff
    (charpoly_natDegree_eq_dim B).le (charpoly_coeff_card B)]
  constructor
  · intro h y hy
    have := (h (y : ℂ) (by rw [aeval_ofReal_int, hy]; simp)).2
    simpa using this
  · intro h w hw
    have him := isSymm_charpoly_root_im_eq_zero hB hw
    refine ⟨him, h w.re ?_⟩
    have hw' : w = (w.re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [him]; simp
    rw [hw', aeval_ofReal_int] at hw
    exact_mod_cast hw

theorem aeval_zero_traceMatrix_charpoly (B : Matrix l l ℤ) :
    aeval (0 : ℂ) (traceMatrix B).charpoly = 1 := by
  rw [traceMatrix_charpoly, eval_zero_poly_of_trace, charpoly_coeff_card, map_one]

/-- Kronecker side: a cyclotomic symmetric `B` realises only roots of unity. -/
theorem isSymm_traceMatrix_root_pow_eq_one {B : Matrix l l ℤ} (hB : B.IsSymm)
    (hspec : ∀ y : ℝ, aeval y B.charpoly = 0 → |y| ≤ 2)
    {z : ℂ} (hz : z ∈ (traceMatrix B).charpoly.aroots ℂ) : ∃ n, 0 < n ∧ z ^ n = 1 := by
  have hz0 : z ≠ 0 := by
    intro h0
    have := (mem_aroots'.mp hz).2
    rw [h0, aeval_zero_traceMatrix_charpoly] at this
    exact one_ne_zero this
  exact pow_eq_one_of_mahlerMeasure_eq_one
    ((isSymm_mahlerMeasure_traceMatrix_eq_one_iff hB).mpr hspec) hz0 hz

/-- Non-cyclotomic side: one eigenvalue of `B` outside `[−2, 2]` forces `M > 1`. -/
theorem isSymm_one_lt_mahlerMeasure_traceMatrix {B : Matrix l l ℤ} (hB : B.IsSymm)
    {y : ℝ} (hy : aeval y B.charpoly = 0) (hy2 : 2 < |y|) :
    1 < ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hne : (traceMatrix B).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  refine lt_of_le_of_ne (one_le_mahlerMeasure_of_ne_zero hne) (Ne.symm fun h => ?_)
  have := ((isSymm_mahlerMeasure_traceMatrix_eq_one_iff hB).mp h) y hy
  linarith

/-- Two-route consistency check: `charpoly lehmerMatrix = lehmerPoly` re-derived through the
general Step 3 and `lehmerB_charpoly`, independently of `lehmerMatrix_charpoly`'s cofactor
expansion. -/
example : (traceMatrix lehmerB).charpoly = lehmerPoly := by
  rw [traceMatrix_charpoly, lehmerB_charpoly, Fintype.card_fin, ← lehmerPoly_eq_trace]

theorem lehmerB_exists_root_gt_two : ∃ y : ℝ, aeval y lehmerB.charpoly = 0 ∧ 2 < |y| := by
  obtain ⟨y, hy, hr⟩ : ∃ x ∈ Set.Ioo (2 : ℝ) 3, aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [lehmerTrace_aeval]; norm_num)
      (by rw [lehmerTrace_aeval]; norm_num)
  refine ⟨y, by rw [lehmerB_charpoly]; exact hr, ?_⟩
  rw [abs_of_pos (by linarith [hy.1])]; exact hy.1

theorem one_lt_mahlerMeasure_lehmerPoly :
    1 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨y, hy, hy2⟩ := lehmerB_exists_root_gt_two
  have := isSymm_one_lt_mahlerMeasure_traceMatrix lehmerB_isSymm hy hy2
  rwa [← lehmerMatrix_eq_traceMatrix, lehmerMatrix_charpoly] at this

/-- **McKee–Smyth (IMRN 2012), as a named `Prop` — stated, NOT proved.** Every integer symmetric
matrix is either cyclotomic (Mahler measure `1`) or has Mahler measure at least Lehmer's. Dropping
`IsSymm` turns this into Lehmer's conjecture for reciprocal polynomials (open); see header. -/
def McKeeSmythLehmer : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm →
    ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ∨
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure
        ≤ ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure

/-- `McKeeSmythLehmer` with the `IsSymm` hypothesis dropped. Every monic integer `q` is the charpoly of
some integer matrix, so this quantifies over every `poly_of_trace q n`: it is Lehmer's problem for
reciprocal polynomials, which is **open**. -/
def LehmerReciprocal : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ),
    ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ∨
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure
        ≤ ((traceMatrix B).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure

/-- The symmetric case is a special case of `LehmerReciprocal`. -/
theorem mcKeeSmythLehmer_of_lehmerReciprocal (h : LehmerReciprocal) : McKeeSmythLehmer :=
  fun n B _ => h n B

/-- **The bound in `McKeeSmythLehmer` is attained.** `lehmerB` is symmetric,
non-cyclotomic, and attains the bound with equality. So the constant is the best possible, and the
second disjunct is not vacuous. -/
theorem mcKeeSmythLehmer_sharp :
    lehmerB.IsSymm ∧
    ((traceMatrix lehmerB).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure ≠ 1 ∧
    ((traceMatrix lehmerB).charpoly.map (Int.castRingHom ℂ)).mahlerMeasure
      = (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine ⟨lehmerB_isSymm, ?_, by rw [← lehmerMatrix_eq_traceMatrix, lehmerMatrix_charpoly]⟩
  rw [← lehmerMatrix_eq_traceMatrix, lehmerMatrix_charpoly]
  exact ne_of_gt one_lt_mahlerMeasure_lehmerPoly

/-- The bipartite Coxeter element `W = R_b R_w` in simple-root coordinates, for a bipartite graph
with biadjacency `C` (both colour classes indexed by `l`). `R_b = [[−1, C], [0, 1]]` and
`R_w = [[1, 0], [Cᵀ, −1]]` are the products of the commuting reflections in each class. -/
def bipartiteCoxeter (C : Matrix l l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ :=
  fromBlocks (C * Cᵀ - 1) (-C) Cᵀ (-1)

/-- The Cartan / Gram matrix `2 − A` of the bipartite graph with biadjacency `C`. -/
def bipartiteGram (C : Matrix l l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ :=
  fromBlocks 2 (-C) (-Cᵀ) 2

/-- `W` preserves the Gram form: `Wᵀ G W = G`, for every `C`. -/
theorem bipartiteCoxeter_isometry (C : Matrix l l ℤ) :
    (bipartiteCoxeter C)ᵀ * bipartiteGram C * bipartiteCoxeter C = bipartiteGram C := by
  simp only [bipartiteCoxeter, bipartiteGram, fromBlocks_transpose, fromBlocks_multiply,
    transpose_sub, transpose_mul, transpose_transpose, transpose_one, transpose_neg]
  rw [← one_add_one_eq_two]
  congr 1 <;> noncomm_ring

theorem bipartiteCoxeter_mul_inv (C : Matrix l l ℤ) :
    bipartiteCoxeter C * fromBlocks (-1) C (-Cᵀ) (Cᵀ * C - 1) = 1 := by
  rw [bipartiteCoxeter, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> noncomm_ring

/-- `W + W⁻¹ = (CCᵀ − 2) ⊕ (CᵀC − 2)`: the orthogonal analogue of `traceMatrix_add_inv`. -/
theorem bipartiteCoxeter_add_inv (C : Matrix l l ℤ) :
    bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹ = fromBlocks (C * Cᵀ - 2) 0 0 (Cᵀ * C - 2) := by
  rw [Matrix.inv_eq_right_inv (bipartiteCoxeter_mul_inv C), bipartiteCoxeter, fromBlocks_add,
    ← one_add_one_eq_two]
  congr 1 <;> first | noncomm_ring | abel

/-- The Seifert form of the bipartite plumbing, `V = [[1, −C], [0, 1]]`. Its symmetrisation is the
Gram form (`bipartiteSeifert_add_transpose`); its antisymmetrisation `[[0, −C], [Cᵀ, 0]]` is the
intersection form of the fibre surface, unimodular iff `det C = ±1` (`det e10C = 1`). -/
def bipartiteSeifert (C : Matrix l l ℤ) : Matrix (l ⊕ l) (l ⊕ l) ℤ :=
  fromBlocks 1 (-C) 0 1

omit [Fintype l] in
theorem bipartiteSeifert_add_transpose (C : Matrix l l ℤ) :
    bipartiteSeifert C + (bipartiteSeifert C)ᵀ = bipartiteGram C := by
  rw [bipartiteSeifert, bipartiteGram, fromBlocks_transpose, fromBlocks_add, ← one_add_one_eq_two]
  simp

/-- **Monodromy formula** `V W = −Vᵀ`, i.e. `W = −V⁻¹Vᵀ`. Thurston's twist product on the plumbed
curve system acts on `H₁` by `V⁻¹Vᵀ = −W`; for `C = e10C` that is the monodromy of the
(−2,3,7) pretzel knot, whose Alexander polynomial is therefore `lehmerPoly (−X)`. -/
theorem bipartiteSeifert_mul_bipartiteCoxeter (C : Matrix l l ℤ) :
    bipartiteSeifert C * bipartiteCoxeter C = -(bipartiteSeifert C)ᵀ := by
  rw [bipartiteSeifert, bipartiteCoxeter, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_neg]
  congr 1 <;> (try simp) <;> abel

/-- `W` preserves the Seifert form: `Wᵀ V W = V`, for every `C`. -/
theorem bipartiteCoxeter_seifert (C : Matrix l l ℤ) :
    (bipartiteCoxeter C)ᵀ * bipartiteSeifert C * bipartiteCoxeter C = bipartiteSeifert C := by
  have h := congrArg Matrix.transpose (bipartiteSeifert_mul_bipartiteCoxeter C)
  rw [transpose_mul, transpose_neg, transpose_transpose] at h
  rw [Matrix.mul_assoc, bipartiteSeifert_mul_bipartiteCoxeter, Matrix.mul_neg, h]
  exact neg_neg _

/-- **`W` is symplectic** for the intersection form `V − Vᵀ`, for every `C`. So `e10Coxeter` lies in
`O(e10Gram)` *and* in the symplectic group of the (−2,3,7) fibre's intersection form. -/
theorem bipartiteCoxeter_skew (C : Matrix l l ℤ) :
    (bipartiteCoxeter C)ᵀ * (bipartiteSeifert C - (bipartiteSeifert C)ᵀ) * bipartiteCoxeter C
      = bipartiteSeifert C - (bipartiteSeifert C)ᵀ := by
  have hV := bipartiteCoxeter_seifert C
  have hVt := congrArg Matrix.transpose hV
  rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at hVt
  rw [Matrix.mul_sub, Matrix.sub_mul, hV, hVt]

/-- **The orthogonal realisation reduces to the same band-edge determinant.**
`charpoly W = poly_of_trace (charpoly (CCᵀ − 2)) g`. Proof over `ℤ[X]`: right-multiplying
`charmatrix W` by two block-triangular matrices gives `[[P² − X CCᵀ, C], [0, P]]` with `P = X + 1`,
so `det(charmatrix W) · Pᵍ = det(P² − X CCᵀ) · Pᵍ`. Cancel `Pᵍ`, then use
`P² − X CCᵀ = 1 + X(X − (CCᵀ − 2))` and `det_trace_reduction`. -/
theorem bipartiteCoxeter_charpoly (C : Matrix l l ℤ) :
    (bipartiteCoxeter C).charpoly = poly_of_trace (C * Cᵀ - 2).charpoly (Fintype.card l) := by
  rw [← det_trace_reduction]
  set Cm : Matrix l l ℤ[X] := C.map (Polynomial.C : ℤ →+* ℤ[X]) with hCm
  set P : ℤ[X] := X + 1 with hP
  have hCt : Cᵀ.map (Polynomial.C : ℤ →+* ℤ[X]) = Cmᵀ := by rw [hCm, transpose_map]
  have hK : (C * Cᵀ).map (Polynomial.C : ℤ →+* ℤ[X]) = Cm * Cmᵀ := by
    rw [Matrix.map_mul, hCt]
  have hchar : charmatrix (bipartiteCoxeter C)
      = fromBlocks (P • 1 - Cm * Cmᵀ) Cm (-Cmᵀ) (P • 1) := by
    have hneg1 : -((-1 : Matrix l l ℤ).map ⇑(Polynomial.C : ℤ →+* ℤ[X])) = (1 : Matrix l l ℤ[X]) := by
      ext i j; simp [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
    have hA : ((C * Cᵀ - 1).map ⇑(Polynomial.C : ℤ →+* ℤ[X])) = Cm * Cmᵀ - 1 := by
      rw [Matrix.map_sub _ (fun a b => map_sub _ a b), hK, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [charmatrix, RingHom.mapMatrix_apply, bipartiteCoxeter, fromBlocks_map,
        Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        ← fromBlocks_one (l := l) (m := l) (α := ℤ[X]), fromBlocks_smul,
        sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, hA, hneg1, hCt]
    congr 1
    · rw [hP, add_smul, one_smul]; abel
    · rw [smul_zero, zero_add, hCm]; ext i j; simp [Matrix.map_apply]
    · simp
    · rw [hP, add_smul, one_smul]
  have h1 : charmatrix (bipartiteCoxeter C) * fromBlocks 1 0 Cmᵀ 1
      = fromBlocks (P • 1) Cm ((X : ℤ[X]) • Cmᵀ) (P • 1) := by
    rw [hchar, fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, hP, add_smul, one_smul]; abel
    · simp
  have h2 : fromBlocks (P • 1) Cm ((X : ℤ[X]) • Cmᵀ) (P • 1)
        * fromBlocks (P • 1) 0 (-((X : ℤ[X]) • Cmᵀ)) 1
      = fromBlocks ((P * P) • 1 - (X : ℤ[X]) • (Cm * Cmᵀ)) Cm 0 (P • 1) := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul, smul_smul,
        ← sub_eq_add_neg]
    · simp
    · rw [Matrix.smul_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul, smul_comm]; simp
    · simp
  have hPne : P ^ Fintype.card l ≠ 0 := by
    refine pow_ne_zero _ ?_
    have := (monic_X_add_C (1 : ℤ)).ne_zero
    simpa [hP] using this
  have hdet := congrArg Matrix.det
    (show charmatrix (bipartiteCoxeter C) * fromBlocks 1 0 Cmᵀ 1
        * fromBlocks (P • 1) 0 (-((X : ℤ[X]) • Cmᵀ)) 1
      = fromBlocks ((P * P) • 1 - (X : ℤ[X]) • (Cm * Cmᵀ)) Cm 0 (P • 1) by rw [h1, h2])
  simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one,
    det_smul] at hdet
  rw [Matrix.charpoly]
  apply mul_right_cancel₀ hPne
  rw [hdet]
  congr 1
  rw [Matrix.map_sub _ (fun a b => map_sub _ a b), hK]
  congr 1
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij; simp [hP, Matrix.ofNat_apply]; ring
  · simp [hij, Matrix.ofNat_apply]

/-- `χ_W(1) = det G`, from `1 − W = R_b · diag(−1, 1) · G`. So an unramified-at-1 Salem polynomial
(`|χ(1)| = 1`) realised this way forces a unimodular Gram form. -/
theorem bipartiteCoxeter_charpoly_eval_one (C : Matrix l l ℤ) :
    (bipartiteCoxeter C).charpoly.eval 1 = (bipartiteGram C).det := by
  rw [eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, one_smul]
  have hS : (fromBlocks (-1) 0 0 1 : Matrix (l ⊕ l) (l ⊕ l) ℤ).det = (-1) ^ Fintype.card l := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_neg, det_one, mul_one]
  have hR : (fromBlocks (-1) C 0 1 : Matrix (l ⊕ l) (l ⊕ l) ℤ).det = (-1) ^ Fintype.card l := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_neg, det_one, mul_one]
  have hfac : 1 - bipartiteCoxeter C
      = fromBlocks (-1) C 0 1 * (fromBlocks (-1) 0 0 1 * bipartiteGram C) := by
    rw [bipartiteCoxeter, bipartiteGram, fromBlocks_multiply, fromBlocks_multiply,
      ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← one_add_one_eq_two]
    congr 1 <;> noncomm_ring
  rw [hfac, det_mul, det_mul, hR, hS, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

omit [Fintype l] in
theorem bipartiteGram_isSymm (C : Matrix l l ℤ) : (bipartiteGram C).IsSymm := by
  rw [Matrix.IsSymm, bipartiteGram, fromBlocks_transpose, transpose_neg, transpose_neg,
    transpose_transpose]
  simp

theorem bipartiteCoxeter_inv (C : Matrix l l ℤ) :
    (bipartiteCoxeter C)⁻¹ = fromBlocks (-1) C (-Cᵀ) (Cᵀ * C - 1) :=
  Matrix.inv_eq_right_inv (bipartiteCoxeter_mul_inv C)

/-- `S = W + W⁻¹` is symmetric. -/
theorem bipartiteTrace_transpose (C : Matrix l l ℤ) :
    (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹)ᵀ
      = bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹ := by
  rw [bipartiteCoxeter_add_inv, fromBlocks_transpose]
  simp [transpose_sub, transpose_mul]

/-- `G S = S G` (with `Sᵀ = S`, this is `G S = Sᵀ G`: `S` is `G`-self-adjoint). -/
theorem bipartiteGram_commute_trace (C : Matrix l l ℤ) :
    Commute (bipartiteGram C) (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) := by
  rw [bipartiteCoxeter_add_inv, Commute, SemiconjBy, bipartiteGram, fromBlocks_multiply,
    fromBlocks_multiply, ← one_add_one_eq_two]
  congr 1 <;> noncomm_ring

/-- `S` commutes with `W`. -/
theorem bipartiteCoxeter_commute_trace (C : Matrix l l ℤ) :
    Commute (bipartiteCoxeter C) (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) := by
  have h1 := bipartiteCoxeter_mul_inv C
  have h2 : fromBlocks (-1) C (-Cᵀ) (Cᵀ * C - 1) * bipartiteCoxeter C = 1 :=
    mul_eq_one_comm.mp h1
  rw [bipartiteCoxeter_inv, Commute, SemiconjBy, Matrix.mul_add, Matrix.add_mul, h1, h2]

private theorem commute_aeval_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {a b : Matrix n n ℤ} (h : Commute a b) (p : ℤ[X]) : Commute a (aeval b p) := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

private theorem transpose_aeval {n : Type*} [Fintype n] [DecidableEq n]
    (b : Matrix n n ℤ) (p : ℤ[X]) : (aeval b p)ᵀ = aeval bᵀ p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_smul, transpose_pow]

/-- **The `G·h(S)` lemma.** For every `h ∈ ℤ[X]`, `G·h(S)` is symmetric. -/
theorem bipartiteGram_mul_aeval_isSymm (C : Matrix l l ℤ) (h : ℤ[X]) :
    (bipartiteGram C * aeval (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) h).IsSymm := by
  have hG : (bipartiteGram C)ᵀ = bipartiteGram C := bipartiteGram_isSymm C
  rw [Matrix.IsSymm, transpose_mul, transpose_aeval, bipartiteTrace_transpose, hG]
  exact (commute_aeval_of_commute (bipartiteGram_commute_trace C) h).symm.eq

/-- **The `G·h(S)` lemma.** For every `h ∈ ℤ[X]`, `W` preserves `G·h(S)`. -/
theorem bipartiteCoxeter_isometry_aeval (C : Matrix l l ℤ) (h : ℤ[X]) :
    (bipartiteCoxeter C)ᵀ * (bipartiteGram C * aeval (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) h)
        * bipartiteCoxeter C
      = bipartiteGram C * aeval (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) h := by
  have hc := (commute_aeval_of_commute (bipartiteCoxeter_commute_trace C) h).eq
  set p := aeval (bipartiteCoxeter C + (bipartiteCoxeter C)⁻¹) h
  calc (bipartiteCoxeter C)ᵀ * (bipartiteGram C * p) * bipartiteCoxeter C
      = (bipartiteCoxeter C)ᵀ * bipartiteGram C * (p * bipartiteCoxeter C) := by
        simp only [Matrix.mul_assoc]
    _ = (bipartiteCoxeter C)ᵀ * bipartiteGram C * bipartiteCoxeter C * p := by
        rw [← hc]; simp only [Matrix.mul_assoc]
    _ = bipartiteGram C * p := by rw [bipartiteCoxeter_isometry]


/-- Biadjacency of `T_{2,3,7}` (= the E₁₀ Dynkin diagram). Label the diagram with branch vertex `0`
and arms `0–1`, `0–2–3`, `0–4–5–6–7–8–9`. Rows are the black vertices `(0, 3, 5, 7, 9)`, columns
the white vertices `(1, 2, 4, 6, 8)`; an entry is `1` exactly on an edge. -/
def e10C : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1]

def e10Gram : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := bipartiteGram e10C

def e10Coxeter : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := bipartiteCoxeter e10C

theorem e10_bandEdge_eq : e10C * e10Cᵀ - 2
    = !![1, 1, 1, 0, 0; 1, -1, 0, 0, 0; 1, 0, 0, 1, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, -1] := by
  decide

/-- The relabelling of E₁₀'s black vertices that carries its band-edge matrix to `lehmerB`. -/
def e10Sigma : Equiv.Perm (Fin 5) :=
  ⟨![4, 3, 2, 0, 1], ![3, 4, 2, 1, 0], by decide, by decide⟩

/-- **The σ theorem.** `lehmerB` *is* E₁₀'s band-edge matrix `CCᵀ − 2`, up to relabelling. The
symplectic witness `lehmerMatrix = traceMatrix lehmerB` and the orthogonal witness `e10Coxeter`
are built from one integer symmetric matrix. -/
theorem lehmerB_eq_e10_bandEdge_submatrix :
    lehmerB = (e10C * e10Cᵀ - 2).submatrix e10Sigma e10Sigma := by
  rw [e10_bandEdge_eq]; decide

theorem e10_bandEdge_charpoly : (e10C * e10Cᵀ - 2).charpoly = lehmerTrace := by
  rw [← lehmerB_charpoly, lehmerB_eq_e10_bandEdge_submatrix]
  exact (Matrix.charpoly_reindex e10Sigma.symm _).symm

/-- **The E₁₀ Coxeter element has characteristic polynomial `lehmerPoly`.** -/
theorem e10Coxeter_charpoly : e10Coxeter.charpoly = lehmerPoly := by
  rw [e10Coxeter, bipartiteCoxeter_charpoly, e10_bandEdge_charpoly, Fintype.card_fin,
    ← lehmerPoly_eq_trace]

theorem e10Coxeter_isometry : e10Coxeterᵀ * e10Gram * e10Coxeter = e10Gram :=
  bipartiteCoxeter_isometry e10C

/-- `det e10Gram = −1` (unimodular), read off `χ_W(1) = L(1) = −1`. -/
theorem e10Gram_det : e10Gram.det = -1 := by
  rw [e10Gram, ← bipartiteCoxeter_charpoly_eval_one, ← e10Coxeter, e10Coxeter_charpoly, lehmerPoly]
  norm_num

theorem e10Gram_diag (i : Fin 5 ⊕ Fin 5) : e10Gram i i = 2 := by
  rcases i with i | i <;> simp [e10Gram, bipartiteGram, Matrix.ofNat_apply]

theorem e10Gram_isSymm : e10Gram.IsSymm := bipartiteGram_isSymm e10C

/-! ### `e10Gram55`: Lehmer's polynomial on `U^⊕5`, constructively

`G·(S + 1)` with `S = W + W⁻¹`. The twist by `S + 1` multiplies the form on each `S`-eigenplane by
`y + 1`, where `y` is the corresponding root of `lehmerTrace`. That is negative at exactly the two
roots below `−1`, so two positive-definite planes flip and `(9,1)` becomes `(5,5)`.
`S + 1` is a unit because `∏ (yᵢ + 1) = −lehmerTrace(−1) = 1`. Below, no signature theory is
used: the form is shown isometric to `U^⊕5` by an explicit `P ∈ GL₁₀(ℤ)`. -/

/-- The `(5,5)` form `G·(S + 1)` for E₁₀. -/
def e10Gram55 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  e10Gram * fromBlocks (e10C * e10Cᵀ - 1) 0 0 (e10Cᵀ * e10C - 1)

/-- `e10Gram55` is the `G·h(S)` instance with `h = X + 1`. -/
theorem e10Gram55_eq_aeval :
    e10Gram55 = e10Gram * aeval (e10Coxeter + e10Coxeter⁻¹) (X + 1 : ℤ[X]) := by
  rw [e10Gram55, e10Coxeter, bipartiteCoxeter_add_inv, map_add, aeval_X, map_one,
    ← fromBlocks_one, fromBlocks_add]
  congr 2 <;> first | simp | (rw [← one_add_one_eq_two]; abel)

theorem e10Gram55_isSymm : e10Gram55.IsSymm := by
  rw [e10Gram55_eq_aeval]; exact bipartiteGram_mul_aeval_isSymm e10C _

theorem e10Coxeter_isometry55 : e10Coxeterᵀ * e10Gram55 * e10Coxeter = e10Gram55 := by
  rw [e10Gram55_eq_aeval]; exact bipartiteCoxeter_isometry_aeval e10C _

theorem e10Gram55_diag_even (i : Fin 5 ⊕ Fin 5) : Even (e10Gram55 i i) := by
  revert i; decide

/-- The hyperbolic form `U^⊕5`, pairing `inl i` with `inr i`. -/
def hyperbolic5 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ := fromBlocks 0 1 1 0

/-- The change of basis: columns `e₁…e₅` (isotropic, entries in `{−1,0,1}`) then the dual
isotropic `f₁…f₅`. Not unique; any `P` with these properties is an equally valid certificate. -/
def e10P55 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  fromBlocks
    !![0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0]
    !![0, 0, -7, -2, -6; 0, -1, -4, -1, -2; -2, -1, -2, 0, -3; 0, 0, 0, 0, -1; 0, 0, -2, 0, 0]
    !![0, 0, 1, 0, -1; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, -1, 1]
    !![1, 0, -6, -2, -4; -1, -1, -3, -1, -3; 0, 0, -5, -1, -5; -1, 0, 0, 0, -2; 0, 0, 0, 0, 0]

/-- **`e10Gram55 ≅ U^⊕5` over ℤ.** -/
theorem e10P55_congr : e10P55ᵀ * e10Gram55 * e10P55 = hyperbolic5 := by
  decide

/-- `det P = −1`, via the Schur complement on the unimodular top-left block. -/
theorem e10P55_det : e10P55.det = -1 := by
  let A : Matrix (Fin 5) (Fin 5) ℤ :=
    !![0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0]
  let Ainv : Matrix (Fin 5) (Fin 5) ℤ :=
    !![0, 0, 0, 0, 1; 0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, -1, 0; 0, 0, 0, 1, 0]
  have hA : Ainv * A = 1 := by decide
  letI : Invertible A := invertibleOfLeftInverse A Ainv hA
  have hinv : ⅟A = Ainv := rfl
  rw [e10P55, det_fromBlocks₁₁, hinv]
  have hN : (!![1, 0, -6, -2, -4; -1, -1, -3, -1, -3; 0, 0, -5, -1, -5; -1, 0, 0, 0, -2;
        0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℤ)
      - !![0, 0, 1, 0, -1; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, -1, 1] * Ainv
        * !![0, 0, -7, -2, -6; 0, -1, -4, -1, -2; -2, -1, -2, 0, -3; 0, 0, 0, 0, -1;
          0, 0, -2, 0, 0]
      = !![1, 0, 1, 0, 1; -1, -1, -3, -1, -2; 0, 0, 2, 1, 1; 1, 1, 2, 0, 1;
          -2, -1, -2, 0, -1] := by decide
  rw [hN]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_of_le_castSucc,
        Fin.succAbove_of_castSucc_lt]

/-- `det e10Gram55 = −1`: `det G · det(CCᵀ − 1) · det(CᵀC − 1) = (−1)·1·1`. -/
theorem e10Gram55_det : e10Gram55.det = -1 := by
  have h1 : e10C * e10Cᵀ - 1
      = !![2, 1, 1, 0, 0; 1, 0, 0, 0, 0; 1, 0, 1, 1, 0; 0, 0, 1, 1, 1; 0, 0, 0, 1, 0] := by
    decide
  have h2 : e10Cᵀ * e10C - 1
      = !![0, 1, 1, 0, 0; 1, 1, 1, 0, 0; 1, 1, 1, 1, 0; 0, 0, 1, 1, 1; 0, 0, 0, 1, 1] := by
    decide
  rw [e10Gram55, det_mul, e10Gram_det, det_fromBlocks_zero₂₁, h1, h2]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_of_le_castSucc,
        Fin.succAbove_of_castSucc_lt]

end BandEdge
