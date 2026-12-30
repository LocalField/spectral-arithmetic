import SpectralArithmetic.BandEdge

/-! # The orthogonal centralizer of Lehmer's matrix

**Result.** The integer orthogonal matrices
commuting with `lehmerMatrix` are exactly `±1` (`lehmerMatrix_orthogonal_centralizer`).

The proof carries the plane calculation of the QK-norm gauge theorem in the `weight-relations` repository
(`WeightRelations.scaledRotation_preserves_diagonal_iff`, `formal/WeightRelations/QKNorm.lean`) over to
`traceMatrix B = [[0, −1], [1, B]]`:

* `planeBlock t = [[0, −1], [1, t]]` is the block of `traceMatrix B` on the plane of an eigenvalue `t`
  of a symmetric `B` (orthonormal coordinates `(v, 0), (0, v)`). Its commutant is `a • 1 + b • C`
  (`commute_planeBlock_iff`), whose two columns have inner product `t b²`. So for `t ≠ 0` only `±1`
  is Euclidean-orthogonal (`planeBlock_orthogonal_iff`). At `t = 0` the block is a quarter-turn and a
  whole circle survives (`planeBlock_zero_orthogonal`). That is the analogue of pair-symmetric gains:
  an elliptic map seen through a non-isometric frame keeps only signs.
* `traceMatrix_orthogonal_centralizer_iff`: for symmetric `B` with `det B ≠ 0`, an orthogonal `U`
  commutes with `traceMatrix B` iff `U = P ⊕ P` with `P` orthogonal and commuting with `B`. (`U` also
  commutes with `Mᵀ`, hence with `M + Mᵀ = 0 ⊕ 2B`, which kills the off-diagonal blocks.)
* `lehmerB_orthogonal_centralizer`: an integer `P` commuting with `lehmerB` is fixed by its last row
  (`eq_lehmerCommutant`), that row is a column of the orthogonal `P`, so it is a signed unit vector,
  and of the ten cases only `±1` is orthogonal.

**Scope.** Over `ℝ` the orthogonal centralizer of `lehmerMatrix` is `(ℤ/2)⁵`: one sign per plane,
since all five trace roots are nonzero and distinct. That was checked numerically and is not
formalised here, because it needs the eigenvectors of `lehmerB`. The integer statement is that real
group meeting `GL₁₀(ℤ)`. The plane lemma holds for `t` on either side of `2`, so none of this bounds
Lehmer's number. -/

open Polynomial Matrix

section LehmerCentralizer

/-! ### The plane block -/

/-- The block of `traceMatrix B` on the invariant plane of an eigenvalue `t` of symmetric `B`. -/
def planeBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, t]

theorem commute_planeBlock_iff (t : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute X (planeBlock t) ↔ ∃ a b : ℝ, X = a • 1 + b • planeBlock t := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h.eq 0) 0
    have h01 := congrFun (congrFun h.eq 0) 1
    have h10 := congrFun (congrFun h.eq 1) 0
    simp [planeBlock, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
    refine ⟨X 0 0, X 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeBlock] <;> linarith
  · rintro ⟨a, b, rfl⟩
    change (a • 1 + b • planeBlock t) * planeBlock t = planeBlock t * (a • 1 + b • planeBlock t)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]

/-- **The plane lemma.** For `t ≠ 0`, the only Euclidean-orthogonal elements of the commutant of
`planeBlock t` are `±1`: the columns of `a • 1 + b • C` have inner product `t b²`. -/
theorem planeBlock_orthogonal_iff {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    (a • 1 + b • planeBlock t) * (a • 1 + b • planeBlock t)ᵀ = 1 ↔ b = 0 ∧ (a = 1 ∨ a = -1) := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [planeBlock, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have hb : b = 0 := by
      have : t * (b * b) = 0 := by linear_combination -h01
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)
    subst hb
    exact ⟨rfl, mul_self_eq_one_iff.mp (by linarith)⟩
  · rintro ⟨rfl, ha | ha⟩ <;> subst ha <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [planeBlock, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Witness: `t ≠ 0` is needed.** At `t = 0` the block is a quarter-turn, orthogonal itself, so a
whole circle of the commutant is orthogonal (the analogue of pair-symmetric gains). -/
theorem planeBlock_zero_orthogonal : planeBlock 0 * (planeBlock 0)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeBlock, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Block reduction for the trace realisation -/

variable {l : Type*} [DecidableEq l] [Fintype l]

lemma eq_zero_of_mul_eq_zero_of_det_ne_zero {Q B : Matrix l l ℤ} (hdet : B.det ≠ 0)
    (h : Q * B = 0) : Q = 0 := by
  have : B.det • Q = 0 := by
    calc B.det • Q = Q * (B * B.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = Q * B * B.adjugate := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.zero_mul]
  exact (smul_eq_zero.mp this).resolve_left hdet

lemma eq_zero_of_mul_eq_zero_of_det_ne_zero' {R B : Matrix l l ℤ} (hdet : B.det ≠ 0)
    (h : B * R = 0) : R = 0 := by
  have : B.det • R = 0 := by
    calc B.det • R = (B.adjugate * B) * R := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = B.adjugate * (B * R) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  exact (smul_eq_zero.mp this).resolve_left hdet

/-- **Block reduction.** For symmetric `B` with `det B ≠ 0`, the orthogonal integer matrices commuting
with `traceMatrix B` are exactly `P ⊕ P` with `P` orthogonal and commuting with `B`. -/
theorem traceMatrix_orthogonal_centralizer_iff {B : Matrix l l ℤ} (hB : B.IsSymm) (hdet : B.det ≠ 0)
    (U : Matrix (l ⊕ l) (l ⊕ l) ℤ) :
    (Uᵀ * U = 1 ∧ U * traceMatrix B = traceMatrix B * U) ↔
      ∃ P : Matrix l l ℤ, Pᵀ * P = 1 ∧ P * B = B * P ∧ U = fromBlocks P 0 0 P := by
  constructor
  · rintro ⟨hU, hc⟩
    have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
    have h1 : (traceMatrix B)ᵀ * Uᵀ = Uᵀ * (traceMatrix B)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, hc]
    have hct : U * (traceMatrix B)ᵀ = (traceMatrix B)ᵀ * U := by
      calc U * (traceMatrix B)ᵀ = U * (traceMatrix B)ᵀ * (Uᵀ * U) := by rw [hU, Matrix.mul_one]
        _ = U * ((traceMatrix B)ᵀ * Uᵀ) * U := by simp only [Matrix.mul_assoc]
        _ = U * (Uᵀ * (traceMatrix B)ᵀ) * U := by rw [h1]
        _ = (U * Uᵀ) * (traceMatrix B)ᵀ * U := by simp only [Matrix.mul_assoc]
        _ = (traceMatrix B)ᵀ * U := by rw [hU', Matrix.one_mul]
    have hsum : U * (traceMatrix B + (traceMatrix B)ᵀ) = (traceMatrix B + (traceMatrix B)ᵀ) * U := by
      rw [Matrix.mul_add, Matrix.add_mul, hc, hct]
    have hN : traceMatrix B + (traceMatrix B)ᵀ = fromBlocks 0 0 0 ((2 : ℤ) • B) := by
      rw [traceMatrix, fromBlocks_transpose, fromBlocks_add, hB.eq, two_smul]
      simp
    have hdet2 : ((2 : ℤ) • B).det ≠ 0 := by
      rw [det_smul]
      exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hdet
    obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, U = fromBlocks P Q R S :=
      ⟨_, _, _, _, (fromBlocks_toBlocks U).symm⟩
    rw [hN, fromBlocks_multiply, fromBlocks_multiply] at hsum
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at hsum
    obtain ⟨-, hQ, hR, -⟩ := hsum
    have hQ0 : Q = 0 := eq_zero_of_mul_eq_zero_of_det_ne_zero hdet2 hQ
    have hR0 : R = 0 := eq_zero_of_mul_eq_zero_of_det_ne_zero' hdet2 hR.symm
    subst hQ0 hR0
    rw [traceMatrix, fromBlocks_multiply, fromBlocks_multiply] at hc
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, fromBlocks_inj] at hc
    obtain ⟨-, hPS, -, hSB⟩ := hc
    obtain rfl : P = S := neg_inj.mp hPS
    rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one] at hU
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hU
    exact ⟨P, hU.1, hSB, rfl⟩
  · rintro ⟨P, hP, hPB, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [fromBlocks_transpose, fromBlocks_multiply, hP, ← fromBlocks_one]
      simp
    · rw [traceMatrix, fromBlocks_multiply, fromBlocks_multiply, hPB]
      simp

/-! ### The integer commutant of `lehmerB` -/

/-- The matrices commuting with `lehmerB`, parametrised by their last row. -/
def lehmerCommutant (a b c d e : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![a - b + e, -a - c + d, -b + c, b, a;
     -a - c + d, -2 * b + d + e, -a + d, a + b + c, b;
     -b + c, -a + d, a + d + e, b + c + d, c;
     b, a + b + c, b + c + d, c + 2 * d + e, d;
     a, b, c, d, e]

theorem eq_lehmerCommutant {P : Matrix (Fin 5) (Fin 5) ℤ} (h : P * lehmerB = lehmerB * P) :
    P = lehmerCommutant (P 4 0) (P 4 1) (P 4 2) (P 4 3) (P 4 4) := by
  have E : ∀ i j, ∑ k, P i k * lehmerB k j = ∑ k, lehmerB i k * P k j := fun i j => by
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) j
  have e00 := E 0 0
  have e01 := E 0 1
  have e02 := E 0 2
  have e03 := E 0 3
  have e04 := E 0 4
  have e10 := E 1 0
  have e11 := E 1 1
  have e12 := E 1 2
  have e13 := E 1 3
  have e14 := E 1 4
  have e20 := E 2 0
  have e21 := E 2 1
  have e22 := E 2 2
  have e23 := E 2 3
  have e24 := E 2 4
  have e30 := E 3 0
  have e31 := E 3 1
  have e32 := E 3 2
  have e33 := E 3 3
  have e34 := E 3 4
  have e40 := E 4 0
  have e41 := E 4 1
  have e42 := E 4 2
  have e43 := E 4 3
  have e44 := E 4 4
  simp [Fin.sum_univ_five, lehmerB] at e00 e01 e02 e03 e04 e10 e11 e12 e13 e14 e20 e21 e22 e23 e24 e30 e31 e32 e33 e34 e40 e41 e42 e43 e44
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lehmerCommutant] <;> linarith

lemma int_sum_five_sq_eq_one {a b c d e : ℤ} (h : a * a + b * b + c * c + d * d + e * e = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0)
    ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0)
    ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0)
    ∨ (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = 0 ∧ e = 0)
    ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0)
    ∨ (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0 ∧ e = 0)
    ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0)
    ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = -1 ∧ e = 0)
    ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1)
    ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = -1) := by
  have ha1 : -1 ≤ a := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d, mul_self_nonneg e]
  have ha2 : a ≤ 1 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d, mul_self_nonneg e]
  have hb1 : -1 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d, mul_self_nonneg e]
  have hb2 : b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d, mul_self_nonneg e]
  have hc1 : -1 ≤ c := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d, mul_self_nonneg e]
  have hc2 : c ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d, mul_self_nonneg e]
  have hd1 : -1 ≤ d := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg e]
  have hd2 : d ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg e]
  have he1 : -1 ≤ e := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have he2 : e ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;> omega

theorem lehmerB_det : lehmerB.det = -3 := by
  rw [det_eq_sign_charpoly_coeff, lehmerB_charpoly, lehmerTrace]
  simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]

/-- **The integer orthogonal centralizer of `lehmerB` is `±1`.** -/
theorem lehmerB_orthogonal_centralizer {P : Matrix (Fin 5) (Fin 5) ℤ} (hP : Pᵀ * P = 1)
    (hc : P * lehmerB = lehmerB * P) : P = 1 ∨ P = -1 := by
  rw [eq_lehmerCommutant hc] at hP ⊢
  generalize P 4 0 = a at hP ⊢
  generalize P 4 1 = b at hP ⊢
  generalize P 4 2 = c at hP ⊢
  generalize P 4 3 = d at hP ⊢
  generalize P 4 4 = e at hP ⊢
  have h44 := congrFun (congrFun hP 4) 4
  simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h44
  have hsq : a * a + b * b + c * c + d * d + e * e = 1 := by linear_combination h44
  -- The last row is a signed unit vector; only `e = ±1` gives an orthogonal matrix.
  rcases int_sum_five_sq_eq_one hsq with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    simp [lehmerCommutant, Matrix.mul_apply, Fin.sum_univ_five] at h00 h11
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [lehmerCommutant]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [lehmerCommutant]

/-- **Lehmer's matrix has only `±1` as integer orthogonal symmetries.** Through the block reduction,
this is the plane lemma's sign group meeting `GL₁₀(ℤ)`. -/
theorem lehmerMatrix_orthogonal_centralizer (U : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ) :
    (Uᵀ * U = 1 ∧ U * lehmerMatrix = lehmerMatrix * U) ↔ U = 1 ∨ U = -1 := by
  rw [lehmerMatrix_eq_traceMatrix,
    traceMatrix_orthogonal_centralizer_iff lehmerB_isSymm (by rw [lehmerB_det]; norm_num)]
  constructor
  · rintro ⟨P, hP, hPB, rfl⟩
    rcases lehmerB_orthogonal_centralizer hP hPB with rfl | rfl
    · exact Or.inl fromBlocks_one
    · right
      rw [← fromBlocks_one, fromBlocks_neg]
      simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp, fromBlocks_one.symm⟩
    · refine ⟨-1, by rw [transpose_neg, transpose_one, neg_mul_neg, Matrix.one_mul], by simp, ?_⟩
      rw [← fromBlocks_one, fromBlocks_neg]
      simp

end LehmerCentralizer
