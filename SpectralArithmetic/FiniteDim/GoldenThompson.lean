import SpectralArithmetic.FiniteDim.KroneckerSpectral
import SpectralArithmetic.FiniteDim.KleinInequality
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Golden–Thompson: `Tr exp(H₁ + H₂) ≤ Tr(exp H₁ · exp H₂)` by asymptotic spectral pinching

The proof is that of D. Sutter, M. Berta and M. Tomamichel, *Multivariate trace inequalities*, §2.2
(arXiv:1604.03023):

  `log Tr exp(log A + log B) = (1/m) log Tr exp(log A^{⊗m} + log B^{⊗m})`
  `  ≤ (1/m) log Tr exp(log P[A^{⊗m}] + log B^{⊗m}) + log poly(m)/m`   (pinching + operator-monotone log)
  `  = (1/m) log Tr P[A^{⊗m}] B^{⊗m} + log poly(m)/m`                 (commuting case)
  `  = log Tr AB + log poly(m)/m`,

with `P` the spectral pinching onto the eigenspaces of `B^{⊗m}`, whose number of distinct eigenvalues
is at most `(m+1)^d` (types of sequences).

## What each step uses

* **Operator monotonicity of `log`** (`matLog_le_matLog`): Mathlib's `CFC.log_le_log`, which is stated in
  a C⋆-algebra. `Matrix n n ℂ` is not one without a choice of norm, so the proof passes to
  Mathlib's type synonym `CStarMatrix n n ℂ`, which *is* a C⋆-algebra with the same topology: `cfc`,
  `≤` and strict positivity are transported along `CStarMatrix.ofMatrixStarAlgEquiv`
  (`StarAlgHomClass.map_cfc`, `map_nonneg`).
* **The commuting case** (`cfc_exp_matLog_add_of_commute`): the same bridge, then `CFC.exp_log`
  and `NormedSpace.exp_add_of_commute`.
* **Trace monotonicity of `exp`** (`trace_cfc_exp_mono`): from **Klein's inequality**
  (`umegaki_gibbs_nonneg`, `matLog_gibbs` at `β = −1`), plus `0 ≤ Re Tr(PM)` for `P, M ⪰ 0`.
* **Pinching** (§3): level projections of an explicit eigenvalue vector; the pinching inequality
  from the identity `∑_{c,c'} (P_c − P_c') Y (P_c − P_c') = 2(k·pinch Y − Y)`.
* **Tensor powers** (§5): an induction on `m` through `⊗ₖ`, reusing `matLog_kronecker`; the
  eigenvalue count is carried as exponent vectors.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## §1 The `CStarMatrix` bridge: operator-monotone `log` and the commuting case -/

section Bridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real continuous functional calculus on the C⋆-algebra synonym, stated with the synonym's own
`Algebra ℝ` structure (instance search does not find it unaided: `Algebra ℝ` diamond). -/
noncomputable local instance cfcRealCSM :
    ContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- Matrices as elements of the C⋆-algebra synonym. The identity on entries. -/
noncomputable abbrev toCSM : Matrix n n ℂ ≃⋆ₐ[ℂ] CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv

omit [DecidableEq n] in
theorem toCSM_continuous : Continuous (toCSM (n := n)) := continuous_id

/-- `cfc` commutes with the bridge (the matrix side uses the Hermitian-matrix calculus). -/
theorem toCSM_cfc (f : ℝ → ℝ) {a : Matrix n n ℂ} (ha : a.IsHermitian) :
    toCSM (cfc f a) = cfc f (toCSM a) :=
  StarAlgHomClass.map_cfc (S := ℂ) toCSM f a (continuousOn_of_finite_spectrum f a)
    toCSM_continuous ha.isSelfAdjoint (ha.isSelfAdjoint.map toCSM)

/-- The bridge preserves and reflects the Löwner order. -/
theorem toCSM_le_iff {a b : Matrix n n ℂ} : toCSM a ≤ toCSM b ↔ a ≤ b := by
  constructor
  · intro h
    have h' : 0 ≤ toCSM b - toCSM a := sub_nonneg.mpr h
    rw [← map_sub] at h'
    have := map_nonneg (toCSM (n := n)).symm h'
    simpa using sub_nonneg.mp this
  · intro h
    have := map_nonneg (toCSM (n := n)) (sub_nonneg.mpr h)
    rw [map_sub] at this
    exact sub_nonneg.mp this

theorem toCSM_isStrictlyPositive {a : Matrix n n ℂ} (ha : a.PosDef) :
    IsStrictlyPositive (toCSM a) := by
  have h := ha.isStrictlyPositive
  rw [IsStrictlyPositive.iff_of_unital] at h ⊢
  exact ⟨map_nonneg toCSM h.1, h.2.map toCSM⟩

theorem toCSM_matLog {a : Matrix n n ℂ} (ha : a.IsHermitian) :
    toCSM (matLog a) = CFC.log (toCSM a) := toCSM_cfc Real.log ha

/-- **Operator monotonicity of the matrix logarithm**: `0 < a ≤ b ⟹ log a ≤ log b`. -/
theorem matLog_le_matLog {a b : Matrix n n ℂ} (ha : a.PosDef) (hab : a ≤ b) :
    matLog a ≤ matLog b := by
  have hb : b.PosDef := by
    have hd : (b - a).PosSemidef := Matrix.le_iff.mp hab
    simpa using ha.add_posSemidef hd
  rw [← toCSM_le_iff, toCSM_matLog ha.isHermitian, toCSM_matLog hb.isHermitian]
  have := toCSM_isStrictlyPositive ha
  exact CFC.log_le_log (toCSM_le_iff.mpr hab)

theorem commute_matLog {a b : Matrix n n ℂ} (hab : Commute a b) :
    Commute (matLog a) (matLog b) := by
  unfold matLog
  exact ((hab.symm.cfc_real Real.log).symm).cfc_real Real.log

/-- **The commuting case of Golden–Thompson, as an identity**: for commuting positive definite
`a, b`, `exp (log a + log b) = a b`. -/
theorem cfc_exp_matLog_add_of_commute {a b : Matrix n n ℂ} (ha : a.PosDef) (hb : b.PosDef)
    (hab : Commute a b) : cfc Real.exp (matLog a + matLog b) = a * b := by
  apply EquivLike.injective (toCSM (n := n))
  have hsum : (matLog a + matLog b).IsHermitian :=
    (matLog_isHermitian a).add (matLog_isHermitian b)
  have hc' : Commute (CFC.log (toCSM a)) (CFC.log (toCSM b)) := by
    rw [← toCSM_matLog ha.isHermitian, ← toCSM_matLog hb.isHermitian]
    exact (commute_matLog hab).map toCSM
  have hsa : IsSelfAdjoint (CFC.log (toCSM a) + CFC.log (toCSM b)) := by
    rw [← toCSM_matLog ha.isHermitian, ← toCSM_matLog hb.isHermitian, ← map_add]
    exact hsum.isSelfAdjoint.map toCSM
  have hpa := toCSM_isStrictlyPositive ha
  have hpb := toCSM_isStrictlyPositive hb
  rw [toCSM_cfc Real.exp hsum, map_add, toCSM_matLog ha.isHermitian, toCSM_matLog hb.isHermitian,
    map_mul]
  letI : NormedAlgebra ℚ (CStarMatrix n n ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (CStarMatrix n n ℂ)
  refine (CFC.real_exp_eq_normedSpace_exp hsa).trans ?_
  rw [NormedSpace.exp_add_of_commute hc', CFC.exp_log (toCSM a), CFC.exp_log (toCSM b)]

end Bridge

/-! ## §2 Trace monotonicity of `exp`, from Klein -/

section TraceMono

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `0 ≤ Re Tr(P M)` for positive semidefinite `P, M`: split the eigenvalue diagonal of `P` as `S·S` and
cycle the trace. -/
theorem trace_mul_re_nonneg {P M : Matrix n n ℂ} (hP : P.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (P * M).trace.re := by
  set U := (hP.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hU
  set S : Matrix n n ℂ :=
    diagonal (fun i => ((Real.sqrt (hP.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hS
  have hSS : S * S = diagonal (fun i => ((hP.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hS, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  have hSh : Sᴴ = S := by
    rw [hS, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hPdec : P = U * (S * S) * star U := by
    rw [hSS]
    conv_lhs => rw [hP.isHermitian.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def, hU]
  have hN : (S * (star U * M * U) * Sᴴ).PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    have := hM.mul_mul_conjTranspose_same (star U)
    simpa [star_eq_conjTranspose] using this
  have htr : (P * M).trace = (S * (star U * M * U) * Sᴴ).trace := by
    rw [hSh, hPdec]
    calc (U * (S * S) * star U * M).trace
        = (U * ((S * S) * star U * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * S) * star U * M * U).trace := Matrix.trace_mul_comm _ _
      _ = (S * (S * (star U * M * U))).trace := by simp only [Matrix.mul_assoc]
      _ = (S * (star U * M * U) * S).trace := by
          rw [Matrix.trace_mul_comm]
    -- (the last step cycles the leading `S` to the back)
  rw [htr]
  exact (Complex.nonneg_iff.mp hN.trace_nonneg).1

/-- `Tr (cfc f H)` is the real number `∑ f(λᵢ)`. -/
theorem trace_cfc_eq_ofReal {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = (((cfc f H).trace.re : ℝ) : ℂ) := by
  rw [trace_cfc hH f]
  simp

/-- **`exp` is trace-monotone**: `H ≤ K ⟹ Tr exp H ≤ Tr exp K`. From Klein's inequality between the
two Gibbs states at `β = −1` (`umegaki_gibbs_nonneg`, `matLog_gibbs`). -/
theorem trace_cfc_exp_mono {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hHK : H ≤ K) : (cfc Real.exp H).trace.re ≤ (cfc Real.exp K).trace.re := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  have key := umegaki_gibbs_nonneg hH hK (-1) (-1)
  rw [umegaki, matLog_gibbs hH (-1), matLog_gibbs hK (-1)] at key
  have htr : (gibbs hH (-1)).trace = 1 := gibbs_trace_one hH (-1)
  have hpsd : 0 ≤ (gibbs hH (-1) * (K - H)).trace.re :=
    trace_mul_re_nonneg (gibbs_posDef hH (-1)).posSemidef (Matrix.le_iff.mp hHK)
  have hexp : (gibbs hH (-1) * ((-(-1 : ℝ)) • H - Real.log (Z hH (-1)) • (1 : Matrix n n ℂ)
      - ((-(-1 : ℝ)) • K - Real.log (Z hK (-1)) • (1 : Matrix n n ℂ)))).trace.re
      = -(gibbs hH (-1) * (K - H)).trace.re + (Real.log (Z hK (-1)) - Real.log (Z hH (-1))) := by
    set γ := gibbs hH (-1) with hγ
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, Matrix.mul_one, trace_sub, trace_sub, trace_sub,
      show ((-(-1 : ℝ)) • (γ * H)).trace = (-(-1 : ℝ)) • (γ * H).trace from Matrix.trace_smul _ _,
      show ((-(-1 : ℝ)) • (γ * K)).trace = (-(-1 : ℝ)) • (γ * K).trace from Matrix.trace_smul _ _,
      show ((Real.log (Z hH (-1))) • γ).trace = (Real.log (Z hH (-1))) • γ.trace from
        Matrix.trace_smul _ _,
      show ((Real.log (Z hK (-1))) • γ).trace = (Real.log (Z hK (-1))) • γ.trace from
        Matrix.trace_smul _ _,
      htr, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
      Matrix.mul_sub, trace_sub]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      neg_neg, zero_mul, sub_zero, mul_one, one_mul]
    ring
  rw [hexp] at key
  have hlog : Real.log (Z hH (-1)) ≤ Real.log (Z hK (-1)) := by linarith
  have hZ : Z hH (-1) ≤ Z hK (-1) :=
    (Real.log_le_log_iff (Z_pos hH (-1)) (Z_pos hK (-1))).mp hlog
  have eH : (cfc Real.exp H).trace.re = Z hH (-1) := by
    rw [trace_cfc hH Real.exp, Z, Complex.re_sum]
    simp only [Complex.ofReal_re, neg_neg, one_mul]
  have eK : (cfc Real.exp K).trace.re = Z hK (-1) := by
    rw [trace_cfc hK Real.exp, Z, Complex.re_sum]
    simp only [Complex.ofReal_re, neg_neg, one_mul]
  rw [eH, eK]
  exact hZ

end TraceMono

/-! ## §3 Spectral pinching in an explicit eigenbasis

For a real vector `β` (the eigenvalues), `levelProj β c` is the diagonal indicator of `{i | β i = c}`
and `pinch β Y = ∑_c P_c Y P_c` keeps exactly the blocks where `β i = β j`. Everything is stated in
the eigenbasis; §4 conjugates by the eigenvector unitary. -/

section Pinching

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- The diagonal indicator of the level set `{i | β i = c}`. -/
noncomputable def levelProj (β : p → ℝ) (c : ℝ) : Matrix p p ℂ :=
  diagonal (fun i => if β i = c then (1 : ℂ) else 0)

/-- The values taken by `β`: the distinct eigenvalues. -/
noncomputable def levels (β : p → ℝ) : Finset ℝ := Finset.univ.image β

/-- **Spectral pinching** relative to `diag β`. -/
noncomputable def pinch (β : p → ℝ) (Y : Matrix p p ℂ) : Matrix p p ℂ :=
  ∑ c ∈ levels β, levelProj β c * Y * levelProj β c

theorem levelProj_mul_self (β : p → ℝ) (c : ℝ) :
    levelProj β c * levelProj β c = levelProj β c := by
  rw [levelProj, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : β i = c
  · simp [h]
  · simp [h]

omit [Fintype p] in
theorem levelProj_conjTranspose (β : p → ℝ) (c : ℝ) : (levelProj β c)ᴴ = levelProj β c := by
  rw [levelProj, diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : β i = c
  · simp [h]
  · simp [h]

theorem sum_levelProj (β : p → ℝ) : ∑ c ∈ levels β, levelProj β c = 1 := by
  ext i j
  simp only [Matrix.sum_apply, levelProj, diagonal_apply, one_apply]
  by_cases h : i = j
  · subst h
    simp [levels, Finset.sum_ite_eq]
  · simp [h]

theorem sum_smul_levelProj (β : p → ℝ) :
    ∑ c ∈ levels β, (c : ℂ) • levelProj β c = diagonal (fun i => (β i : ℂ)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, levelProj, diagonal_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single (β i)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · intro hnot
      exact absurd (Finset.mem_image_of_mem β (Finset.mem_univ i)) hnot
  · simp [h]

theorem diag_mul_levelProj (β : p → ℝ) (c : ℝ) :
    diagonal (fun i => (β i : ℂ)) * levelProj β c = (c : ℂ) • levelProj β c := by
  rw [levelProj, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  by_cases h : β i = c
  · simp [h]
  · simp [h]

theorem levelProj_mul_diag (β : p → ℝ) (c : ℝ) :
    levelProj β c * diagonal (fun i => (β i : ℂ)) = (c : ℂ) • levelProj β c := by
  rw [levelProj, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  by_cases h : β i = c
  · simp [h]
  · simp [h]

theorem pinch_mul_diag (β : p → ℝ) (Y : Matrix p p ℂ) :
    pinch β Y * diagonal (fun i => (β i : ℂ))
      = ∑ c ∈ levels β, (c : ℂ) • (levelProj β c * Y * levelProj β c) := by
  rw [pinch, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc (levelProj β c * Y), levelProj_mul_diag, Matrix.mul_smul]

theorem diag_mul_pinch (β : p → ℝ) (Y : Matrix p p ℂ) :
    diagonal (fun i => (β i : ℂ)) * pinch β Y
      = ∑ c ∈ levels β, (c : ℂ) • (levelProj β c * Y * levelProj β c) := by
  rw [pinch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diag_mul_levelProj, Matrix.smul_mul,
    Matrix.smul_mul]

/-- The pinched matrix commutes with `diag β`. -/
theorem pinch_commute (β : p → ℝ) (Y : Matrix p p ℂ) :
    Commute (pinch β Y) (diagonal (fun i => (β i : ℂ))) := by
  rw [Commute, SemiconjBy, pinch_mul_diag, diag_mul_pinch]

/-- Pinching does not change `Tr (· diag β)`. -/
theorem trace_pinch_mul_diag (β : p → ℝ) (Y : Matrix p p ℂ) :
    (pinch β Y * diagonal (fun i => (β i : ℂ))).trace = (Y * diagonal (fun i => (β i : ℂ))).trace := by
  have hc : ∀ c, (levelProj β c * Y * levelProj β c).trace = (Y * levelProj β c).trace := by
    intro c
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, levelProj_mul_self, Matrix.trace_mul_comm]
  rw [pinch_mul_diag, trace_sum, ← sum_smul_levelProj β, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [trace_smul, hc, Matrix.mul_smul, trace_smul]

/-- The algebraic identity behind the pinching inequality:
`∑_{c,c'} (P_c − P_c') Y (P_c − P_c') = 2 (k · pinch Y − Y)`, `k` the number of levels. -/
theorem sum_sub_levelProj (β : p → ℝ) (Y : Matrix p p ℂ) :
    ∑ c ∈ levels β, ∑ c' ∈ levels β,
        (levelProj β c - levelProj β c') * Y * (levelProj β c - levelProj β c')
      = (2 : ℂ) • (((levels β).card : ℂ) • pinch β Y - Y) := by
  set L := levels β
  set P := levelProj β
  have e : ∀ c c', (P c - P c') * Y * (P c - P c')
      = P c * Y * P c - P c * Y * P c' - P c' * Y * P c + P c' * Y * P c' := by
    intro c c'
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hsum1 : ∑ c ∈ L, ∑ c' ∈ L, P c * Y * P c' = Y := by
    simp_rw [← Finset.mul_sum]
    rw [sum_levelProj, ← Finset.sum_mul, ← Finset.sum_mul, sum_levelProj, Matrix.one_mul,
      Matrix.mul_one]
  have hsum2 : ∑ c ∈ L, ∑ c' ∈ L, P c' * Y * P c = Y := by
    rw [Finset.sum_comm]
    exact hsum1
  have hconst1 : ∑ c ∈ L, ∑ _c' ∈ L, P c * Y * P c = (L.card : ℂ) • pinch β Y := by
    simp_rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [pinch, Finset.smul_sum]
  have hconst2 : ∑ _c ∈ L, ∑ c' ∈ L, P c' * Y * P c' = (L.card : ℂ) • pinch β Y := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hconst1, hconst2, hsum1, hsum2]
  module

/-- **The pinching inequality** `Y ≤ k · pinch Y` for `Y ⪰ 0`, with `k` the number of levels. -/
theorem le_pinch (β : p → ℝ) {Y : Matrix p p ℂ} (hY : Y.PosSemidef) :
    Y ≤ ((levels β).card : ℂ) • pinch β Y := by
  rw [Matrix.le_iff]
  have hterm : ∀ c c', ((levelProj β c - levelProj β c') * Y
      * (levelProj β c - levelProj β c')).PosSemidef := by
    intro c c'
    have := hY.mul_mul_conjTranspose_same (levelProj β c - levelProj β c')
    rwa [conjTranspose_sub, levelProj_conjTranspose, levelProj_conjTranspose] at this
  have hsum : (∑ c ∈ levels β, ∑ c' ∈ levels β,
      (levelProj β c - levelProj β c') * Y * (levelProj β c - levelProj β c')).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix p p ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) PosSemidef.zero fun c _ => ?_
    exact Finset.sum_induction _ (fun M : Matrix p p ℂ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) PosSemidef.zero fun c' _ => hterm c c'
  rw [sum_sub_levelProj] at hsum
  have h2 : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    rw [Complex.nonneg_iff]
    norm_num
  have := hsum.smul h2
  rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this

end Pinching

/-! ## §4 The pinched inequality: Golden–Thompson up to the number of levels

For `B = W diag(β) W*` (any unitary `W`, any positive `β`):
`Tr exp(log A + log B) ≤ k · Tr(A B)`, `k = #levels β`. These are equations (11)–(13) of
Sutter–Berta–Tomamichel at one tensor power. -/

section Pinched

variable {p : Type*} [Fintype p] [DecidableEq p]

theorem mulVec_injective_of_star_mul {U : Matrix p p ℂ} (h : star U * U = 1) :
    Function.Injective U.mulVec := by
  intro x y hxy
  have := congrArg (star U).mulVec hxy
  simpa [mulVec_mulVec, h] using this

/-- Unitary conjugation preserves positive definiteness. -/
theorem posDef_conj_unitary (W : unitary (Matrix p p ℂ)) {M : Matrix p p ℂ} (hM : M.PosDef) :
    ((W : Matrix p p ℂ) * M * star (W : Matrix p p ℂ)).PosDef := by
  have hinj : Function.Injective (star (W : Matrix p p ℂ)).mulVec :=
    mulVec_injective_of_star_mul (by rw [star_star]; exact Unitary.mul_star_self_of_mem W.2)
  have := hM.conjTranspose_mul_mul_same hinj
  simpa [star_eq_conjTranspose] using this

set_option maxHeartbeats 1600000 in
/-- **Golden–Thompson up to the pinching constant.** -/
theorem trace_exp_le_card_levels_mul [Nonempty p] {A : Matrix p p ℂ} (hA : A.PosDef)
    (W : unitary (Matrix p p ℂ)) (β : p → ℝ) (hβ : ∀ i, 0 < β i) :
    (cfc Real.exp (matLog A + matLog ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
        * star (W : Matrix p p ℂ)))).trace.re
      ≤ ((levels β).card : ℝ) * (A * ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
        * star (W : Matrix p p ℂ))).trace.re := by
  set Wm : Matrix p p ℂ := (W : Matrix p p ℂ) with hWm
  set D : Matrix p p ℂ := diagonal (fun i => (β i : ℂ)) with hD
  set B := Wm * D * star Wm with hBdef
  have hWW : star Wm * Wm = 1 := Unitary.star_mul_self_of_mem W.2
  have hWW' : Wm * star Wm = 1 := Unitary.mul_star_self_of_mem W.2
  have hDpd : D.PosDef := posDef_diagonal_iff.mpr fun i => by
    simpa using hβ i
  have hB : B.PosDef := posDef_conj_unitary W hDpd
  set Y := star Wm * A * Wm with hY
  have hYpsd : Y.PosSemidef := by
    have := hA.posSemidef.mul_mul_conjTranspose_same (star Wm)
    rw [hY]; simpa [star_eq_conjTranspose] using this
  set k : ℂ := ((levels β).card : ℂ) with hk
  set X := Wm * pinch β Y * star Wm with hX
  have hAeq : A = Wm * Y * star Wm := by
    rw [hY]
    calc A = (Wm * star Wm) * A * (Wm * star Wm) := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
      _ = Wm * (star Wm * A * Wm) * star Wm := by simp only [Matrix.mul_assoc]
  have h1 : Y ≤ k • pinch β Y := le_pinch β hYpsd
  have h2 : A ≤ k • X := by
    rw [Matrix.le_iff] at h1 ⊢
    have := h1.mul_mul_conjTranspose_same Wm
    have hconj : Wm * (k • pinch β Y - Y) * Wmᴴ = k • X - A := by
      rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, hX, ← hAeq]
    rwa [hconj] at this
  have hkX : (k • X).PosDef := by
    have heq : k • X = A + (k • X - A) := by abel
    rw [heq]
    exact hA.add_posSemidef (Matrix.le_iff.mp h2)
  have h3 : matLog A ≤ matLog (k • X) := matLog_le_matLog hA h2
  have h4 : matLog A + matLog B ≤ matLog (k • X) + matLog B := add_le_add h3 le_rfl
  have hXB : X * B = Wm * (pinch β Y * D) * star Wm := by
    simp only [hX, hBdef, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Wm) Wm, hWW, Matrix.one_mul]
  have hBX : B * X = Wm * (D * pinch β Y) * star Wm := by
    simp only [hX, hBdef, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Wm) Wm, hWW, Matrix.one_mul]
  have hcomm : Commute (k • X) B := by
    have hXBc : Commute X B := by
      rw [Commute, SemiconjBy, hXB, hBX, (pinch_commute β Y).eq]
    exact hXBc.smul_left k
  have hH1 : (matLog A + matLog B).IsHermitian :=
    (matLog_isHermitian _).add (matLog_isHermitian _)
  have hH2 : (matLog (k • X) + matLog B).IsHermitian :=
    (matLog_isHermitian _).add (matLog_isHermitian _)
  have h5 := trace_cfc_exp_mono hH1 hH2 h4
  rw [cfc_exp_matLog_add_of_commute hkX hB hcomm] at h5
  have h6 : (k • X * B).trace = k * (A * B).trace := by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
    congr 1
    calc (X * B).trace = (Wm * (pinch β Y * D) * star Wm).trace := by rw [hXB]
      _ = (star Wm * (Wm * (pinch β Y * D))).trace := Matrix.trace_mul_comm _ _
      _ = (pinch β Y * D).trace := by rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
      _ = (Y * D).trace := trace_pinch_mul_diag β Y
      _ = (star Wm * (A * Wm * D)).trace := by rw [hY]; simp only [Matrix.mul_assoc]
      _ = (A * Wm * D * star Wm).trace := Matrix.trace_mul_comm _ _
      _ = (A * B).trace := by rw [hBdef]; simp only [Matrix.mul_assoc]
  rw [h6] at h5
  have hre : (k * (A * B).trace).re = ((levels β).card : ℝ) * (A * B).trace.re := by
    simp [hk, Complex.mul_re]
  linarith [hre]

end Pinched

/-! ## §5 Tensor powers

The induction carries, for `A^{⊗(m+1)}` and `B^{⊗(m+1)} = W diag(β) W*`, the two traces as `(m+1)`-th
powers and each eigenvalue `β x` as a monomial `∏ⱼ bⱼ^{cⱼ}` in the eigenvalues `b` of `B`, with
exponents `≤ m+1`. The exponent vectors are what bound the number of levels polynomially. -/

section Tensor

/-- The spectral theorem in the `star (U : Matrix)` spelling used throughout this file. -/
theorem eq_conj_diagonal_eigen {p : Type*} [Fintype p] [DecidableEq p] {X : Matrix p p ℂ}
    (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix p p ℂ)
      * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))
      * star (hX.eigenvectorUnitary : Matrix p p ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, Function.comp_def, mul_assoc]

/-- A Hermitian matrix in its eigenbasis, for any function: `cfc f X = U · diag(f ∘ λ) · U*`. -/
theorem cfc_eq_conj_diagonal {p : Type*} [Fintype p] [DecidableEq p] {X : Matrix p p ℂ}
    (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = (hX.eigenvectorUnitary : Matrix p p ℂ)
      * diagonal (fun i => ((f (hX.eigenvalues i) : ℝ) : ℂ))
      * star (hX.eigenvectorUnitary : Matrix p p ℂ) := by
  conv_lhs => rw [eq_conj_diagonal_eigen hX]
  exact cfc_of_conj_diagonal _ f _

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A Kronecker product of eigen-decompositions is an eigen-decomposition (any unitaries). -/
theorem conj_diagonal_kronecker (W : unitary (Matrix m m ℂ)) (U : unitary (Matrix n n ℂ))
    (β : m → ℝ) (b : n → ℝ) :
    ((W : Matrix m m ℂ) * diagonal (fun i => (β i : ℂ)) * star (W : Matrix m m ℂ))
      ⊗ₖ ((U : Matrix n n ℂ) * diagonal (fun j => (b j : ℂ)) * star (U : Matrix n n ℂ))
      = (kronUnitary W U : Matrix (m × n) (m × n) ℂ)
        * diagonal (fun ij : m × n => ((β ij.1 * b ij.2 : ℝ) : ℂ))
        * star (kronUnitary W U : Matrix (m × n) (m × n) ℂ) := by
  simp only [kronUnitary_coe, star_kronecker]
  rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
  congr 2
  funext ij
  simp [Complex.ofReal_mul]

/-- `exp` of a Kronecker sum, in explicit eigenbases. -/
theorem cfc_exp_conj_kronecker_sum (U : unitary (Matrix m m ℂ)) (V : unitary (Matrix n n ℂ))
    (x : m → ℝ) (y : n → ℝ) :
    cfc Real.exp (((U : Matrix m m ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix m m ℂ))
        ⊗ₖ (1 : Matrix n n ℂ)
      + (1 : Matrix m m ℂ)
        ⊗ₖ ((V : Matrix n n ℂ) * diagonal (fun j => (y j : ℂ)) * star (V : Matrix n n ℂ)))
      = ((U : Matrix m m ℂ) * diagonal (fun i => ((Real.exp (x i) : ℝ) : ℂ))
          * star (U : Matrix m m ℂ))
        ⊗ₖ ((V : Matrix n n ℂ) * diagonal (fun j => ((Real.exp (y j) : ℝ) : ℂ))
          * star (V : Matrix n n ℂ)) := by
  have e1 : ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))
      * (diagonal (fun i => (x i : ℂ)) ⊗ₖ (1 : Matrix n n ℂ))
      * (star (U : Matrix m m ℂ) ⊗ₖ star (V : Matrix n n ℂ))
      = ((U : Matrix m m ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix m m ℂ))
        ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Unitary.mul_star_self_of_mem V.2]
  have e2 : ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))
      * ((1 : Matrix m m ℂ) ⊗ₖ diagonal (fun j => (y j : ℂ)))
      * (star (U : Matrix m m ℂ) ⊗ₖ star (V : Matrix n n ℂ))
      = (1 : Matrix m m ℂ)
        ⊗ₖ ((V : Matrix n n ℂ) * diagonal (fun j => (y j : ℂ)) * star (V : Matrix n n ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Unitary.mul_star_self_of_mem U.2]
  have hdiag : diagonal (fun ij : m × n => (((x ij.1 + y ij.2 : ℝ)) : ℂ))
      = diagonal (fun i => (x i : ℂ)) ⊗ₖ (1 : Matrix n n ℂ)
        + (1 : Matrix m m ℂ) ⊗ₖ diagonal (fun j => (y j : ℂ)) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_one, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal, diagonal_add]
    congr 1
    funext ij
    push_cast
    ring
  have hsum : ((U : Matrix m m ℂ) * diagonal (fun i => (x i : ℂ)) * star (U : Matrix m m ℂ))
        ⊗ₖ (1 : Matrix n n ℂ)
      + (1 : Matrix m m ℂ)
        ⊗ₖ ((V : Matrix n n ℂ) * diagonal (fun j => (y j : ℂ)) * star (V : Matrix n n ℂ))
      = (kronUnitary U V : Matrix (m × n) (m × n) ℂ)
        * diagonal (fun ij : m × n => (((x ij.1 + y ij.2 : ℝ)) : ℂ))
        * star (kronUnitary U V : Matrix (m × n) (m × n) ℂ) := by
    rw [hdiag, kronUnitary_coe, star_kronecker, Matrix.mul_add, Matrix.add_mul, e1, e2]
  rw [hsum, cfc_of_conj_diagonal, kronUnitary_coe, star_kronecker, mul_kronecker_mul,
    mul_kronecker_mul, diagonal_kronecker_diagonal]
  congr 2
  funext ij
  push_cast
  simp only [Complex.exp_add]

/-- `exp` of a Kronecker sum: `exp (X ⊗ 1 + 1 ⊗ Y) = exp X ⊗ exp Y` for Hermitian `X, Y`. -/
theorem cfc_exp_kronecker_sum {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    cfc Real.exp (X ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ Y)
      = cfc Real.exp X ⊗ₖ cfc Real.exp Y := by
  conv_lhs => rw [eq_conj_diagonal_eigen hX, eq_conj_diagonal_eigen hY]
  rw [cfc_exp_conj_kronecker_sum, cfc_eq_conj_diagonal hX, cfc_eq_conj_diagonal hY]

end Tensor

section TensorPower

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- `Re Tr (exp X ⊗ exp Y) = Re Tr exp X · Re Tr exp Y` (both traces are real). -/
theorem re_trace_cfc_exp_kronecker {p : Type*} [Fintype p] [DecidableEq p] {X : Matrix p p ℂ}
    {Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (cfc Real.exp X ⊗ₖ cfc Real.exp Y).trace.re
      = (cfc Real.exp X).trace.re * (cfc Real.exp Y).trace.re := by
  rw [trace_kronecker, trace_cfc_eq_ofReal hX, trace_cfc_eq_ofReal hY]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

omit [DecidableEq n] in
/-- `Re Tr ((A'B') ⊗ (AB)) = Re Tr(A'B') · Re Tr(AB)` for Hermitian factors. -/
theorem re_trace_mul_kronecker {p : Type*} [Fintype p] [DecidableEq p] {A' B' : Matrix p p ℂ}
    {A B : Matrix n n ℂ} (hA' : A'.IsHermitian) (hB' : B'.IsHermitian) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ((A' * B') ⊗ₖ (A * B)).trace.re = (A' * B').trace.re * (A * B).trace.re := by
  rw [trace_kronecker, trace_mul_eq_ofReal hA' hB', trace_mul_eq_ofReal hA hB]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **The tensor-power data.** For each `m`, `A^{⊗(m+1)}` and `B^{⊗(m+1)} = W diag(β) W*` exist with
both traces raised to the `(m+1)`-th power and every `β x` a monomial in the eigenvalues of `B` with
exponents `≤ m+1`. -/
theorem tensorPower_data [Nonempty n] {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (m : ℕ) :
    ∃ (p : Type u) (_ : Fintype p) (_ : DecidableEq p) (_ : Nonempty p)
      (A' : Matrix p p ℂ) (W : unitary (Matrix p p ℂ)) (β : p → ℝ),
      A'.PosDef ∧ (∀ i, 0 < β i) ∧
      (∀ i, ∃ c : n → ℕ, (∀ j, c j ≤ m + 1) ∧
        β i = ∏ j, (hB.isHermitian.eigenvalues j) ^ (c j)) ∧
      (cfc Real.exp (matLog A' + matLog ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
          * star (W : Matrix p p ℂ)))).trace.re
        = ((cfc Real.exp (matLog A + matLog B)).trace.re) ^ (m + 1) ∧
      (A' * ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
          * star (W : Matrix p p ℂ))).trace.re
        = ((A * B).trace.re) ^ (m + 1) := by
  have hBs : (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
      * diagonal (fun j => ((hB.isHermitian.eigenvalues j : ℝ) : ℂ))
      * star (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = B :=
    (eq_conj_diagonal_eigen hB.isHermitian).symm
  induction m with
  | zero =>
    refine ⟨n, inferInstance, inferInstance, inferInstance, A, hB.isHermitian.eigenvectorUnitary,
      hB.isHermitian.eigenvalues, hA, hB.eigenvalues_pos,
      fun i => ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> omega, ?_⟩,
      ?_, ?_⟩
    · rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [hBs, pow_one]
    · rw [hBs, pow_one]
  | succ m ih =>
    obtain ⟨p, _, _, _, A', W, β, hA', hβ, hcnt, hg, ht⟩ := ih
    set U := hB.isHermitian.eigenvectorUnitary with hU
    set b := hB.isHermitian.eigenvalues with hb
    set B' := (W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ)) * star (W : Matrix p p ℂ)
      with hB'def
    have hB' : B'.PosDef := posDef_conj_unitary W (posDef_diagonal_iff.mpr fun i => by
      simpa using hβ i)
    have hkron : (kronUnitary W U : Matrix (p × n) (p × n) ℂ)
        * diagonal (fun ij : p × n => ((β ij.1 * b ij.2 : ℝ) : ℂ))
        * star (kronUnitary W U : Matrix (p × n) (p × n) ℂ) = B' ⊗ₖ B := by
      rw [← conj_diagonal_kronecker, hBs]
    refine ⟨p × n, inferInstance, inferInstance, inferInstance, A' ⊗ₖ A, kronUnitary W U,
      fun ij => β ij.1 * b ij.2, hA'.kronecker hA, fun ij => mul_pos (hβ ij.1)
      (hB.eigenvalues_pos ij.2), ?_, ?_, ?_⟩
    · -- exponent vectors
      rintro ⟨x, j₀⟩
      obtain ⟨c, hc, hβx⟩ := hcnt x
      refine ⟨fun j => c j + if j = j₀ then 1 else 0, fun j => ?_, ?_⟩
      · have := hc j
        dsimp only
        split_ifs <;> omega
      · simp only [pow_add, Finset.prod_mul_distrib, ← hβx]
        congr 1
        rw [Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd (Finset.mem_univ j₀) h
    · -- the exponential trace multiplies
      have hH1 : (matLog A' + matLog B').IsHermitian :=
        (matLog_isHermitian _).add (matLog_isHermitian _)
      have hH2 : (matLog A + matLog B).IsHermitian :=
        (matLog_isHermitian _).add (matLog_isHermitian _)
      have hsplit : matLog A' ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix p p ℂ) ⊗ₖ matLog A
          + (matLog B' ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix p p ℂ) ⊗ₖ matLog B)
          = (matLog A' + matLog B') ⊗ₖ (1 : Matrix n n ℂ)
            + (1 : Matrix p p ℂ) ⊗ₖ (matLog A + matLog B) := by
        rw [add_kronecker, kronecker_add]
        abel
      rw [hkron, matLog_kronecker hA' hA, matLog_kronecker hB' hB, hsplit,
        cfc_exp_kronecker_sum hH1 hH2, re_trace_cfc_exp_kronecker hH1 hH2, hg]
      ring
    · -- the product trace multiplies
      rw [hkron, ← mul_kronecker_mul,
        re_trace_mul_kronecker hA'.isHermitian hB'.isHermitian hA.isHermitian hB.isHermitian,
        ht]
      ring

/-- The number of levels of `B^{⊗(m+1)}` is at most `(m+2)^d`: every level is a monomial with
exponents in `{0, …, m+1}`. -/
theorem card_levels_le {p : Type*} [Fintype p] [DecidableEq p] (β : p → ℝ) (b : n → ℝ) (m : ℕ)
    (hcnt : ∀ i, ∃ c : n → ℕ, (∀ j, c j ≤ m + 1) ∧ β i = ∏ j, (b j) ^ (c j)) :
    ((levels β).card : ℝ) ≤ ((m : ℝ) + 2) ^ Fintype.card n := by
  have hsub : levels β ⊆ (Finset.univ : Finset (n → Fin (m + 2))).image
      (fun c => ∏ j, (b j) ^ ((c j : ℕ))) := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hc, hβi⟩ := hcnt i
    refine Finset.mem_image.mpr ⟨fun j => ⟨c j, by have := hc j; omega⟩, Finset.mem_univ _, ?_⟩
    rw [hβi]
  have hcard : (levels β).card ≤ (m + 2) ^ Fintype.card n := by
    calc (levels β).card
        ≤ ((Finset.univ : Finset (n → Fin (m + 2))).image
            (fun c => ∏ j, (b j) ^ ((c j : ℕ)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (n → Fin (m + 2))).card := Finset.card_image_le
      _ = (m + 2) ^ Fintype.card n := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast hcard

end TensorPower

/-! ## §6 The limit, and Golden–Thompson -/

/-- If `x^{m+1} ≤ (m+2)^d · y^{m+1}` for every `m`, then `x ≤ y` (polynomial loses to exponential). -/
theorem le_of_forall_pow_le_poly_mul_pow {x y : ℝ} (hy : 0 ≤ y) (d : ℕ)
    (h : ∀ m : ℕ, x ^ (m + 1) ≤ ((m : ℝ) + 2) ^ d * y ^ (m + 1)) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  rcases hy.eq_or_lt with hy0 | hypos
  · have := h 0
    rw [← hy0] at this
    simp at this
    linarith
  · set r := x / y with hr
    have hr1 : 1 < r := (one_lt_div hypos).mpr hxy
    have hrpos : 0 < r := by linarith
    have hT := tendsto_pow_const_div_const_pow_of_one_lt d hr1
    obtain ⟨N₀, hN₀⟩ := (hT.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / r))).exists_forall_of_atTop
    have hN := hN₀ (N₀ + 2) (by omega)
    have hm := h N₀
    have hrm : r ^ (N₀ + 1) ≤ ((N₀ : ℝ) + 2) ^ d := by
      rw [hr, div_pow, div_le_iff₀ (pow_pos hypos _)]
      exact hm
    push_cast at hN
    rw [div_lt_div_iff₀ (pow_pos hrpos _) hrpos, pow_succ r (N₀ + 1)] at hN
    nlinarith [pow_pos hrpos (N₀ + 1)]

section Main

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- **Golden–Thompson, positive definite form**: `Tr exp(log A + log B) ≤ Tr(A B)`. -/
theorem golden_thompson_posDef {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (cfc Real.exp (matLog A + matLog B)).trace.re ≤ (A * B).trace.re := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  have hy : 0 ≤ (A * B).trace.re := trace_mul_re_nonneg hA.posSemidef hB.posSemidef
  refine le_of_forall_pow_le_poly_mul_pow hy (Fintype.card n) fun m => ?_
  obtain ⟨p, _, _, _, A', W, β, hA', hβ, hcnt, hg, ht⟩ := tensorPower_data hA hB m
  rw [← hg, ← ht]
  have hcard := card_levels_le β hB.isHermitian.eigenvalues m hcnt
  have ht0 : 0 ≤ (A' * ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
      * star (W : Matrix p p ℂ))).trace.re := by
    rw [ht]
    exact pow_nonneg hy _
  calc _ ≤ ((levels β).card : ℝ) * (A' * ((W : Matrix p p ℂ) * diagonal (fun i => (β i : ℂ))
          * star (W : Matrix p p ℂ))).trace.re := trace_exp_le_card_levels_mul hA' W β hβ
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard ht0

/-- `exp` of a Hermitian matrix is positive definite. -/
theorem posDef_cfc_exp {H : Matrix n n ℂ} (hH : H.IsHermitian) : (cfc Real.exp H).PosDef := by
  rw [cfc_eq_conj_diagonal hH]
  exact posDef_conj_unitary _ (posDef_diagonal_iff.mpr fun i =>
    Complex.zero_lt_real.mpr (Real.exp_pos _))

/-- `log (exp H) = H` for Hermitian `H`. -/
theorem matLog_cfc_exp {H : Matrix n n ℂ} (hH : H.IsHermitian) : matLog (cfc Real.exp H) = H := by
  show cfc Real.log (cfc Real.exp H) = H
  rw [cfc_eq_conj_diagonal hH Real.exp, cfc_of_conj_diagonal]
  conv_rhs => rw [eq_conj_diagonal_eigen hH]
  simp only [Real.log_exp]

/-- **The Golden–Thompson inequality**: for Hermitian `H, K`,
`Tr exp(H + K) ≤ Tr(exp H · exp K)`. -/
theorem golden_thompson {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (cfc Real.exp (H + K)).trace.re ≤ (cfc Real.exp H * cfc Real.exp K).trace.re := by
  have := golden_thompson_posDef (posDef_cfc_exp hH) (posDef_cfc_exp hK)
  rwa [matLog_cfc_exp hH, matLog_cfc_exp hK] at this

end Main

end SpectralArithmetic.FiniteDim
