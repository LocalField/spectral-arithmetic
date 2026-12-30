import SpectralArithmetic.WindowCertificate
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field

/-! # Certified positive semidefiniteness from interval enclosures

Certifies that **every** real symmetric matrix enclosed entrywise by a `QInterval` matrix is positive
semidefinite, from a condition on rational numbers that can be checked by computation.

**Criterion: row diagonal dominance with nonnegative diagonal.** It is *sufficient, not necessary*. It is checked
on the enclosures themselves, so the widths of the intervals are accounted for.

`posSemidef_of_rowDiagDominant` is linear algebra over `ℝ`. The interval layer (`absMax`, `IsDiagDominant`,
`check_sound`) supplies the certified rational bounds. -/

namespace SpectralArithmetic.Window

open Matrix Finset

/-! ## The real-analysis core: diagonal dominance ⇒ PSD -/

/-- Per-pair bound: `A i j · xᵢ · xⱼ + ½|A i j|(xᵢ² + xⱼ²) ≥ 0`
    (from `|A i j|(|xᵢ| − |xⱼ|)² ≥ 0`). -/
private theorem pair_bound (a xi xj : ℝ) :
    0 ≤ a * xi * xj + |a| * (xi ^ 2 + xj ^ 2) / 2 := by
  have h1 : xi ^ 2 = |xi| ^ 2 := (sq_abs xi).symm
  have h2 : xj ^ 2 = |xj| ^ 2 := (sq_abs xj).symm
  have h3 : a * xi * xj ≥ -(|a| * (|xi| * |xj|)) := by
    have := abs_le.mp (le_refl |a * xi * xj|)
    have hne : -(|a * xi * xj|) ≤ a * xi * xj := (abs_le.mp (le_refl _)).1
    have habs : |a * xi * xj| = |a| * (|xi| * |xj|) := by
      rw [abs_mul, abs_mul]; ring
    rw [habs] at hne
    exact hne
  nlinarith [sq_nonneg (|xi| - |xj|), abs_nonneg a, mul_nonneg (abs_nonneg a)
    (sq_nonneg (|xi| - |xj|)), h1, h2, h3]

/-- **Row diagonal dominance with nonnegative diagonal ⇒ positive semidefinite.**
    (`A i i ≥ ∑_{j≠i} |A i j|` for a symmetric real matrix.) -/
theorem posSemidef_of_rowDiagDominant {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : A.IsSymm) (hdom : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ A i i) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · -- IsHermitian = IsSymm over ℝ (trivial star)
    show Aᴴ = A
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  · intro x
    -- reduce `star x ⬝ᵥ (A *ᵥ x)` to the double sum
    have hstar : (star x : Fin N → ℝ) = x := by funext i; exact star_trivial _
    have hexpand : star x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j := by
      rw [hstar]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hexpand]
    -- split each inner sum into the diagonal term plus the off-diagonal remainder
    have hsplit : ∑ i, ∑ j, A i j * x i * x j
        = ∑ i, (A i i * x i * x i + ∑ j ∈ univ.erase i, A i j * x i * x j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.add_sum_erase univ (fun j => A i j * x i * x j) (mem_univ i)]
    rw [hsplit, Finset.sum_add_distrib]
    -- the symmetric regrouping: ∑ᵢ ∑_{j≠i} |A i j| xᵢ² = ½ ∑ᵢ ∑_{j≠i} |A i j|(xᵢ²+xⱼ²)
    have hsymm_entry : ∀ i j, |A i j| = |A j i| := fun i j => by
      rw [hsymm.apply i j]
    have hregroup : ∑ i, ∑ j ∈ univ.erase i, |A i j| * x i ^ 2
        = ∑ i, ∑ j ∈ univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2) / 2 := by
      have hswap : ∑ i, ∑ j ∈ univ.erase i, |A i j| * x j ^ 2
          = ∑ i, ∑ j ∈ univ.erase i, |A i j| * x i ^ 2 := by
        rw [Finset.sum_comm' (s := univ) (t := fun i => univ.erase i)
          (t' := univ) (s' := fun j => univ.erase j)
          (f := fun i j => |A i j| * x j ^ 2)
          (fun i j => by simp only [mem_univ, mem_erase, true_and, ne_comm, and_true])]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i hi => ?_))
        rw [hsymm_entry i j]
      have hRHS : (∑ i, ∑ j ∈ univ.erase i, |A i j| * x i ^ 2
              + ∑ i, ∑ j ∈ univ.erase i, |A i j| * x j ^ 2) / 2
          = ∑ i, ∑ j ∈ univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [← hRHS, hswap]; ring
    -- off-diagonal is ≥ −∑ᵢ (∑_{j≠i}|A i j|) xᵢ²
    have hoff : ∀ i, ∑ j ∈ univ.erase i, A i j * x i * x j
        ≥ - ∑ j ∈ univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2) / 2 := by
      intro i
      rw [ge_iff_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have := pair_bound (A i j) (x i) (x j)
      linarith
    -- assemble
    have hdiag_nonneg : ∀ i, 0 ≤ (A i i - ∑ j ∈ univ.erase i, |A i j|) * x i ^ 2 := by
      intro i
      exact mul_nonneg (by linarith [hdom i]) (sq_nonneg _)
    have key : ∑ i, A i i * x i * x i + ∑ i, ∑ j ∈ univ.erase i, A i j * x i * x j
        ≥ ∑ i, (A i i - ∑ j ∈ univ.erase i, |A i j|) * x i ^ 2 := by
      have h1 : ∑ i, ∑ j ∈ univ.erase i, A i j * x i * x j
          ≥ - ∑ i, ∑ j ∈ univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [ge_iff_le, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun i _ => hoff i)
      rw [← hregroup] at h1
      have h2 : ∀ i, A i i * x i * x i = A i i * x i ^ 2 := fun i => by ring
      calc ∑ i, A i i * x i * x i + ∑ i, ∑ j ∈ univ.erase i, A i j * x i * x j
          ≥ ∑ i, A i i * x i ^ 2 - ∑ i, ∑ j ∈ univ.erase i, |A i j| * x i ^ 2 := by
            rw [Finset.sum_congr rfl (fun i _ => h2 i)]; linarith [h1]
        _ = ∑ i, (A i i - ∑ j ∈ univ.erase i, |A i j|) * x i ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [sub_mul, Finset.sum_mul]
    have hfinal : 0 ≤ ∑ i, (A i i - ∑ j ∈ univ.erase i, |A i j|) * x i ^ 2 :=
      Finset.sum_nonneg (fun i _ => hdiag_nonneg i)
    linarith [key]

/-! ## Approximate positivity: the margin `A ⪰ −εI`

A matrix that is positive semidefinite in a limit is often known only through truncations, and a truncation is
PSD only up to its own error. `A ⪰ −εI` is the statement that survives truncation, with `ε` the error. The proof
applies `posSemidef_of_rowDiagDominant` to `A + εI`. -/

/-- Approximate positivity with margin `ε`: the quadratic form is `≥ −ε·‖x‖²`
    (`A ⪰ −εI`). At `ε = 0` this is `PosSemidef`'s quadratic-form clause. -/
def ApproxPSD {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) : Prop :=
  ∀ x : Fin N → ℝ, -ε * (∑ i, x i ^ 2) ≤ star x ⬝ᵥ (A *ᵥ x)

/-- If the `ε`-shifted matrix `A + εI` is row-diagonally-dominant with
    nonnegative diagonal (`∑_{j≠i}|A i j| ≤ A i i + ε`), then `A` is approximately PSD with
    margin `ε`: `A + εI ⪰ 0` and `xᵀ(A+εI)x = xᵀAx + ε‖x‖²`. -/
theorem approxPSD_of_shiftDiagDominant {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ)
    (hsymm : A.IsSymm) (hdom : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ A i i + ε) :
    ApproxPSD A ε := by
  intro x
  set D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun _ => ε) with hD
  have hAD_symm : (A + D).IsSymm := by
    show (A + D)ᵀ = A + D
    rw [transpose_add, hsymm, hD, diagonal_transpose]
  have hAD_dom : ∀ i, ∑ j ∈ univ.erase i, |(A + D) i j| ≤ (A + D) i i := by
    intro i
    have hoff : ∀ j ∈ univ.erase i, (A + D) i j = A i j := by
      intro j hj
      rw [Matrix.add_apply, hD, diagonal_apply_ne' _ (mem_erase.mp hj).1, add_zero]
    have hdiag : (A + D) i i = A i i + ε := by
      rw [Matrix.add_apply, hD, diagonal_apply_eq]
    have hsum : ∑ j ∈ univ.erase i, |(A + D) i j| = ∑ j ∈ univ.erase i, |A i j| :=
      Finset.sum_congr rfl (fun j hj => by rw [hoff j hj])
    rw [hdiag, hsum]
    exact hdom i
  have hpsd := posSemidef_of_rowDiagDominant (A + D) hAD_symm hAD_dom
  have hquad := hpsd.dotProduct_mulVec_nonneg x
  have hDquad : star x ⬝ᵥ (D *ᵥ x) = ε * ∑ i, x i ^ 2 := by
    rw [hD, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mulVec_diagonal]
    simp only [star_trivial]
    ring
  have hsplit : star x ⬝ᵥ ((A + D) *ᵥ x) = star x ⬝ᵥ (A *ᵥ x) + ε * ∑ i, x i ^ 2 := by
    rw [add_mulVec, dotProduct_add, hDquad]
  rw [hsplit] at hquad
  linarith

/-- **Exact positivity in the limit.** If `A` is approximately PSD with margins `ε r → 0`, then `A` is
    positive semidefinite. -/
theorem posSemidef_of_approxPSD_tendsto {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hsymm : A.IsSymm) {ε : ℕ → ℝ} (hlim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hA : ∀ r, ApproxPSD A (ε r)) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · show Aᴴ = A
    rw [conjTranspose_eq_transpose_of_trivial]; exact hsymm
  · have hb : ∀ r, -(ε r) * (∑ i, x i ^ 2) ≤ star x ⬝ᵥ (A *ᵥ x) := fun r => hA r x
    have hlim2 : Filter.Tendsto (fun r => -(ε r) * (∑ i, x i ^ 2)) Filter.atTop (nhds 0) := by
      have h := (hlim.neg.mul_const (∑ i, x i ^ 2))
      simpa using h
    exact le_of_tendsto' hlim2 hb

/-! ## The interval layer -/

/-- Rational upper bound on `|x|` for `x` in the interval. -/
def absMax (I : QInterval) : ℚ := max |I.lo| |I.hi|

theorem le_absMax {I : QInterval} {x : ℝ} (h : I.contains x) : |x| ≤ (absMax I : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  rw [absMax]
  push_cast
  rw [abs_le]
  constructor
  · have : -(|(I.lo : ℝ)|) ≤ (I.lo : ℝ) := neg_abs_le _
    have hml : -(max |(I.lo : ℝ)| |(I.hi : ℝ)|) ≤ -(|(I.lo : ℝ)|) := by
      simp only [neg_le_neg_iff]; exact le_max_left _ _
    linarith
  · calc x ≤ |(I.hi : ℝ)| := le_trans h2 (le_abs_self _)
      _ ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| := le_max_right _ _

/-- **The check.** Row diagonal dominance with
    nonnegative diagonal, over the interval enclosures: for every row `i`, the low endpoint
    of the diagonal `(M i i).lo` dominates the sum of off-diagonal `absMax`es. -/
def IsDiagDominant {N : ℕ} (M : Fin N → Fin N → QInterval) : Prop :=
  ∀ i, (∑ j ∈ univ.erase i, absMax (M i j)) ≤ (M i i).lo

instance {N : ℕ} (M : Fin N → Fin N → QInterval) : Decidable (IsDiagDominant M) :=
  Fintype.decidableForallFintype

/-- **Soundness of the check.** If the interval matrix is diagonally
    dominant, every real symmetric matrix it encloses is positive semidefinite. -/
theorem check_sound {N : ℕ} (M : Fin N → Fin N → QInterval) (hM : IsDiagDominant M)
    (A : Matrix (Fin N) (Fin N) ℝ) (hsymm : A.IsSymm)
    (hMA : ∀ i j, (M i j).contains (A i j)) :
    A.PosSemidef := by
  refine posSemidef_of_rowDiagDominant A hsymm (fun i => ?_)
  have hrow : ∑ j ∈ univ.erase i, |A i j| ≤ ∑ j ∈ univ.erase i, (absMax (M i j) : ℝ) :=
    Finset.sum_le_sum (fun j _ => le_absMax (hMA i j))
  have hdom_q : ((∑ j ∈ univ.erase i, absMax (M i j) : ℚ) : ℝ) ≤ ((M i i).lo : ℝ) := by
    exact_mod_cast hM i
  have hpush : ((∑ j ∈ univ.erase i, absMax (M i j) : ℚ) : ℝ)
      = ∑ j ∈ univ.erase i, (absMax (M i j) : ℝ) := by push_cast; rfl
  have hdiag : ((M i i).lo : ℝ) ≤ A i i := (hMA i i).1
  rw [hpush] at hdom_q
  linarith

/-- **The check with a margin**: row diagonal dominance of the interval matrix *shifted by
    `ε` on the diagonal*. For every row `i`, `(M i i).lo + ε` dominates the off-diagonal
    `absMax` sum. -/
def IsShiftDiagDominant {N : ℕ} (M : Fin N → Fin N → QInterval) (ε : ℚ) : Prop :=
  ∀ i, (∑ j ∈ univ.erase i, absMax (M i j)) ≤ (M i i).lo + ε

instance {N : ℕ} (M : Fin N → Fin N → QInterval) (ε : ℚ) :
    Decidable (IsShiftDiagDominant M ε) :=
  Fintype.decidableForallFintype

/-- **Soundness of the check with a margin.** If the interval matrix is
    `ε`-shift diagonally dominant, every real symmetric matrix it encloses is approximately
    PSD with margin `(ε : ℝ)` (`A ⪰ −εI`). -/
theorem approxPSD_check_sound {N : ℕ} (M : Fin N → Fin N → QInterval) (ε : ℚ)
    (hM : IsShiftDiagDominant M ε)
    (A : Matrix (Fin N) (Fin N) ℝ) (hsymm : A.IsSymm)
    (hMA : ∀ i j, (M i j).contains (A i j)) :
    ApproxPSD A (ε : ℝ) := by
  refine approxPSD_of_shiftDiagDominant A (ε : ℝ) hsymm (fun i => ?_)
  have hrow : ∑ j ∈ univ.erase i, |A i j| ≤ ∑ j ∈ univ.erase i, (absMax (M i j) : ℝ) :=
    Finset.sum_le_sum (fun j _ => le_absMax (hMA i j))
  have hdom_q : ((∑ j ∈ univ.erase i, absMax (M i j) : ℚ) : ℝ) ≤ (((M i i).lo + ε : ℚ) : ℝ) := by
    exact_mod_cast hM i
  have hpush : ((∑ j ∈ univ.erase i, absMax (M i j) : ℚ) : ℝ)
      = ∑ j ∈ univ.erase i, (absMax (M i j) : ℝ) := by push_cast; rfl
  have hdiag : ((M i i).lo : ℝ) ≤ A i i := (hMA i i).1
  rw [hpush] at hdom_q
  push_cast at hdom_q
  linarith

end SpectralArithmetic.Window
