import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Probe cycles: block partitions of an orthonormal basis, with frozen weights

A learner that measures credit forward-only along probe directions (the rows of a matrix `Q`) can use `m` of
the `n` rows per update and cycle through `K = n/m` blocks. With frozen weights the m-row estimate is
`(n/m) P_k g`, where `P_k` is the projection onto block `k`.

The statement is **basis-free**: any orthonormal `Q` and any partition `b : n → κ` of its rows.
Hadamard (`Q = H/√n`) and one-hot blocks (`Q = 1`) are both instances, and both are exact after a
cycle. What Hadamard adds is per-update *spread* (`blockProj_diag_of_flat`): every block sees every
coordinate with the same weight `|block|/n`, so no single update is blind to gradient mass that is
concentrated on a few coordinates.

* `sum_blockProj`         — `∑ₖ Pₖ = 1` (the blocks resolve the identity).
* `cycle_exact`           — `∑ₖ Pₖ G = G`: a full cycle recovers `G` exactly.
* `cycle_mean_part_zero`  — `∑ₖ (K • Pₖ G − G) = 0`: the deterministic part of the scaled
  estimates cancels over a cycle.
* `blockProj_mul_self`, `blockProj_transpose` — each `Pₖ` is an orthogonal projection.
* `sum_trace_blockProj_mul`, `trace_blockProj_sandwich` — the noise: with batch
  covariance `S = Σ/B`, block `k` carries noise energy `tr(Pₖ S Pₖᵀ) = tr(Pₖ S)`, and these sum
  to `tr S` over the cycle. The scaled estimate `K • Pₖ g` carries `K² tr(Pₖ S)`.
* `cycle_noise_trace_average` — **cycle-averaged, no hypothesis on `S`**: the mean over the `K`
  updates of `K² tr(Pₖ S)` is `K · tr S = (n/m) tr Σ / B`, i.e. backprop at batch `Bm/n` *on average
  over a cycle*. A single update need not satisfy it: `hadamard2_block_traces` gives blocks carrying
  `1 + r` and `1 − r` for `S = [[1, r], [r, 1]]`.
* `trace_blockProj_mul_diagonal_of_flat` — **the per-update statement, with its hypothesis**: if `Q`
  is flat and `S` is diagonal in the coordinates where `Q` is flat, then `tr(Pₖ S) = (|block k|/n) tr S`
  for every block, so every single update carries `K · tr S` (equal blocks).
* `blockProj_diag_of_flat`, `hadamard2_*` — the spread property and a concrete flat orthonormal
  witness (`H₂/√2`), so the flatness hypothesis is not vacuous.

Not formalized here (the probabilistic layer): `E‖Pₖ ξ‖² = tr(Pₖ Σ)` for a random `ξ` with covariance
`Σ`. Only the deterministic trace identities it reduces to are proved. The exact cycle also needs frozen
weights: if they move during a cycle, the statement no longer applies.
-/

open Matrix

namespace ProbeCycle

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- Indicator diagonal of block `k`. -/
def blockDiag (b : n → κ) (k : κ) : Matrix n n ℝ :=
  diagonal fun i => if b i = k then 1 else 0

/-- Projection onto the span of the rows of `Q` that lie in block `k`: `Pₖ = Σ_{b i = k} qᵢ qᵢᵀ`. -/
def blockProj (Q : Matrix n n ℝ) (b : n → κ) (k : κ) : Matrix n n ℝ :=
  Qᵀ * blockDiag b k * Q

omit [Fintype n] in
theorem sum_blockDiag (b : n → κ) : ∑ k, blockDiag b k = (1 : Matrix n n ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [blockDiag, Matrix.sum_apply, diagonal_apply_eq, Matrix.one_apply_eq]
  · simp [blockDiag, Matrix.sum_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- **The blocks resolve the identity**, for any orthonormal `Q` and any partition. -/
theorem sum_blockProj {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) :
    ∑ k, blockProj Q b k = 1 := by
  simp only [blockProj, ← Finset.sum_mul, ← Finset.mul_sum, sum_blockDiag, Matrix.mul_one, hQ]

/-- **A full cycle is exact**: `∑ₖ Pₖ G = G`. -/
theorem cycle_exact {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) {p : Type*} [Fintype p]
    (G : Matrix n p ℝ) : ∑ k, blockProj Q b k * G = G := by
  rw [← Matrix.sum_mul, sum_blockProj hQ, Matrix.one_mul]

/-- The deterministic part of the scaled estimates `K • Pₖ G` cancels over a cycle (`K = |κ|`). -/
theorem cycle_mean_part_zero {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) {p : Type*}
    [Fintype p] (G : Matrix n p ℝ) :
    ∑ k, ((Fintype.card κ : ℝ) • (blockProj Q b k * G) - G) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, cycle_exact hQ b G, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, sub_self]

omit [Fintype κ] in
theorem blockDiag_mul_self (b : n → κ) (k : κ) :
    blockDiag b k * blockDiag b k = (blockDiag b k : Matrix n n ℝ) := by
  simp only [blockDiag, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp

omit [Fintype κ] in
/-- Each `Pₖ` is idempotent. -/
theorem blockProj_mul_self {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) (k : κ) :
    blockProj Q b k * blockProj Q b k = blockProj Q b k := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  simp only [blockProj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul, ← Matrix.mul_assoc (blockDiag b k),
    blockDiag_mul_self]

omit [Fintype κ] in
/-- Each `Pₖ` is symmetric. -/
theorem blockProj_transpose (Q : Matrix n n ℝ) (b : n → κ) (k : κ) :
    (blockProj Q b k)ᵀ = blockProj Q b k := by
  simp [blockProj, blockDiag, Matrix.transpose_mul, diagonal_transpose, Matrix.mul_assoc]

/-- Noise energies of the blocks sum to the total: `∑ₖ tr(Pₖ S) = tr S`. -/
theorem sum_trace_blockProj_mul {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ)
    (S : Matrix n n ℝ) : ∑ k, trace (blockProj Q b k * S) = trace S := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_blockProj hQ, Matrix.one_mul]

omit [Fintype κ] in
/-- `tr(Pₖ S Pₖᵀ) = tr(Pₖ S)`: the covariance of `Pₖ ξ` has the trace of `Pₖ Σ`. -/
theorem trace_blockProj_sandwich {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) (k : κ)
    (S : Matrix n n ℝ) :
    trace (blockProj Q b k * S * (blockProj Q b k)ᵀ) = trace (blockProj Q b k * S) := by
  rw [blockProj_transpose, Matrix.trace_mul_cycle, blockProj_mul_self hQ]

/-- **Noise bookkeeping over a cycle (cycle-averaged).** The scaled estimate `K • Pₖ g` carries
noise trace `K² tr(Pₖ S)`; averaged over the `K` updates of a cycle this is `K · tr S`. With `S = Σ/B`
and `K = n/m`: the noise of backprop at batch `Bm/n`, *on average over the cycle*. No hypothesis on
`S`, so no per-update claim; see `trace_blockProj_mul_diagonal_of_flat` for that. -/
theorem cycle_noise_trace_average {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (b : n → κ) [Nonempty κ]
    (S : Matrix n n ℝ) :
    (Fintype.card κ : ℝ)⁻¹ * ∑ k, (Fintype.card κ : ℝ) ^ 2 * trace (blockProj Q b k * S)
      = Fintype.card κ * trace S := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.mul_sum, sum_trace_blockProj_mul hQ b S]
  field_simp

omit [Fintype κ] in
/-- **Spread.** If every entry of `Q` has square `1/n` (normalised Hadamard), each block sees each
coordinate with weight `|block k|/n`: `(Pₖ)ⱼⱼ = ‖Pₖ eⱼ‖² = |{i | b i = k}| / n`. One-hot blocks
(`Q = 1`) give `0` or `1` instead. -/
theorem blockProj_diag_of_flat {Q : Matrix n n ℝ}
    (hflat : ∀ i j, Q i j ^ 2 = (Fintype.card n : ℝ)⁻¹) (b : n → κ) (k : κ) (j : n) :
    blockProj Q b k j j
      = ((Finset.univ.filter fun i => b i = k).card : ℝ) / Fintype.card n := by
  simp only [blockProj, blockDiag, Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply]
  have : ∀ x, (∑ y, Q y j * (if y = x then (if b y = k then (1:ℝ) else 0) else 0)) * Q x j
      = if b x = k then (Fintype.card n : ℝ)⁻¹ else 0 := by
    intro x
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    by_cases h : b x = k
    · rw [if_pos rfl, if_pos h, if_pos h, mul_one, ← hflat x j, sq]
    · simp [h]
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

omit [Fintype κ] in
/-- **Per-update noise trace, with its hypothesis.** If `Q` is flat and `S = diagonal d` is diagonal in
the coordinates where `Q` is flat, every block carries its fair share: `tr(Pₖ S) = (|block k|/n) tr S`. -/
theorem trace_blockProj_mul_diagonal_of_flat {Q : Matrix n n ℝ}
    (hflat : ∀ i j, Q i j ^ 2 = (Fintype.card n : ℝ)⁻¹) (b : n → κ) (k : κ) (d : n → ℝ) :
    trace (blockProj Q b k * diagonal d)
      = ((Finset.univ.filter fun i => b i = k).card : ℝ) / Fintype.card n * trace (diagonal d) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, blockProj_diag_of_flat hflat b k,
    Matrix.diagonal_apply_eq, Finset.mul_sum]

/-- The normalised `2 × 2` Hadamard matrix `H₂/√2`. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • !![1, 1; 1, -1]

/-- `H₂/√2` is orthonormal. -/
theorem hadamard2_orthonormal : hadamard2ᵀ * hadamard2 = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> linarith [h2]

/-- `H₂/√2` is flat: every entry has square `1/2`. -/
theorem hadamard2_flat (i j : Fin 2) : hadamard2 i j ^ 2 = (Fintype.card (Fin 2) : ℝ)⁻¹ := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [hadamard2, inv_pow, h2]

/-- **The per-block statement needs its hypothesis.** For `H₂/√2` with one row per block and the
non-diagonal `S = [[1, r], [r, 1]]`, the two blocks carry `1 + r` and `1 − r` (cycle average
`1 = tr S / 2`, as `cycle_noise_trace_average` says). -/
theorem hadamard2_block_traces (r : ℝ) :
    trace (blockProj hadamard2 (id : Fin 2 → Fin 2) 0 * !![1, r; r, 1]) = 1 + r ∧
      trace (blockProj hadamard2 (id : Fin 2 → Fin 2) 1 * !![1, r; r, 1]) = 1 - r := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  constructor <;>
    simp [blockProj, blockDiag, hadamard2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> rw [h2] <;> ring

end ProbeCycle
