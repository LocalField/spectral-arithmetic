import SpectralArithmetic.FiniteDim.KleinInequality

/-! # KleinEquality — the equality case of Klein's inequality

`freeEnergy_le_of_state` (`KleinInequality.lean`) proves the Gibbs variational principle
`F_β ≤ E(ρ) − T·S_vN(ρ)` for every state — a *lower bound*, attained at `ρ_β`. This file proves that
`ρ_β` is the *only* state attaining it:

* `umegaki_eq_zero_iff` — `S(ρ‖σ) = 0 ↔ ρ = σ` for states;
* `freeEnergy_eq_iff_gibbs` — the free-energy functional attains `F_β` **exactly** at `gibbs hH β`.

**The route.** Two ingredients:

1. **Strictify the scalar step only.** `KleinInequality.lean` uses `Real.log_le_sub_one_of_pos`; the
   strict form is `Real.log_lt_sub_one_of_pos (hx1 : 0 < x) (hx2 : x ≠ 1) : log x < x − 1`. So
   `S(ρ‖σ) = 0` forces, entrywise, `Dᵢⱼ = 0 ∨ pᵢ = qⱼ` (`umegaki_eq_kernel_sum` +
   `Finset.sum_eq_zero_iff_of_nonneg`).

2. **Use that in the Hilbert–Schmidt norm, not in the eigenbasis.** The two-eigenbasis
   expansion `trace_cfc_mul_cfc` gives `Tr((ρ−σ)²) = ∑ᵢⱼ Dᵢⱼ (pᵢ − qⱼ)²`
   (`trace_sub_sq_eq_kernel_sum`) — the *same* kernel, the *same* marginals. Every term of that sum
   is killed by (1), so `Tr((ρ−σ)ᴴ(ρ−σ)) = 0` and `Matrix.trace_conjTranspose_mul_self_eq_zero_iff`
   finishes. There is no case split on degenerate eigenvalues: the degeneracy that makes the
   eigenbasis argument awkward is invisible to the Frobenius norm.

Non-vacuity: the hypotheses are the ones `umegaki_gibbs_nonneg` exhibits, and
`freeEnergy_eq_at_gibbs` shows that the Gibbs state attains the bound.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## 1. The strict scalar inequality

`sub_le_mul_log_sub_log` with `≤` replaced by `<` off the diagonal. -/

/-- **Strict scalar Gibbs inequality**: `p − q < p(log p − log q)` whenever `p ≠ q`. The strict
companion of `sub_le_mul_log_sub_log`, from `Real.log_lt_sub_one_of_pos` at `x = q/p`. -/
theorem sub_lt_mul_log_sub_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * (Real.log p - Real.log q) := by
  have hne' : q / p ≠ 1 := by
    intro h
    exact hne (by field_simp at h; exact h.symm)
  have h := Real.log_lt_sub_one_of_pos (div_pos hq hp) hne'
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h2 := mul_lt_mul_of_pos_left h hp
  have hpq : p * (q / p) = q := by field_simp
  rw [mul_sub, mul_sub, hpq, mul_one] at h2
  linarith

/-- The **Gibbs discrepancy** `φ(p,q) = p(log p − log q) − (p − q)` is nonnegative, and vanishes
exactly on the diagonal. The `0 ≤` half is `sub_le_mul_log_sub_log`; the `= 0 → p = q` half
is the strict lemma above. -/
theorem gibbsDiscrepancy_eq_zero_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (Real.log p - Real.log q) - (p - q) = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    have := sub_lt_mul_log_sub_log hp hq hne
    linarith
  · rintro rfl
    simp

/-- Nonnegativity of the discrepancy, restated in the shape the double sums consume. -/
theorem gibbsDiscrepancy_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ p * (Real.log p - Real.log q) - (p - q) := by
  have := sub_le_mul_log_sub_log hp hq
  linarith

/-! ## 2. Two spectral bookkeeping lemmas

The eigenvalue marginal, and the divergence
as a kernel-weighted sum of discrepancies. -/

/-- A state's eigenvalues sum to one. -/
theorem sum_eigenvalues_eq_one {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hρtr : ρ.trace = 1) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have h := hρ.trace_eq_sum_eigenvalues (𝕜 := ℂ)
  rw [hρtr] at h
  have h2 : ((∑ i, hρ.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; exact h.symm
  exact Complex.ofReal_eq_one.mp h2

/-- **The divergence as a kernel-weighted sum of discrepancies**:
`S(ρ‖σ) = ∑ᵢⱼ Dᵢⱼ · φ(pᵢ, qⱼ)`.

This is the identity behind the proof of `umegaki_nonneg`. It makes the equality case mechanical: the summand is a product
of two nonnegative factors, so `S = 0` forces each product to vanish. -/
theorem umegaki_eq_kernel_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    umegaki ρ σ = ∑ i, ∑ j, transKernel hρ.isHermitian hσ.isHermitian i j *
      (hρ.isHermitian.eigenvalues i *
          (Real.log (hρ.isHermitian.eigenvalues i) - Real.log (hσ.isHermitian.eigenvalues j))
        - (hρ.isHermitian.eigenvalues i - hσ.isHermitian.eigenvalues j)) := by
  set p := hρ.isHermitian.eigenvalues with hp
  set q := hσ.isHermitian.eigenvalues with hq
  set D := transKernel hρ.isHermitian hσ.isHermitian with hD
  have hrow : ∀ i, ∑ j, D i j = 1 := fun i => sum_transKernel_row hρ.isHermitian hσ.isHermitian i
  have hcol : ∀ j, ∑ i, D i j = 1 := fun j => sum_transKernel_col hρ.isHermitian hσ.isHermitian j
  have hpsum : ∑ i, p i = 1 := sum_eigenvalues_eq_one hρ.isHermitian hρtr
  have hqsum : ∑ j, q j = 1 := sum_eigenvalues_eq_one hσ.isHermitian hσtr
  -- per-row expansion, using the row marginal to absorb the two `p i`-only terms
  have key : ∀ i, ∑ j, D i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j))
      = (p i * Real.log (p i) - p i) - (∑ j, p i * Real.log (q j) * D i j)
        + ∑ j, D i j * q j := by
    intro i
    have h1 : ∀ j, D i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j))
        = D i j * (p i * Real.log (p i) - p i) - p i * Real.log (q j) * D i j + D i j * q j :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hrow i, one_mul]
  -- the column marginal collapses the last piece to `Tr σ = 1`
  have hlast : ∑ i, ∑ j, D i j * q j = 1 := by
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ i, D i j * q j = q j := fun j => by
      rw [← Finset.sum_mul, hcol j, one_mul]
    rw [Finset.sum_congr rfl fun j _ => h j, hqsum]
  rw [umegaki_eq_spectral hρ hσ, Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum, hlast]
  ring

/-! ## 3. The Hilbert–Schmidt distance in the same kernel

The move that avoids the eigenbasis argument. `Tr((ρ−σ)²)` expands through the *same*
`trace_cfc_mul_cfc` and the *same* marginals as the divergence, so the entrywise information
extracted in §4 lands directly on a Frobenius norm. -/

/-- `Tr(ρ²) = ∑ᵢ pᵢ²` — one eigenbasis, so no kernel (the `f = id` case of `trace_cfc`). -/
theorem trace_sq_eq_sum_sq {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (ρ * ρ).trace = ((∑ i, hρ.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  have h1 : ρ * ρ = cfc (fun x : ℝ => x * x) ρ := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) ρ (by fun_prop) (by fun_prop), cfc_id' ℝ ρ]
  rw [h1, trace_cfc hρ.isHermitian, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]

/-- `Tr(ρσ) = ∑ᵢⱼ pᵢ qⱼ Dᵢⱼ` — the cross term, the `f = g = id` case of `trace_cfc_mul_cfc`. -/
theorem trace_mul_eq_kernel_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    (ρ * σ).trace
      = ((∑ i, ∑ j, hρ.isHermitian.eigenvalues i * hσ.isHermitian.eigenvalues j
            * transKernel hρ.isHermitian hσ.isHermitian i j : ℝ) : ℂ) := by
  have h1 : ρ * σ = cfc (fun x : ℝ => x) ρ * cfc (fun x : ℝ => x) σ := by
    rw [cfc_id' ℝ ρ, cfc_id' ℝ σ]
  rw [h1, trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_sum _ _).symm

/-- **`Tr((ρ−σ)²) = ∑ᵢⱼ Dᵢⱼ (pᵢ − qⱼ)²`** — the Hilbert–Schmidt distance carried by the *same*
transition kernel as the divergence. Both marginals are used, exactly as in `umegaki_nonneg`. -/
theorem trace_sub_sq_eq_kernel_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    ((ρ - σ) * (ρ - σ)).trace
      = ((∑ i, ∑ j, transKernel hρ.isHermitian hσ.isHermitian i j *
          (hρ.isHermitian.eigenvalues i - hσ.isHermitian.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
  set p := hρ.isHermitian.eigenvalues with hp
  set q := hσ.isHermitian.eigenvalues with hq
  set D := transKernel hρ.isHermitian hσ.isHermitian with hD
  have hrow : ∀ i, ∑ j, D i j = 1 := fun i => sum_transKernel_row hρ.isHermitian hσ.isHermitian i
  have hcol : ∀ j, ∑ i, D i j = 1 := fun j => sum_transKernel_col hρ.isHermitian hσ.isHermitian j
  -- the three traces
  have hρρ := trace_sq_eq_sum_sq hρ
  have hσσ := trace_sq_eq_sum_sq hσ
  have hρσ := trace_mul_eq_kernel_sum hρ hσ
  have hσρ : (σ * ρ).trace = (ρ * σ).trace := Matrix.trace_mul_comm σ ρ
  -- marginals let the two square terms be written against the same kernel
  have hpm : ∑ i, p i ^ 2 = ∑ i, ∑ j, D i j * p i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hqm : ∑ j, q j ^ 2 = ∑ i, ∑ j, D i j * q j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, one_mul]
  have hcross : ∑ i, ∑ j, p i * q j * D i j = ∑ i, ∑ j, D i j * (p i * q j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexpand : ∑ i, ∑ j, D i j * (p i - q j) ^ 2
      = (∑ i, ∑ j, D i j * p i ^ 2) - 2 * (∑ i, ∑ j, D i j * (p i * q j))
        + ∑ i, ∑ j, D i j * q j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, hρρ, hσσ, hρσ, hσρ, hρσ, hexpand, ← hpm, ← hqm, ← hcross]
  push_cast
  ring

/-! ## 4. The equality case, and the uniqueness of the free-energy minimiser -/

/-- **Klein's equality case: `S(ρ‖σ) = 0 ↔ ρ = σ`** for states.

Together with `umegaki_nonneg` this makes `umegaki` a genuine divergence (nonnegative, vanishing
only on the diagonal) rather than a nonnegative functional that happens to vanish somewhere. -/
theorem umegaki_eq_zero_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) : umegaki ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro h0
    set p := hρ.isHermitian.eigenvalues with hp
    set q := hσ.isHermitian.eigenvalues with hq
    set D := transKernel hρ.isHermitian hσ.isHermitian with hD
    have hppos : ∀ i, 0 < p i := fun i => hρ.eigenvalues_pos i
    have hqpos : ∀ j, 0 < q j := fun j => hσ.eigenvalues_pos j
    -- every summand of the kernel form vanishes
    have hsummand_nonneg : ∀ i j,
        0 ≤ D i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) := fun i j =>
      mul_nonneg (transKernel_nonneg _ _ i j) (gibbsDiscrepancy_nonneg (hppos i) (hqpos j))
    have hzero := (umegaki_eq_kernel_sum hρ hσ hρtr hσtr).symm.trans h0
    have hrow_zero : ∀ i, ∑ j, D i j *
        (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hsummand_nonneg i j)).mp hzero i
          (Finset.mem_univ i)
    have hall : ∀ i j, D i j * (p i * (Real.log (p i) - Real.log (q j)) - (p i - q j)) = 0 :=
      fun i j => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hsummand_nonneg i j)).mp (hrow_zero i) j (Finset.mem_univ j)
    -- hence every summand of the Hilbert-Schmidt form vanishes
    have hHS : ∀ i j, D i j * (p i - q j) ^ 2 = 0 := by
      intro i j
      rcases mul_eq_zero.mp (hall i j) with hDz | hφ
      · rw [hDz, zero_mul]
      · rw [(gibbsDiscrepancy_eq_zero_iff (hppos i) (hqpos j)).mp hφ, sub_self]
        ring
    have htr : ((ρ - σ) * (ρ - σ)).trace = 0 := by
      rw [trace_sub_sq_eq_kernel_sum hρ hσ hρtr hσtr,
        Finset.sum_congr rfl fun i _ => Finset.sum_eq_zero fun j _ => hHS i j]
      simp
    have hherm : (ρ - σ)ᴴ = ρ - σ := by
      rw [Matrix.conjTranspose_sub, hρ.isHermitian, hσ.isHermitian]
    have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hherm]; exact htr)
    exact sub_eq_zero.mp this
  · rintro rfl
    exact umegaki_self ρ

/-- **The Gibbs state is the unique minimiser of the free energy.**

`freeEnergy_le_of_state` gives `F_β ≤ E(ρ) − T·S_vN(ρ)` for every state; this says equality holds
*exactly* at `ρ = ρ_β`. That upgrades the variational principle from a lower bound to an
**argmin**: minimising the free energy determines the state, not only the value. -/
theorem freeEnergy_eq_iff_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace = 1) :
    energy ρ H - (1 / β) * vnEntropy ρ = freeEnergy hH β ↔ ρ = gibbs hH β := by
  have hid := umegaki_gibbs_eq_free_energy hH hβ.ne' hρ.isHermitian hρtr
  rw [← umegaki_eq_zero_iff hρ (gibbs_posDef hH β) hρtr (gibbs_trace_one hH β), hid]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-- **Non-vacuity.** The minimiser exists: `gibbs hH β` itself attains the bound
(`gibbs_free_energy_eq`), so the two sides of `freeEnergy_eq_iff_gibbs` are not both empty. -/
theorem freeEnergy_eq_at_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) :
    energy (gibbs hH β) H - (1 / β) * vnEntropy (gibbs hH β) = freeEnergy hH β :=
  (gibbs_free_energy_eq hH hβ.ne').symm

end SpectralArithmetic.FiniteDim
