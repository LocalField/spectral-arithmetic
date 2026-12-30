/-
# The Bost–Connes Gibbs state on the diagonal: it exists iff `β > 1`, and `φ_β(μₙμₙ*) = n^{−β}`

`PhaseTransition.lean` gives the phase boundary as a summability statement (`bc_partition_summable_iff`). This
file gives the state itself, on the diagonal (commutative) part of the Bost–Connes system.

The BC Hamiltonian on `ℓ²(ℕ₊)` is `H ε_m = (log m) ε_m`, so `e^{−βH} ε_m = m^{−β} ε_m`. On the diagonal algebra
`ℓ^∞(ℕ₊)` the Gibbs state is `φ_β(f) = Σ_m f(m)·w_β(m)` with `w_β(m) = m^{−β}/ζ(β)` (`bcGibbs`, `bcState`).
The isometry `μₙ ε_m = ε_{nm}` has range projection `μₙμₙ* = 1_{nℕ}` (`rangeProj`), a diagonal element.

* `exists_bcGibbs_iff`: **a normalisable Gibbs weight `c·m^{−β}` exists iff `β > 1`.** Below the boundary no
  constant normalises `e^{−βH}`, so there is no Gibbs state at all, not a degenerate one. The statement is an
  existence claim, so it does not lean on Lean's `tsum = 0` junk value for non-summable series.
* `bcState_one`, `bcState_nonneg`: for `β > 1`, `φ_β` is a state on the diagonal (positive, `φ_β(1) = 1`).
* `bcState_rangeProj`: **`φ_β(μₙμₙ*) = n^{−β}`**, the defining value of the Bost–Connes KMS_β state.
  (`φ_β(μₙ)` itself is `0` for `n > 1`, since `μₙ` is off-diagonal.)

Scope: the operators `μₙ`, `e(r)` and the BC algebra are **not** constructed. `μₙμₙ*` enters only as the
indicator `1_{nℕ}`, and the KMS condition on the off-diagonal part is not proved here. Index `m = 0` carries
weight `0^{−β} = 0` (for `β ≠ 0`), so sums over `ℕ` are sums over `ℕ₊`.
-/
import SpectralArithmetic.HarmonicMaass.PhaseTransition

namespace SpectralArithmetic.HarmonicMaass

/-- The Bost–Connes partition function `ζ(β) = Σ m^{−β}`, as a real `tsum`. -/
noncomputable def bcZ (β : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-β)

/-- The Gibbs weights `w_β(m) = m^{−β}/ζ(β)`. -/
noncomputable def bcGibbs (β : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (-β) / bcZ β

theorem bcZ_pos {β : ℝ} (hβ : 1 < β) : 0 < bcZ β :=
  ((bc_partition_summable_iff β).mpr hβ).tsum_pos (fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _) 1
    (by simp)

theorem bcGibbs_nonneg (β : ℝ) (m : ℕ) : 0 ≤ bcGibbs β m :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    (tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _)

/-- For `β > 1` the Gibbs weights sum to one. -/
theorem bcGibbs_hasSum_one {β : ℝ} (hβ : 1 < β) : HasSum (bcGibbs β) 1 := by
  have h : HasSum (fun m : ℕ => (m : ℝ) ^ (-β) / bcZ β) (bcZ β / bcZ β) :=
    ((bc_partition_summable_iff β).mpr hβ).hasSum.div_const _
  rw [div_self (bcZ_pos hβ).ne'] at h
  exact h

/-- **A normalisable Gibbs weight exists iff `β > 1`.** -/
theorem exists_bcGibbs_iff (β : ℝ) :
    (∃ c : ℝ, 0 < c ∧ HasSum (fun m : ℕ => c * (m : ℝ) ^ (-β)) 1) ↔ 1 < β := by
  constructor
  · rintro ⟨c, hc, h⟩
    rw [← bc_partition_summable_iff]
    exact (summable_mul_left_iff hc.ne').mp h.summable
  · intro hβ
    refine ⟨(bcZ β)⁻¹, inv_pos.mpr (bcZ_pos hβ), ?_⟩
    have h := bcGibbs_hasSum_one hβ
    unfold bcGibbs at h
    simpa only [div_eq_inv_mul] using h

/-- The Gibbs state on the diagonal algebra: `φ_β(f) = Σ_m f(m)·w_β(m)`. -/
noncomputable def bcState (β : ℝ) (f : ℕ → ℝ) : ℝ := ∑' m, f m * bcGibbs β m

/-- `φ_β(1) = 1`. -/
theorem bcState_one {β : ℝ} (hβ : 1 < β) : bcState β 1 = 1 := by
  simp only [bcState, Pi.one_apply, one_mul]
  exact (bcGibbs_hasSum_one hβ).tsum_eq

/-- `φ_β` is positive. -/
theorem bcState_nonneg (β : ℝ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) : 0 ≤ bcState β f :=
  tsum_nonneg fun m => mul_nonneg (hf m) (bcGibbs_nonneg β m)

/-- The range projection `μₙμₙ*`: the indicator of the multiples of `n`. -/
noncomputable def rangeProj (n m : ℕ) : ℝ := if n ∣ m then 1 else 0

/-- **`φ_β(μₙμₙ*) = n^{−β}`**: reindex the multiples `nk`, then `(nk)^{−β} = n^{−β}k^{−β}`. -/
theorem bcState_rangeProj {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n) :
    bcState β (rangeProj n) = (n : ℝ) ^ (-β) := by
  have hinj : Function.Injective (fun k : ℕ => n * k) := fun a b h => Nat.eq_of_mul_eq_mul_left hn h
  have hsupp : Function.support (fun m => rangeProj n m * bcGibbs β m)
      ⊆ Set.range (fun k : ℕ => n * k) := by
    intro m hm
    by_contra hnot
    apply hm
    have hnd : ¬ n ∣ m := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
    simp [rangeProj, hnd]
  have hterm : ∀ k : ℕ, rangeProj n (n * k) * bcGibbs β (n * k) = (n : ℝ) ^ (-β) * bcGibbs β k := by
    intro k
    simp only [rangeProj, dvd_mul_right, if_true, one_mul, bcGibbs]
    push_cast
    rw [Real.mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg k), mul_div_assoc]
  rw [bcState, ← hinj.tsum_eq hsupp]
  simp only [hterm]
  rw [tsum_mul_left, (bcGibbs_hasSum_one hβ).tsum_eq, mul_one]

/-! ## Examples -/

/-- The normalizing constant exists at `β = 2` and does not exist at `β = 1`. -/
example : ∃ c : ℝ, 0 < c ∧ HasSum (fun m : ℕ => c * (m : ℝ) ^ (-(2 : ℝ))) 1 :=
  (exists_bcGibbs_iff 2).mpr (by norm_num)

example : ¬ ∃ c : ℝ, 0 < c ∧ HasSum (fun m : ℕ => c * (m : ℝ) ^ (-(1 : ℝ))) 1 := by
  rw [exists_bcGibbs_iff]
  norm_num

/-- A value: at `β = 2`, `φ₂(μ₂μ₂*) = 1/4`. -/
example : bcState 2 (rangeProj 2) = 1 / 4 := by
  rw [bcState_rangeProj (by norm_num) (by norm_num)]
  norm_num

end SpectralArithmetic.HarmonicMaass
