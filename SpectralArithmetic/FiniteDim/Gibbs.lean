import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Gibbs — the finite-dimensional Gibbs state and exact KMS

In finite dimension the Tomita–Takesaki apparatus collapses to matrix algebra: the modular
flow's analytic endpoint `σ_{−i}` is the *polynomial* map `modularConj ρ a = ρ a ρ⁻¹`, and the
KMS condition is trace cyclicity — no analytic continuation, no unbounded operators. This file
constructs the equilibrium state (`gibbs`, T0), the modular objects (T1), and proves the
KMS identity (`trace_kms`, T2) plus uniqueness on a full matrix block (`kms_unique`, T3).

**No phase transition here.** `Z β = ∑ᵢ exp(−β·λᵢ)` is a finite sum: it converges for every `β`, so
there is no analogue of the Bost–Connes transition at `β = 1`. `kms_unique` says why: on a full block
the KMS state is unique at every `β`, so there is nothing to coexist.

Deliberately **not** here: the flow `σ_t = ρ^{it}·(·)·ρ^{−it}` (this file needs only the endpoint; the
flow is in `ModularFlow.lean`), and `Matrix.exp` (the Gibbs state is *defined* through the continuous
functional calculus, so agreement of the two is never needed).
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## T0 — the Gibbs state through the continuous functional calculus -/

section GibbsState

variable {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)

/-- **Partition function** at inverse temperature `β`: a finite sum over the spectrum.
No summability hypothesis, and no phase transition — every term is positive and finite. -/
noncomputable def Z : ℝ := ∑ i, Real.exp (-β * hH.eigenvalues i)

theorem Z_pos [Nonempty n] : 0 < Z hH β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem Z_ne_zero [Nonempty n] : Z hH β ≠ 0 := (Z_pos hH β).ne'

/-- **Gibbs density** at inverse temperature `β`, built with the continuous functional calculus
of the Hermitian Hamiltonian. -/
noncomputable def gibbs : Matrix n n ℂ :=
  (Z hH β)⁻¹ • cfc (fun x : ℝ => Real.exp (-β * x)) H

/-! ### Trace of a functional-calculus matrix

`Tr ∘ cfc f = ∑ f ∘ eigenvalues`. Proved by
descending to `IsHermitian.cfc` (the explicit triple product `U · diagonal · U*`) and cycling
the unitary through the trace. -/

/-- `Tr (cfc f H) = ∑ᵢ f(λᵢ)`: the functional calculus is spectral, so its trace is the
spectral sum. -/
theorem trace_cfc (f : ℝ → ℝ) :
    (cfc f H).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2,
    Matrix.one_mul]
  simp [Matrix.trace_diagonal]

theorem trace_gibbs_smul_eq [Nonempty n] :
    (cfc (fun x : ℝ => Real.exp (-β * x)) H).trace = ((Z hH β : ℝ) : ℂ) := by
  rw [trace_cfc hH]
  simp [Z, Complex.ofReal_sum]

/-- The Gibbs density is a **state**: its trace is `1`. -/
theorem gibbs_trace_one [Nonempty n] : (gibbs hH β).trace = 1 := by
  have h : (gibbs hH β).trace
      = (Z hH β)⁻¹ • (cfc (fun x : ℝ => Real.exp (-β * x)) H).trace :=
    Matrix.trace_smul _ _
  rw [h, trace_gibbs_smul_eq hH β, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Z_ne_zero hH β), Complex.ofReal_one]

/-- The Gibbs density is **positive definite** — hence faithful, hence invertible. The proof is
just positivity of `x ↦ exp(−βx)` on the spectrum, nothing
else. -/
theorem gibbs_posDef [Nonempty n] : (gibbs hH β).PosDef := by
  have hcfc : (cfc (fun x : ℝ => Real.exp (-β * x)) H).PosDef := by
    rw [← isStrictlyPositive_iff_posDef]
    rw [cfc_isStrictlyPositive_iff (R := ℝ) (fun x : ℝ => Real.exp (-β * x)) H]
    exact fun x _ => Real.exp_pos _
  exact hcfc.smul (inv_pos.mpr (Z_pos hH β))

theorem gibbs_isHermitian [Nonempty n] : (gibbs hH β).IsHermitian :=
  (gibbs_posDef hH β).isHermitian

end GibbsState

/-! ## T1 — the modular objects, algebraically

The modular flow `σ_t(a) = ρ^{it} a ρ^{−it}` is *not* defined in this file: the KMS identity needs only its
analytic endpoint `σ_{−i}`, which is polynomial in `(ρ, ρ⁻¹)`. That is `modularConj`. -/

/-- **Modular conjugation** — the analytic endpoint `σ_{−i}` of the modular flow of the state
`Tr(ρ ·)`, as a polynomial map. It supplies the twist that `KMSWindow.IsEpsKMSOn` takes as an
argument. -/
noncomputable def modularConj (ρ a : Matrix n n ℂ) : Matrix n n ℂ := ρ * a * ρ⁻¹

/-- **GNS inner product** of the state `Tr(ρ ·)` with cyclic vector `Ω = 1`. -/
noncomputable def gnsInner (ρ a b : Matrix n n ℂ) : ℂ := (ρ * aᴴ * b).trace

/-- The state functional `φ_ρ = Tr(ρ ·)` attached to a density `ρ`. -/
noncomputable def stateOf (ρ a : Matrix n n ℂ) : ℂ := (ρ * a).trace

omit [DecidableEq n] in
@[simp] theorem stateOf_apply (ρ a : Matrix n n ℂ) : stateOf ρ a = (ρ * a).trace := rfl

@[simp] theorem modularConj_apply (ρ a : Matrix n n ℂ) : modularConj ρ a = ρ * a * ρ⁻¹ := rfl

/-! ## T2 — exact KMS is trace cyclicity -/

/-- **Finite-dimensional KMS identity.** For any invertible density `ρ`, the state
`φ = Tr(ρ ·)` satisfies `φ(ab) = φ(b · Δ(a))` with `Δ(a) = ρ a ρ⁻¹` — *exactly*, for all `a, b`,
with no analytic continuation. This is the finite-dim collapse of the KMS boundary condition to
pure trace cyclicity.

The hypothesis is bare invertibility of `ρ` (`IsUnit ρ.det`); positivity is what makes `φ` a
*state*, and enters downstream, not here. -/
theorem trace_kms {ρ : Matrix n n ℂ} (hρ : IsUnit ρ.det) (a b : Matrix n n ℂ) :
    stateOf ρ (a * b) = stateOf ρ (b * modularConj ρ a) := by
  simp only [stateOf_apply, modularConj_apply]
  calc (ρ * (a * b)).trace
      = (b * (ρ * a)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((ρ * b * ρ) * a * ρ⁻¹).trace := by
        rw [Matrix.trace_mul_comm ((ρ * b * ρ) * a) ρ⁻¹]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul ρ hρ]
        simp [Matrix.mul_assoc]
    _ = (ρ * (b * (ρ * a * ρ⁻¹))).trace := by
        simp [Matrix.mul_assoc]

/-- The KMS identity for the Gibbs state itself — the equilibrium property of the constructed
equilibrium. -/
theorem gibbs_trace_kms [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (a b : Matrix n n ℂ) :
    stateOf (gibbs hH β) (a * b)
      = stateOf (gibbs hH β) (b * modularConj (gibbs hH β) a) :=
  trace_kms (Matrix.isUnit_iff_isUnit_det _ |>.mp (gibbs_posDef hH β).isUnit) a b

/-! ## T3 — uniqueness on a full matrix block

The precise finite-dimensional statement of "no phase transition below the limit": at fixed `(ρ)` the
KMS condition pins the state up to normalization, so the KMS state space of a full block is a
singleton at *every* `β`. Phase coexistence needs the infinite-volume limit. -/

/-- **KMS is an intertwining relation.** The KMS identity for the functional `Tr(F ·)` against
the twist `Δ = modularConj ρ` is *equivalent* to the algebraic relation `F a = ρ a ρ⁻¹ F` for all
`a`. Trace-pairing nondegeneracy (`Matrix.ext_iff_trace_mul_right`) is the whole proof — no
invertibility of `ρ` is needed for this step. -/
theorem kms_iff_intertwines {ρ F : Matrix n n ℂ} :
    (∀ a b : Matrix n n ℂ, stateOf F (a * b) = stateOf F (b * modularConj ρ a))
      ↔ ∀ a : Matrix n n ℂ, F * a = ρ * a * ρ⁻¹ * F := by
  simp only [stateOf_apply, modularConj_apply]
  constructor
  · intro h a
    rw [Matrix.ext_iff_trace_mul_right]
    intro b
    rw [Matrix.mul_assoc F a b, h a b, ← Matrix.mul_assoc F b, Matrix.trace_mul_cycle]
  · intro h a b
    rw [← Matrix.mul_assoc F a b, h a, ← Matrix.mul_assoc F b, Matrix.trace_mul_cycle,
      Matrix.trace_mul_cycle]

/-- A matrix commuting with everything is a scalar. -/
theorem eq_scalar_of_central {C : Matrix n n ℂ} (hC : ∀ a : Matrix n n ℂ, C * a = a * C) :
    ∃ c : ℂ, C = c • (1 : Matrix n n ℂ) := by
  obtain ⟨c, hc⟩ :=
    Matrix.mem_range_scalar_of_commute_single (M := C) fun i j _ => (hC (Matrix.single i j 1)).symm
  exact ⟨c, by rw [← hc]; simp [Matrix.smul_one_eq_diagonal]⟩

/-- **T3 — uniqueness of the KMS state on a full matrix block.** A state `Tr(F ·)` satisfying the
KMS condition for the modular twist of an invertible density `ρ`, and normalized to the same
trace, *is* `Tr(ρ ·)`. So at finite dimension the KMS state space of a full block is a singleton
at **every** `β`: type I, no phase coexistence, no phase
transition. Anything satisfying the KMS condition equals the explicit density. -/
theorem kms_unique {ρ F : Matrix n n ℂ} (hρ : IsUnit ρ.det) (hρtr : ρ.trace = 1)
    (hFtr : F.trace = 1)
    (hF : ∀ a b : Matrix n n ℂ, stateOf F (a * b) = stateOf F (b * modularConj ρ a)) :
    F = ρ := by
  have hint := kms_iff_intertwines.mp hF
  -- `C = ρ⁻¹ F` is central, hence scalar
  have hcentral : ∀ a : Matrix n n ℂ, (ρ⁻¹ * F) * a = a * (ρ⁻¹ * F) := by
    intro a
    rw [Matrix.mul_assoc, hint a]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul ρ hρ, Matrix.one_mul]
  obtain ⟨c, hc⟩ := eq_scalar_of_central hcentral
  -- hence `F = c • ρ`
  have hFc : F = c • ρ := by
    have : ρ * (ρ⁻¹ * F) = ρ * (c • (1 : Matrix n n ℂ)) := by rw [hc]
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv ρ hρ, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at this
  -- and the trace normalization forces `c = 1`
  have hc1 : c = 1 := by
    have := hFtr
    rw [hFc, Matrix.trace_smul, smul_eq_mul, hρtr, mul_one] at this
    exact this
  rw [hFc, hc1, one_smul]

/-- The Gibbs state is the **unique** KMS state at `(H, β)` on a full matrix block. -/
theorem gibbs_unique [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    {F : Matrix n n ℂ} (hFtr : F.trace = 1)
    (hF : ∀ a b : Matrix n n ℂ,
      stateOf F (a * b) = stateOf F (b * modularConj (gibbs hH β) a)) :
    F = gibbs hH β :=
  kms_unique (Matrix.isUnit_iff_isUnit_det _ |>.mp (gibbs_posDef hH β).isUnit)
    (gibbs_trace_one hH β) hFtr hF

end SpectralArithmetic.FiniteDim
