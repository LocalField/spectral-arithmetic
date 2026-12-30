import SpectralArithmetic.FiniteDim.Gibbs

/-! # MatrixLog — the logarithm of a positive definite density

`matLog` is the continuous functional calculus applied to `Real.log`. It is well behaved exactly
because a `PosDef` matrix has strictly positive eigenvalues (`PosDef.eigenvalues_pos`), so `log`
is continuous on the spectrum — the one hypothesis every lemma here threads.

Convention: `matLog` is built with the
**generic** `cfc`, not `IsHermitian.cfc`, so that `cfc_comp` / `cfc_smul` / `cfc_sub` apply
directly; `Gibbs.trace_cfc` is the bridge back to eigenvalue sums when a trace is needed.

The main result is `matLog_gibbs`: `log ρ_β = −β·H − (log Z)·1`, i.e. the Gibbs state's
logarithm is *affine in the Hamiltonian*. That single identity is what turns the Umegaki
divergence into the free-energy identity of `Umegaki.lean`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mathlib's `cfc_smul` family asks for `IsScalarTower S R A`; at `S = R = ℝ` over
`A = Matrix n n ℂ` instance search does not find it (the `SMulZeroClass` path taken by the
statement does not meet `IsScalarTower.left`). It is `mul_smul`, supplied locally rather than
globally so nothing leaks out of this file. -/
local instance realScalarTowerMatrix : IsScalarTower ℝ ℝ (Matrix n n ℂ) :=
  ⟨fun x y z => mul_smul x y z⟩

/-- **Matrix logarithm** of a positive definite density, via the continuous functional calculus.
Positivity is what makes it total: `log` is continuous on `spectrum ℝ ρ ⊆ (0, ∞)`. -/
noncomputable def matLog (ρ : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log ρ

/-- The logarithm of a Hermitian matrix is Hermitian. -/
theorem matLog_isHermitian (ρ : Matrix n n ℂ) : (matLog ρ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc

/-- `Tr (log ρ) = ∑ᵢ log λᵢ`. -/
theorem trace_matLog {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (matLog ρ).trace = ∑ i, ((Real.log (hρ.eigenvalues i) : ℝ) : ℂ) :=
  trace_cfc hρ Real.log

/-! ## Continuity side conditions

`Real.log` is continuous away from `0`; on the spectrum of a `PosDef` matrix that is automatic,
but `cfc_tac`/`fun_prop` cannot see it, so it is packaged once here and reused. -/

/-- The spectrum of a positive definite matrix avoids `0`. -/
theorem spectrum_subset_compl_zero {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    spectrum ℝ ρ ⊆ {(0 : ℝ)}ᶜ := by
  intro x hx
  have : 0 < x := hρ.isStrictlyPositive.spectrum_pos hx
  simpa using this.ne'

/-- `Real.log` is continuous on the spectrum of a positive definite matrix. -/
theorem continuousOn_log_spectrum {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    ContinuousOn Real.log (spectrum ℝ ρ) :=
  Real.continuousOn_log.mono (spectrum_subset_compl_zero hρ)

/-! ## The Gibbs logarithm is affine in `H` -/

/-- **`log ρ_β = −β·H − (log Z)·1`.** The Gibbs state's logarithm is affine in the Hamiltonian —
the finite-dimensional statement that the modular Hamiltonian *is* the Hamiltonian, up to the
free-energy constant. Everything in `Umegaki.lean` is a corollary of this one line. -/
theorem matLog_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    matLog (gibbs hH β) = (-β) • H - (Real.log (Z hH β)) • (1 : Matrix n n ℂ) := by
  have hHsa : IsSelfAdjoint H := Matrix.isHermitian_iff_isSelfAdjoint.mp hH
  have hZ : 0 < Z hH β := Z_pos hH β
  -- rewrite the Gibbs density as a single functional calculus
  have hg : gibbs hH β = cfc (fun x : ℝ => (Z hH β)⁻¹ * Real.exp (-β * x)) H := by
    rw [gibbs, ← cfc_const_mul (Z hH β)⁻¹ (fun x : ℝ => Real.exp (-β * x)) H]
  -- the composite `log ∘ (Z⁻¹ · exp (−β ·))` is the affine function `−β x − log Z`
  have hcomp : (Real.log ∘ fun x : ℝ => (Z hH β)⁻¹ * Real.exp (-β * x))
      = fun x : ℝ => (-β) * x - Real.log (Z hH β) := by
    funext x
    rw [Function.comp_apply, Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_exp]
    ring
  rw [matLog, hg, ← cfc_comp Real.log (fun x : ℝ => (Z hH β)⁻¹ * Real.exp (-β * x)) H hHsa
      (by
        apply Real.continuousOn_log.mono
        rintro y ⟨x, -, rfl⟩
        have : 0 < (Z hH β)⁻¹ * Real.exp (-β * x) := by positivity
        simpa using this.ne')
      (by fun_prop),
    hcomp, cfc_sub _ _ H (by fun_prop) (by fun_prop), cfc_const _ _ hHsa]
  congr 1
  · exact cfc_const_mul_id (-β) H hHsa
  · simp [Algebra.algebraMap_eq_smul_one]

end SpectralArithmetic.FiniteDim
