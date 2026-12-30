import SpectralArithmetic.FiniteDim.MatrixLog

/-! # Umegaki — relative entropy at finite dimension

At finite dimension Araki's relative entropy collapses to Umegaki's formula
`S(ρ‖σ) = Tr ρ (log ρ − log σ)` — a trace of matrices, no relative modular operator, no
unbounded `log Δ`. This file defines it, shows that the trace is real (so that taking `.re` loses
nothing), and proves the **free-energy identity**

`S(ρ‖ρ_β) = β·(E(ρ) − F_β) − S_vN(ρ)`:

the divergence from equilibrium *is* the free-energy excess. Its whole content is
`MatrixLog.matLog_gibbs` (`log ρ_β` affine in `H`); everything else is trace linearity.

Convention (as in `MatrixLog`): `umegaki` takes bare matrices, with `PosDef`/`IsHermitian`/trace
hypotheses threaded through the *theorems* rather than baked into the definition. This keeps
`umegaki ρ σ` a plain `ℝ`-valued function, so it can appear in inequalities without transporting
proofs.

Nonnegativity (Klein's inequality) is in `KleinInequality.lean`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The trace is real

`umegaki` takes a real part. That loses nothing, because the imaginary part vanishes: the trace of a
product of two Hermitian matrices is real. -/

omit [DecidableEq n] in
/-- The trace of a product of Hermitian matrices is real. -/
theorem trace_mul_im_eq_zero {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 := by
  have h : (starRingEnd ℂ) ((A * B).trace) = (A * B).trace := by
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h

omit [DecidableEq n] in
/-- A Hermitian-pair trace, reified as a real number. -/
theorem trace_mul_eq_ofReal {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((((A * B).trace).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [trace_mul_im_eq_zero hA hB])

/-! ## The Umegaki divergence and its thermodynamic companions -/

/-- **Umegaki relative entropy** `S(ρ‖σ) = Tr ρ(log ρ − log σ)`. The real part loses nothing:
see `umegaki_eq_trace`. -/
noncomputable def umegaki (ρ σ : Matrix n n ℂ) : ℝ :=
  ((ρ * (matLog ρ - matLog σ)).trace).re

/-- **von Neumann entropy** `S_vN(ρ) = −Tr ρ log ρ`. -/
noncomputable def vnEntropy (ρ : Matrix n n ℂ) : ℝ := -((ρ * matLog ρ).trace).re

/-- **Mean energy** `E(ρ) = Tr ρH`. -/
noncomputable def energy (ρ H : Matrix n n ℂ) : ℝ := ((ρ * H).trace).re

/-- **Free energy** `F_β = −(1/β)·log Z(β)`. -/
noncomputable def freeEnergy {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) : ℝ :=
  -(1 / β) * Real.log (Z hH β)

/-- The defining trace is real, so `umegaki` loses nothing. -/
theorem umegaki_eq_trace {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (ρ * (matLog ρ - matLog σ)).trace = ((umegaki ρ σ : ℝ) : ℂ) :=
  trace_mul_eq_ofReal hρ ((matLog_isHermitian ρ).sub (matLog_isHermitian σ))

@[simp] theorem umegaki_self (ρ : Matrix n n ℂ) : umegaki ρ ρ = 0 := by
  simp [umegaki]

/-! ## The free-energy identity -/

/-- **`S(ρ‖ρ_β) = β·(E(ρ) − F_β) − S_vN(ρ)`.**

The divergence of a state from equilibrium is exactly its free-energy excess. Here `Z` (hence `F_β`) is the
`Gibbs.lean` partition function, `E` and `S_vN` are traces
against the same `ρ`, and the only input is that `log ρ_β` is affine in `H`
(`MatrixLog.matLog_gibbs`).

Hypotheses are exactly what is used: `ρ` Hermitian with unit trace (a state), `H` Hermitian,
`β ≠ 0` (the `1/β` in `F_β`). Positivity of `ρ` is *not* needed — `matLog ρ` appears only
inside `S_vN(ρ)` on both sides, so the identity holds for whatever `cfc Real.log ρ` is. -/
theorem umegaki_gibbs_eq_free_energy [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : β ≠ 0) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hρtr : ρ.trace = 1) :
    umegaki ρ (gibbs hH β) = β * (energy ρ H - freeEnergy hH β) - vnEntropy ρ := by
  have hE : (ρ * H).trace = ((energy ρ H : ℝ) : ℂ) := trace_mul_eq_ofReal hρ hH
  -- `Tr (ρ · log ρ_β) = −β·E(ρ) − log Z`
  have hlog : (ρ * matLog (gibbs hH β)).trace
      = (((-β) * energy ρ H - Real.log (Z hH β) : ℝ) : ℂ) := by
    rw [matLog_gibbs hH β, Matrix.mul_sub, Matrix.trace_sub, mul_smul_comm, mul_smul_comm,
      Matrix.mul_one,
      show ((-β) • (ρ * H)).trace = (-β) • (ρ * H).trace from Matrix.trace_smul _ _,
      show ((Real.log (Z hH β)) • ρ).trace = (Real.log (Z hH β)) • ρ.trace from
        Matrix.trace_smul _ _,
      hE, hρtr, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [umegaki, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hlog, freeEnergy, vnEntropy]
  simp only [Complex.ofReal_re]
  field_simp
  ring

/-- **`F = E − T·S` at the Gibbs state**, with `T = 1/β` — the thermodynamic identity, *derived*
rather than posited: it is the free-energy identity read at `ρ = ρ_β`, where the divergence
vanishes (`umegaki_self`). A sign-level sanity check on everything above. -/
theorem gibbs_free_energy_eq [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : β ≠ 0) :
    freeEnergy hH β = energy (gibbs hH β) H - (1 / β) * vnEntropy (gibbs hH β) := by
  have h := umegaki_gibbs_eq_free_energy hH hβ (gibbs_isHermitian hH β) (gibbs_trace_one hH β)
  rw [umegaki_self] at h
  field_simp at h ⊢
  linarith [h]

end SpectralArithmetic.FiniteDim
