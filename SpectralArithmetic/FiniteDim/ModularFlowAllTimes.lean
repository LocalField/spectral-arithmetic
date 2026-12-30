/-
# The Gibbs state's modular flow at all times: `σ^{ρ_β}_z = σ^H_{βz}`

`ModularFlow.lean` proves the identity at the analytic endpoint `z = −i` (`modularFlow_gibbs_eq_hamFlow`).
This file proves it for every complex `z`.

`modularPow` is built in `ρ_β`'s own `eigenvectorUnitary` and `hamPow` in `H`'s, and the two unitaries are
unrelated choices. That does not matter, because a spectral function of a finite matrix is a **polynomial** in the
matrix: for any `f : ℝ → ℂ`, Lagrange interpolation gives a `p` with `p = f` on the finitely many eigenvalues,
and `U diag(f(dᵢ)) U* = p(U diag(dᵢ) U*)` for **any** unitary `U` (`conj_diagonal_eq_aeval`). So two
diagonalisations of one matrix give the same `f`-image, whatever their bases (`conj_diagonal_comp_eq`).
Applied to `ρ_β = Z⁻¹e^{−βH}`, written once in its own eigenbasis and once in `H`'s (`gibbs_eq_conj_diagonal`):

* `modularPow_gibbs`: `ρ_β^{iz} = e^{−iz log Z} · e^{−i(βz)H}` for every complex `z`;
* `modularFlow_gibbs_eq_hamFlow_all`: `σ^{ρ_β}_z = σ^H_{βz}` for **every** complex `z`;
* `modularFlow_gibbs_eq_hamFlow_real`: the real-time statement, `σ^{ρ_β}_t = σ^H_{βt}`. One unit of modular
  time is `β` units of Hamiltonian time at every `t`. The endpoint theorem is the
  corollary at `z = −i` (the `example` at the end).

The free-energy phase `e^{−iz log Z}` cancels under conjugation, exactly as `Z` did at the endpoint.
-/
import SpectralArithmetic.FiniteDim.ModularFlow
import Mathlib.LinearAlgebra.Lagrange

namespace SpectralArithmetic.FiniteDim

open Matrix Polynomial
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## 1. Spectral functions are polynomials, hence basis-free -/

/-- `p(diag v) = diag(p(vᵢ))`. -/
theorem aeval_diagonal_eq (v : n → ℂ) (p : ℂ[X]) :
    aeval (diagonal v) p = diagonal fun i => p.eval (v i) := by
  have h := aeval_algHom_apply (diagonalAlgHom (n := n) (α := ℂ) ℂ) v p
  simp only [diagonalAlgHom_apply] at h
  rw [h, aeval_pi_apply]
  simp [coe_aeval_eq_eval]

/-- Lagrange: some polynomial agrees with `f` on any finite set of reals. -/
theorem exists_poly_eq_on (s : Finset ℝ) (f : ℝ → ℂ) :
    ∃ p : ℂ[X], ∀ x ∈ s, p.eval (x : ℂ) = f x := by
  classical
  refine ⟨Lagrange.interpolate (s.image fun x : ℝ => (x : ℂ)) id (fun z => f z.re), fun x hx => ?_⟩
  have h := Lagrange.eval_interpolate_at_node (s := s.image fun x : ℝ => (x : ℂ)) (v := id)
    (fun z => f z.re) (Set.injOn_id _) (Finset.mem_image_of_mem _ hx)
  simpa using h

/-- For any unitary `U`, `U diag(f(dᵢ)) U* = p(U diag(dᵢ) U*)` whenever `p = f` on the `dᵢ`. -/
theorem conj_diagonal_eq_aeval (U : unitary (Matrix n n ℂ)) (d : n → ℝ) (f : ℝ → ℂ) (p : ℂ[X])
    (hp : ∀ i, p.eval (d i : ℂ) = f (d i)) :
    Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => f (d i))
      = aeval (Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (d i : ℂ))) p := by
  rw [aeval_algHom_apply, aeval_diagonal_eq]
  exact congrArg _ (congrArg diagonal (funext fun i => (hp i).symm))

/-- **Spectral functions do not see the basis**: two diagonalisations of the same matrix, by unrelated
unitaries, give the same `f`-image. -/
theorem conj_diagonal_comp_eq {U V : unitary (Matrix n n ℂ)} {d e : n → ℝ}
    (h : Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => (d i : ℂ))
      = Unitary.conjStarAlgAut ℂ _ V (diagonal fun i => (e i : ℂ))) (f : ℝ → ℂ) :
    Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => f (d i))
      = Unitary.conjStarAlgAut ℂ _ V (diagonal fun i => f (e i)) := by
  classical
  obtain ⟨p, hp⟩ := exists_poly_eq_on (Finset.univ.image d ∪ Finset.univ.image e) f
  rw [conj_diagonal_eq_aeval U d f p
      (fun i => hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
    conj_diagonal_eq_aeval V e f p
      (fun i => hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), h]

/-! ## 2. The Gibbs state in `H`'s eigenbasis -/

/-- The Gibbs weights `Z⁻¹e^{−βμᵢ}`, indexed by `H`'s eigenvalues. -/
noncomputable def gibbsWeight [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (i : n) : ℝ :=
  (Z hH β)⁻¹ * Real.exp (-β * hH.eigenvalues i)

/-- `ρ_β = V diag(Z⁻¹e^{−βμᵢ}) V*`, with `V` the eigenbasis of `H`. -/
theorem gibbs_eq_conj_diagonal [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbs hH β = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal fun i => (gibbsWeight hH β i : ℂ)) := by
  have hD : (diagonal fun i => (gibbsWeight hH β i : ℂ))
      = (Z hH β)⁻¹ • diagonal (RCLike.ofReal ∘ (fun x : ℝ => Real.exp (-β * x)) ∘ hH.eigenvalues) := by
    ext i j
    by_cases h : i = j <;> simp [h, gibbsWeight, Complex.real_smul]
  rw [hD, gibbs, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, mul_smul_comm, smul_mul_assoc]

/-! ## 3. The modular power and the flow, at every complex time -/

/-- The modular phase of a Gibbs weight splits into the free-energy phase and the Hamiltonian phase at
time `βz`. -/
theorem modularPhase_gibbsWeight [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (z : ℂ)
    (i : n) :
    modularPhase (gibbsWeight hH β i) z
      = Complex.exp (-Complex.I * z * (Real.log (Z hH β) : ℂ)) * hamPhase (hH.eigenvalues i) ((β : ℂ) * z) := by
  have hlog : Real.log (gibbsWeight hH β i) = -Real.log (Z hH β) + -β * hH.eigenvalues i := by
    rw [gibbsWeight, Real.log_mul (inv_ne_zero (Z_ne_zero hH β)) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp]
  rw [modularPhase, hamPhase, hlog, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`ρ_β^{iz} = e^{−iz log Z} · e^{−i(βz)H}`**, for every complex `z`. -/
theorem modularPow_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (z : ℂ) :
    modularPow (gibbs_posDef hH β) z
      = Complex.exp (-Complex.I * z * (Real.log (Z hH β) : ℂ)) • hamPow hH ((β : ℂ) * z) := by
  -- the two diagonalisations of `ρ_β`: its own eigenbasis, and `H`'s
  have h2 : Unitary.conjStarAlgAut ℂ _ (gibbs_posDef hH β).isHermitian.eigenvectorUnitary
        (diagonal fun i => ((gibbs_posDef hH β).isHermitian.eigenvalues i : ℂ))
      = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary (diagonal fun i => (gibbsWeight hH β i : ℂ)) := by
    rw [← gibbs_eq_conj_diagonal]
    exact (gibbs_posDef hH β).isHermitian.spectral_theorem.symm
  rw [modularPow, conj_diagonal_comp_eq h2 (fun x => modularPhase x z), hamPow, ← map_smul, ← diagonal_smul]
  refine congrArg _ (congrArg diagonal (funext fun i => ?_))
  rw [Pi.smul_apply, smul_eq_mul, modularPhase_gibbsWeight]

/-- **`σ^{ρ_β}_z = σ^H_{βz}` for every complex `z`.** The modular flow of the Gibbs state is the
Hamiltonian flow with the clock rescaled by `β`, at all times. -/
theorem modularFlow_gibbs_eq_hamFlow_all [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (z : ℂ) (a : Matrix n n ℂ) :
    modularFlow (gibbs_posDef hH β) z a = hamFlow hH ((β : ℂ) * z) a := by
  have hc : Complex.exp (-Complex.I * z * (Real.log (Z hH β) : ℂ))
      * Complex.exp (-Complex.I * -z * (Real.log (Z hH β) : ℂ)) = 1 := by
    rw [← Complex.exp_add,
      show -Complex.I * z * (Real.log (Z hH β) : ℂ) + -Complex.I * -z * (Real.log (Z hH β) : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [modularFlow, modularPow_gibbs, modularPow_gibbs, hamFlow, show -((β : ℂ) * z) = (β : ℂ) * -z by ring,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]

/-- **Real time**: `σ^{ρ_β}_t = σ^H_{βt}` for every real `t`. -/
theorem modularFlow_gibbs_eq_hamFlow_real [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β t : ℝ)
    (a : Matrix n n ℂ) :
    modularFlow (gibbs_posDef hH β) (t : ℂ) a = hamFlow hH ((β * t : ℝ) : ℂ) a := by
  rw [modularFlow_gibbs_eq_hamFlow_all]
  push_cast
  rfl

/-- The endpoint theorem `modularFlow_gibbs_eq_hamFlow` is the case `z = −i`. -/
example [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (a : Matrix n n ℂ) :
    modularFlow (gibbs_posDef hH β) (-Complex.I) a = hamFlow hH (-Complex.I * (β : ℂ)) a := by
  rw [modularFlow_gibbs_eq_hamFlow_all, mul_comm]

end SpectralArithmetic.FiniteDim
