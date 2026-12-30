import SpectralArithmetic.FiniteDim.Umegaki

/-! # KleinInequality — nonnegativity of the Umegaki divergence

`0 ≤ S(ρ‖σ)` for states `ρ, σ`. The route:
write `ρ = U diag(p) U*` and `log σ = V diag(log q) V*`, and let `W = U*V` be the unitary
intertwining the two eigenbases. Then

* `Tr(ρ log ρ) = ∑ᵢ pᵢ log pᵢ` — one eigenbasis, no kernel (`trace_mul_matLog_self`);
* `Tr(ρ log σ) = ∑ᵢ∑ⱼ pᵢ log qⱼ Dᵢⱼ` with `Dᵢⱼ = ‖Wᵢⱼ‖²` (`trace_mul_matLog_cross`);
* `D` is **doubly stochastic** — both marginals are `1`, because `W` is unitary
  (`sum_transKernel_row`, `sum_transKernel_col`).

Row-stochasticity lets the first sum absorb a `∑ⱼ Dᵢⱼ`, so the divergence becomes the single
double sum `∑ᵢⱼ Dᵢⱼ · pᵢ(log pᵢ − log qⱼ)`, and the whole inequality reduces to the **scalar**
statement `p − q ≤ p(log p − log q)` (`sub_le_mul_log_sub_log`, i.e. `log x ≤ x − 1` at
`x = q/p`). Summing that entrywise against the nonnegative kernel and using *both* marginals
gives `∑ᵢ pᵢ − ∑ⱼ qⱼ = 1 − 1 = 0`.

Note what is **not** needed: no Jensen/concavity step inside each row (the usual textbook route
via `∑ⱼ Dᵢⱼ log qⱼ ≤ log ∑ⱼ Dᵢⱼ qⱼ`), no doubly-stochastic-matrix theory, no operator
convexity. The pointwise inequality is strong enough.

The equality case `S(ρ‖σ) = 0 ↔ ρ = σ` is `umegaki_eq_zero_iff` in `KleinEquality.lean`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The scalar core

The entire inequality rests on one line of calculus: `log x ≤ x − 1` at `x = q/p`. -/

/-- **`p − q ≤ p(log p − log q)`** for positive `p, q` — the scalar Gibbs inequality, and the
only analysis in this file. Equivalent to `Real.log_le_sub_one_of_pos` at `x = q/p`; the same
content as Mathlib's `InformationTheory.klFun` nonnegativity, stated in the two-variable form
the double sum consumes. -/
theorem sub_le_mul_log_sub_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hp.le
  have hpq : p * (q / p) = q := by field_simp
  rw [mul_sub, mul_sub, hpq, mul_one] at h2
  linarith

/-! ## The intertwiner and its transition kernel -/

/-- The unitary `W = U*V` carrying `σ`'s eigenbasis to `ρ`'s. All two-eigenbasis bookkeeping in
this file is bookkeeping about `W`. -/
noncomputable def eigenIntertwiner {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) : Matrix n n ℂ :=
  star (hρ.eigenvectorUnitary : Matrix n n ℂ) * (hσ.eigenvectorUnitary : Matrix n n ℂ)

/-- **The transition kernel** `Dᵢⱼ = ‖Wᵢⱼ‖²` between the two eigenbases: the probability, in the
Born sense, of `σ`'s `j`-th eigenvector under `ρ`'s `i`-th. Doubly stochastic
(`sum_transKernel_row`/`_col`), which is the only property used. -/
noncomputable def transKernel {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (i j : n) : ℝ := Complex.normSq (eigenIntertwiner hρ hσ i j)

theorem transKernel_nonneg {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (i j : n) : 0 ≤ transKernel hρ hσ i j := Complex.normSq_nonneg _

theorem eigenIntertwiner_mem_unitary {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) : eigenIntertwiner hρ hσ ∈ unitary (Matrix n n ℂ) :=
  mul_mem (Unitary.star_mem hρ.eigenvectorUnitary.2) hσ.eigenvectorUnitary.2

/-! ### Double stochasticity

Both marginals of `‖Wᵢⱼ‖²` are `1`, for the same reason and by the same two lines: the two
unitarity identities `W W* = 1` and `W* W = 1` read on the diagonal. -/

/-- Row marginal: `∑ⱼ ‖Wᵢⱼ‖² = 1`, from `W W* = 1`. -/
theorem sum_normSq_row {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h : (W * star W) i i = 1 := by
    rw [Unitary.mul_star_self_of_mem hW, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h
  have hc : ∑ j, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj]
  exact_mod_cast hc

/-- Column marginal: `∑ᵢ ‖Wᵢⱼ‖² = 1`, from `W* W = 1`. -/
theorem sum_normSq_col {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  have h : (star W * W) j j = 1 := by
    rw [Unitary.star_mul_self_of_mem hW, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h
  have hc : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.star_apply, RCLike.star_def, Complex.normSq_eq_conj_mul_self]
  exact_mod_cast hc

theorem sum_transKernel_row {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (i : n) : ∑ j, transKernel hρ hσ i j = 1 :=
  sum_normSq_row (eigenIntertwiner_mem_unitary hρ hσ) i

theorem sum_transKernel_col {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (j : n) : ∑ i, transKernel hρ hσ i j = 1 :=
  sum_normSq_col (eigenIntertwiner_mem_unitary hρ hσ) j

/-! ## The two-eigenbasis trace expansion

`trace_diagonal_conj` is the entrywise computation;
`trace_cfc_mul_cfc` is that computation applied to a pair of spectral triple products, after
cycling one unitary through the trace. -/

/-- `Tr(diag(dp) · W · diag(dq) · W*) = ∑ᵢⱼ dpᵢ dqⱼ ‖Wᵢⱼ‖²` — the entrywise core. -/
theorem trace_diagonal_conj (dp dq : n → ℂ) (W : Matrix n n ℂ) :
    (diagonal dp * W * diagonal dq * star W).trace
      = ∑ i, ∑ j, dp i * dq j * Complex.normSq (W i j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply, RCLike.star_def,
    ← Complex.mul_conj]
  ring

/-- **The two-eigenbasis expansion.** `Tr(f(ρ) g(σ)) = ∑ᵢⱼ f(pᵢ) g(qⱼ) Dᵢⱼ`: the trace of a
product of two functional calculi is the double spectral sum weighted by the transition kernel.
Everything about the cross term in `umegaki` comes from here. -/
theorem trace_cfc_mul_cfc {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (f g : ℝ → ℝ) :
    (cfc f ρ * cfc g σ).trace
      = ∑ i, ∑ j, ((f (hρ.eigenvalues i) * g (hσ.eigenvalues j)
          * transKernel hρ hσ i j : ℝ) : ℂ) := by
  have hstar : star (eigenIntertwiner hρ hσ)
      = star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ) := by
    simp [eigenIntertwiner, Matrix.star_mul]
  rw [hρ.cfc_eq f, hσ.cfc_eq g, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
    show ((hρ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hρ.eigenvalues)
        * star (hρ.eigenvectorUnitary : Matrix n n ℂ))
        * ((hσ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hσ.eigenvalues)
        * star (hσ.eigenvectorUnitary : Matrix n n ℂ))
      = (hρ.eigenvectorUnitary : Matrix n n ℂ) *
          (diagonal (RCLike.ofReal ∘ f ∘ hρ.eigenvalues)
            * star (hρ.eigenvectorUnitary : Matrix n n ℂ)
            * (hσ.eigenvectorUnitary : Matrix n n ℂ)
            * diagonal (RCLike.ofReal ∘ g ∘ hσ.eigenvalues)
            * star (hσ.eigenvectorUnitary : Matrix n n ℂ)) from by simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show (diagonal (RCLike.ofReal ∘ f ∘ hρ.eigenvalues)
            * star (hρ.eigenvectorUnitary : Matrix n n ℂ)
            * (hσ.eigenvectorUnitary : Matrix n n ℂ)
            * diagonal (RCLike.ofReal ∘ g ∘ hσ.eigenvalues)
            * star (hσ.eigenvectorUnitary : Matrix n n ℂ))
          * (hρ.eigenvectorUnitary : Matrix n n ℂ)
      = diagonal (RCLike.ofReal ∘ f ∘ hρ.eigenvalues) * eigenIntertwiner hρ hσ
          * diagonal (RCLike.ofReal ∘ g ∘ hσ.eigenvalues) * star (eigenIntertwiner hρ hσ) from by
        rw [hstar, eigenIntertwiner]; simp [Matrix.mul_assoc],
    trace_diagonal_conj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [transKernel]

/-! ## The two traces of `umegaki` -/

/-- `Tr(ρ log ρ) = ∑ᵢ pᵢ log pᵢ` — one eigenbasis, so no kernel appears. Route: `ρ · log ρ` is a
single functional calculus, `cfc (x ↦ x log x) ρ`, and `Gibbs.trace_cfc` reads its trace off the
spectrum. -/
theorem trace_mul_matLog_self {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (ρ * matLog ρ).trace
      = ((∑ i, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  have hsa : IsSelfAdjoint ρ := Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian
  have h1 : ρ * matLog ρ = cfc (fun x : ℝ => x * Real.log x) ρ := by
    rw [matLog, cfc_mul (fun x : ℝ => x) Real.log ρ (by fun_prop)
      (continuousOn_log_spectrum hρ), cfc_id' ℝ ρ]
  rw [h1, trace_cfc hρ.isHermitian, Complex.ofReal_sum]

/-- `Tr(ρ log σ) = ∑ᵢⱼ pᵢ log qⱼ Dᵢⱼ` — the cross term, where the second eigenbasis enters and
the transition kernel is born. -/
theorem trace_mul_matLog_cross {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    (ρ * matLog σ).trace
      = ((∑ i, ∑ j, hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j)
            * transKernel hρ.isHermitian hσ.isHermitian i j : ℝ) : ℂ) := by
  have hsa : IsSelfAdjoint ρ := Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian
  have h1 : ρ * matLog σ = cfc (fun x : ℝ => x) ρ * cfc Real.log σ := by
    rw [cfc_id' ℝ ρ, matLog]
  rw [h1, trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_sum _ _).symm

/-! ## The divergence as a single double sum, and the theorem -/

/-- `S(ρ‖σ) = ∑ᵢ pᵢ log pᵢ − ∑ᵢⱼ pᵢ log qⱼ Dᵢⱼ`: the Umegaki divergence in pure spectral data.
Realness is free here — both traces are already `ofReal`. -/
theorem umegaki_eq_spectral {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    umegaki ρ σ
      = (∑ i, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i))
        - ∑ i, ∑ j, hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j)
            * transKernel hρ.isHermitian hσ.isHermitian i j := by
  rw [umegaki, Matrix.mul_sub, Matrix.trace_sub, trace_mul_matLog_self hρ,
    trace_mul_matLog_cross hρ hσ, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]

/-- **Klein's inequality / nonnegativity of relative entropy: `0 ≤ S(ρ‖σ)`.**

For any two states (positive definite, unit trace) the Umegaki divergence is nonnegative — the
statement that makes `umegaki` a *divergence* at all, and what the free-energy variational
principle rests on.

Proof shape: row-stochasticity of `D` rewrites the first spectral sum as a double sum, the
scalar inequality `sub_le_mul_log_sub_log` is applied under the nonnegative kernel entrywise,
and the two marginals collapse the bound to `Tr ρ − Tr σ = 1 − 1 = 0`.

The equality case `S(ρ‖σ) = 0 ↔ ρ = σ` is proved in
`FiniteDim/KleinEquality.lean` (`umegaki_eq_zero_iff`), which reuses this file's kernel and
marginals unchanged. Together the two make `umegaki` a genuine divergence. -/
theorem umegaki_nonneg {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) : 0 ≤ umegaki ρ σ := by
  set p := hρ.isHermitian.eigenvalues with hp
  set q := hσ.isHermitian.eigenvalues with hq
  set D := transKernel hρ.isHermitian hσ.isHermitian with hD
  -- the eigenvalue data: positive, summing to one
  have hppos : ∀ i, 0 < p i := fun i => hρ.eigenvalues_pos i
  have hqpos : ∀ j, 0 < q j := fun j => hσ.eigenvalues_pos j
  have hpsum : ∑ i, p i = 1 := by
    have h := hρ.isHermitian.trace_eq_sum_eigenvalues (𝕜 := ℂ)
    rw [hρtr] at h
    have h2 : ((∑ i, p i : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_sum]; exact h.symm
    exact Complex.ofReal_eq_one.mp h2
  have hqsum : ∑ j, q j = 1 := by
    have h := hσ.isHermitian.trace_eq_sum_eigenvalues (𝕜 := ℂ)
    rw [hσtr] at h
    have h2 : ((∑ j, q j : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_sum]; exact h.symm
    exact Complex.ofReal_eq_one.mp h2
  -- absorb a row marginal into the first sum, so both terms are double sums
  have habsorb : ∑ i, p i * Real.log (p i)
      = ∑ i, ∑ j, D i j * (p i * Real.log (p i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_transKernel_row, one_mul]
  rw [umegaki_eq_spectral hρ hσ, habsorb, ← Finset.sum_sub_distrib]
  -- entrywise: D i j * (p i − q j) ≤ D i j * (p i log p i − p i log q j)
  have hle : ∑ i, ∑ j, D i j * (p i - q j)
      ≤ ∑ i, ((∑ j, D i j * (p i * Real.log (p i)))
          - ∑ j, p i * Real.log (q j) * D i j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hscalar := sub_le_mul_log_sub_log (hppos i) (hqpos j)
    have hDnn : 0 ≤ D i j := transKernel_nonneg _ _ i j
    nlinarith [mul_le_mul_of_nonneg_left hscalar hDnn]
  -- the marginals collapse the lower bound to Tr ρ − Tr σ = 0
  have hzero : ∑ i, ∑ j, D i j * (p i - q j) = 0 := by
    have h1 : ∑ i, ∑ j, D i j * p i = 1 := by
      have : ∀ i, ∑ j, D i j * p i = p i := fun i => by
        rw [← Finset.sum_mul, sum_transKernel_row, one_mul]
      rw [Finset.sum_congr rfl fun i _ => this i, hpsum]
    have h2 : ∑ i, ∑ j, D i j * q j = 1 := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, D i j * q j = q j := fun j => by
        rw [← Finset.sum_mul, sum_transKernel_col, one_mul]
      rw [Finset.sum_congr rfl fun j _ => this j, hqsum]
    calc ∑ i, ∑ j, D i j * (p i - q j)
        = (∑ i, ∑ j, D i j * p i) - ∑ i, ∑ j, D i j * q j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h1, h2, sub_self]
  linarith [hzero ▸ hle]

/-! ## Consequences

Two corollaries. The first is a vacuity check: the hypotheses of `umegaki_nonneg` are satisfied by
the Gibbs states of `Gibbs.lean`. The second is the Gibbs variational principle. -/

/-- **Non-vacuity.** The Gibbs states of any two Hamiltonians at any two temperatures satisfy the
hypotheses of `umegaki_nonneg` — `gibbs_posDef` and `gibbs_trace_one` supply them
directly. -/
theorem umegaki_gibbs_nonneg [Nonempty n] {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (β γ : ℝ) : 0 ≤ umegaki (gibbs hH β) (gibbs hK γ) :=
  umegaki_nonneg (gibbs_posDef hH β) (gibbs_posDef hK γ) (gibbs_trace_one hH β)
    (gibbs_trace_one hK γ)

/-- **The Gibbs variational principle: `F_β ≤ E(ρ) − T·S_vN(ρ)` for every state `ρ`**, with
`T = 1/β`.

This is a *derivation*, not a definition: the free-energy identity (`Umegaki.lean`) says the
divergence from equilibrium equals the free-energy excess, and `umegaki_nonneg`
says that divergence is nonnegative — so the equilibrium free energy is a genuine **minimum** of
the free-energy functional over states, attained at `ρ_β` (where `gibbs_free_energy_eq` gives
equality). The thermodynamic content of "the Gibbs state is the equilibrium state", with no
variational calculus anywhere.

The minimizer is unique: `freeEnergy_eq_iff_gibbs` (`KleinEquality.lean`) shows that equality holds
exactly at `ρ = gibbs hH β`. -/
theorem freeEnergy_le_of_state [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace = 1) :
    freeEnergy hH β ≤ energy ρ H - (1 / β) * vnEntropy ρ := by
  have hid := umegaki_gibbs_eq_free_energy hH hβ.ne' hρ.isHermitian hρtr
  have hnn : 0 ≤ umegaki ρ (gibbs hH β) :=
    umegaki_nonneg hρ (gibbs_posDef hH β) hρtr (gibbs_trace_one hH β)
  rw [hid] at hnn
  have : 0 ≤ (1 / β) * (β * (energy ρ H - freeEnergy hH β) - vnEntropy ρ) :=
    mul_nonneg (by positivity) hnn
  rw [mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hβ.ne', one_mul] at this
  rw [one_div]
  linarith

end SpectralArithmetic.FiniteDim
