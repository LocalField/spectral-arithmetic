import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! # Abstract Hecke families

`IsHeckeFamily T` packages the algebraic Hecke relations on an `ℕ`-indexed family of
linear endomorphisms `T : ℕ → V →ₗ[𝕜] V`:
* commutativity across indices,
* multiplicativity on coprime indices,
* `T 1 = id`.

It is an abstract structure. No concrete Hecke operators are constructed here.

* `hecke_equivariance_extend`: a map that commutes with `T p` for every prime power index commutes with
  every `T n`.
* `jointHeckeEigenspace`: the joint eigenspaces, preserved by every map that commutes with the family.
* `joint_hecke_eigenspace_decomp`: a self-adjoint family on a finite-dimensional real inner product space
  decomposes it into joint eigenspaces.
-/

namespace SpectralArithmetic

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Abstract Hecke family: an `ℕ`-indexed family of commuting linear endomorphisms
that is multiplicative on coprime indices, with `T 1 = id`, over any field `𝕜`. -/
class IsHeckeFamily (T : ℕ → V →ₗ[𝕜] V) : Prop where
  /-- Different Hecke operators commute. -/
  commute : ∀ m n, (T m).comp (T n) = (T n).comp (T m)
  /-- Multiplicative on coprime indices (the core Hecke relation). -/
  mul_coprime : ∀ m n, Nat.Coprime m n → T (m * n) = (T m).comp (T n)
  /-- Identity at 1. -/
  one_eq_id : T 1 = LinearMap.id

/-- **Equivariance extension.** If an evolution map `U` commutes with `T` at every prime
*power* `p^k`, it commutes with `T` at every *positive* index `n`.

The hypothesis is at prime powers, not just primes, and the conclusion is for `0 < n`, and both
are necessary for a *general* `IsHeckeFamily`: `T 0` is unconstrained, and the coprime-only
`mul_coprime` cannot split a prime power, so `T (p^k)` is genuinely not determined by `T p`. The
extension to all positive `n` then follows from `mul_coprime` on the coprime prime-power
factorization of `n`.

(For a family that is multiplicative on *all* indices, commutation at the primes already suffices, since then
`T (p^k)` is a power of `T p`.)

Proof: `Nat.recOnPosPrimePosCoprime`. The prime-power case is the hypothesis; `n = 1` is
`one_eq_id`; the coprime step splits `T (a*b) = (T a).comp (T b)` and commutes each factor. -/
theorem hecke_equivariance_extend
    (T : ℕ → V →ₗ[𝕜] V) [IsHeckeFamily T]
    (U : V →ₗ[𝕜] V)
    (h_primePow : ∀ p k, Nat.Prime p → 0 < k → (T (p ^ k)).comp U = U.comp (T (p ^ k))) :
    ∀ n, 0 < n → (T n).comp U = U.comp (T n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => intro _; exact h_primePow p k hp hk
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp only [IsHeckeFamily.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  | coprime a b ha hb hcop hPa hPb =>
      intro _
      rw [IsHeckeFamily.mul_coprime (T := T) a b hcop, LinearMap.comp_assoc, hPb (by omega),
          ← LinearMap.comp_assoc, hPa (by omega), LinearMap.comp_assoc]

/-! ## Joint Hecke Eigenspaces

The joint eigenspace for an eigenvalue tuple `lam` is the intersection
of the per-`p` eigenspaces `eigenspace (T p) (lam p)`. Any `U` that commutes with the family
preserves each joint eigenspace, from commutativity alone. The decomposition of `V` as a direct sum of joint
eigenspaces needs self-adjointness on a finite-dimensional inner product space; it is at the end of the file.
-/

open Module

/-- The joint Hecke eigenspace for an eigenvalue tuple. A vector lies here iff it
is a `lam p`-eigenvector of `T p` for every `p`. -/
def jointHeckeEigenspace (T : ℕ → V →ₗ[𝕜] V) (lam : ℕ → 𝕜) : Submodule 𝕜 V :=
  ⨅ p, End.eigenspace (T p) (lam p)

/-- **Block diagonality.** If `U` commutes with every `T n`,
then `U` preserves each joint Hecke eigenspace as a submodule. -/
theorem hecke_equivariant_preserves_jointEigenspace
    (T : ℕ → V →ₗ[𝕜] V)
    (U : V →ₗ[𝕜] V)
    (h_comm : ∀ n, (T n).comp U = U.comp (T n))
    (lam : ℕ → 𝕜) :
    (jointHeckeEigenspace T lam).map U ≤ jointHeckeEigenspace T lam := by
  rw [Submodule.map_le_iff_le_comap]
  intro w hw
  simp only [Submodule.mem_comap, jointHeckeEigenspace, Submodule.mem_iInf] at hw ⊢
  intro p
  rw [Module.End.mem_eigenspace_iff]
  -- T p (U w) = U (T p w) = U (lam p • w) = lam p • U w
  have hwp : (T p) w = lam p • w := (Module.End.mem_eigenspace_iff).mp (hw p)
  have hcomm := LinearMap.congr_fun (h_comm p) w
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hwp, map_smul]

/-- **Trace non-degeneracy across distinct joint eigenspaces.** A *faithful* (injective) trace
separates nonzero eigenvectors of distinct joint-eigenvalue tuples. Faithfulness is essential:
against a bare `LinearMap` (e.g. `trace_map = 0`) the statement is false. The real content is that
distinct joint eigenspaces meet trivially — a shared nonzero `v` would force `lam1 p = lam2 p` at
every `p` — so their nonzero vectors are distinct, and injectivity then separates the traces.

The proof uses only `sub_smul` and `smul_eq_zero`, so it holds over any field `𝕜`. -/
theorem cyclotomic_trace_nondegenerate
    (T : ℕ → V →ₗ[𝕜] V) [IsHeckeFamily T]
    (trace_map : V →ₗ[𝕜] V) (h_faithful : Function.Injective trace_map)
    (lam1 lam2 : ℕ → 𝕜) (h_distinct : lam1 ≠ lam2)
    (v1 : V) (hv1 : v1 ∈ jointHeckeEigenspace T lam1) (_hnz1 : v1 ≠ 0)
    (v2 : V) (hv2 : v2 ∈ jointHeckeEigenspace T lam2) (hnz2 : v2 ≠ 0) :
    trace_map v1 ≠ trace_map v2 := by
  intro heq
  have hv : v1 = v2 := h_faithful heq
  obtain ⟨p, hp⟩ := Function.ne_iff.mp h_distinct
  simp only [jointHeckeEigenspace, Submodule.mem_iInf] at hv1 hv2
  have e1 : T p v1 = lam1 p • v1 := (Module.End.mem_eigenspace_iff).mp (hv1 p)
  have e2 : T p v2 = lam2 p • v2 := (Module.End.mem_eigenspace_iff).mp (hv2 p)
  rw [hv] at e1
  have key : lam1 p • v2 = lam2 p • v2 := e1.symm.trans e2
  have hzero : (lam1 p - lam2 p) • v2 = 0 := by rw [sub_smul, key, sub_self]
  rcases smul_eq_zero.mp hzero with h | h
  · exact hp (sub_eq_zero.mp h)
  · exact hnz2 h

/-! ### Decomposition into joint eigenspaces

When `V` is a finite-dimensional inner product space and each `T p` is symmetric, joint
diagonalization gives `V = ⊕_λ jointHeckeEigenspace T λ`. This is Mathlib's theorem on commuting families of
symmetric operators, applied to `IsHeckeFamily.commute`.
-/

section JointEigenspaceDecomp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

open Classical in
/-- Joint Hecke eigenspace decomposition for a self-adjoint Hecke family on a finite-dimensional inner
product space. -/
theorem joint_hecke_eigenspace_decomp
    (T : ℕ → W →ₗ[ℝ] W) [IsHeckeFamily T]
    (h_sym : ∀ p, (T p).IsSymmetric) :
    DirectSum.IsInternal (fun lam : ℕ → ℝ => ⨅ p, End.eigenspace (T p) (lam p)) :=
  -- The name is doubled in Mathlib v4.35.0-rc3 (`namespace LinearMap.IsSymmetric`, theorem of the same name).
  LinearMap.IsSymmetric.LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute h_sym
    (fun i j _ => IsHeckeFamily.commute i j)

end JointEigenspaceDecomp

end SpectralArithmetic
