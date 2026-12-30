import SpectralArithmetic.LehmerLagrangian
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.NormNum.Prime

/-! # Spin structures under Lehmer's matrix mod 2: one fixed, 33 orbits of size 31

**Setting.** `V = 𝔽₂¹⁰` with the standard symplectic form `B` and Lehmer's matrix acting as `A`
(`LehmerLagrangian`). A *spin structure* here is a quadratic refinement of `B`: a function
`q : V → 𝔽₂` with `q(x + y) = q x + q y + B x y` (`IsRefinement`). For a genus-5 surface with
`V = H₁(Σ; 𝔽₂)` these are the spin structures (Johnson's correspondence; that identification is
not formalized here). `A` acts by `q ↦ q ∘ A`. The pushforward `q ↦ q ∘ A⁻¹` is the inverse
permutation and has the same cycle type.

**Proved (standard axioms):**
* `card_refinement`: there are `2¹⁰ = 4⁵ = 1024` refinements.
* `A_pow_31`: `A³¹ = 1`. Cayley–Hamilton with `X³¹ − 1 = L · G` over `𝔽₂`, where `L` is Lehmer's
  polynomial and `G` an explicit degree-21 polynomial. The identity is an integer identity
  `X³¹ − 1 − L·G = 2R`, the same device as `Irreducibility.lehmerPoly_map2`.
* `A_sub_one_injective`: `A − 1` is invertible, because `L(1) = −1` is odd (`lehmerPoly_eval_one`).
* `exists_unique_fixed`: exactly one refinement is fixed by `A`.
* **`lehmer_spin_cycleType`: the induced permutation has cycle type `replicate 33 31`.** It is a
  product of 33 disjoint 31-cycles, and with the fixed point that is `1 + 33·31 = 1024`.

**Route.** `σ³¹ = 1` and `31` is prime, so every cycle has length 31. At most one point is fixed,
by `A − 1` invertible. `1024 ≢ 0 (mod 31)`, so exactly one is fixed and `1023 = 33·31`.

**Scope.** The count depends only on `L` mod 2, which is `f·f*` for a pair of reciprocal
irreducible quintics, and not on Lehmer's number: any symplectic `𝔽₂`-matrix with
this characteristic polynomial gives the same cycle type.
-/

namespace LehmerSpin

open Polynomial LehmerLagrangian

/-! ## `A³¹ = 1` and `A − 1` invertible -/

/-- The degree-21 cofactor: `X³¹ − 1 = L · G` over `𝔽₂`. -/
noncomputable def G : ℤ[X] :=
  X ^ 21 + X ^ 20 + X ^ 19 + X ^ 16 + X ^ 14 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 5
    + X ^ 2 + X + 1

private lemma two_map_zero : ((2 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 := by
  rw [show (2 : ℤ[X]) = C 2 by norm_num, Polynomial.map_C,
      show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, C_0]

/-- `X³¹ − 1 = L · G` over `𝔽₂`, from the integer identity `X³¹ − 1 − L·G = 2R`. -/
theorem X_pow_31_sub_one_map :
    ((X ^ 31 - 1 : ℤ[X])).map (Int.castRingHom (ZMod 2))
      = (lehmerPoly * G).map (Int.castRingHom (ZMod 2)) := by
  have hsub : ((X ^ 31 - 1 : ℤ[X]) - lehmerPoly * G).map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [show (X ^ 31 - 1 : ℤ[X]) - lehmerPoly * G = 2 * (-X ^ 30 - X ^ 29 + X ^ 27 + X ^ 26
          + X ^ 25 + X ^ 24 + X ^ 23 - X ^ 21 - X ^ 20 + X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15
          + X ^ 14 + X ^ 13 - X ^ 11 - X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 - X ^ 2
          - X - 1) by unfold lehmerPoly G; ring,
      Polynomial.map_mul, two_map_zero, zero_mul]
  rwa [Polynomial.map_sub, sub_eq_zero] at hsub

/-- **`A³¹ = 1`**: Cayley–Hamilton against `X³¹ − 1 = L · G`. -/
theorem A_pow_31 : A ^ 31 = 1 := by
  have hCH : aeval A (lehmerPoly.map (Int.castRingHom (ZMod 2))) = 0 := by
    rw [← A_charpoly]; exact A.aeval_self_charpoly
  have h := congrArg (aeval A) X_pow_31_sub_one_map
  rw [Polynomial.map_mul, map_mul, hCH, zero_mul] at h
  simpa [sub_eq_zero] using h

theorem A_bijective : Function.Bijective A := by
  have h30 : A ^ 30 * A = 1 := by rw [← pow_succ, A_pow_31]
  have h30' : A * A ^ 30 = 1 := by rw [← pow_succ', A_pow_31]
  refine ⟨fun x y hxy => ?_, fun y => ⟨(A ^ 30 : Module.End (ZMod 2) V) y, ?_⟩⟩
  · have := congrArg (⇑(A ^ 30 : Module.End (ZMod 2) V)) hxy
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, h30] at this
  · rw [← Module.End.mul_apply, h30', Module.End.one_apply]

/-- `1` is not an eigenvalue: `charpoly(1) = L(1) = −1 ≠ 0` in `𝔽₂`. -/
theorem fixed_vector_eq_zero {x : V} (hx : A x = x) : x = 0 := by
  by_contra hne
  have hev : A.HasEigenvalue 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [one_smul, hx]), hne⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, A_charpoly, IsRoot,
    eval_one_map, Irreducibility.lehmerPoly_eval_one] at hev
  exact absurd hev (by decide)

theorem A_sub_one_surjective : Function.Surjective ⇑(A - 1 : Module.End (ZMod 2) V) := by
  have hinj : Function.Injective ⇑(A - 1 : Module.End (ZMod 2) V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply fixed_vector_eq_zero
    simpa [sub_eq_zero] using hx
  exact LinearMap.injective_iff_surjective.mp hinj

/-- An additive functional invariant under `A` vanishes. -/
theorem invariant_additive_eq_zero (ℓ : V →+ ZMod 2) (h : ∀ x, ℓ (A x) = ℓ x) : ℓ = 0 := by
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := A_sub_one_surjective y
  simp [map_sub, h]

/-! ## Quadratic refinements -/

/-- `B` in coordinates: `B x y = ∑ᵢ (x_{iᴸ} y_{iᴿ} + x_{iᴿ} y_{iᴸ})` (signs vanish mod 2). -/
theorem B_apply (x y : V) :
    B x y = ∑ i, (x (Sum.inl i) * y (Sum.inr i) + x (Sum.inr i) * y (Sum.inl i)) := by
  rw [B, Matrix.toBilin'_apply', Matrix.J, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib,
    CharTwo.neg_eq]

/-- A **spin structure**: a quadratic refinement of `B`. -/
def IsRefinement (q : V → ZMod 2) : Prop := ∀ x y, q (x + y) = q x + q y + B x y

/-- The type of quadratic refinements of `B`. -/
def Refinement : Type := {q : V → ZMod 2 // IsRefinement q}

noncomputable instance : Fintype Refinement := by
  unfold Refinement; exact Fintype.ofFinite _

noncomputable instance : DecidableEq Refinement := Classical.decEq _

/-- The base refinement `q₀ x = ∑ᵢ x_{iᴸ} x_{iᴿ}`. -/
def q₀ (x : V) : ZMod 2 := ∑ i, x (Sum.inl i) * x (Sum.inr i)

theorem q₀_isRefinement : IsRefinement q₀ := by
  intro x y
  simp only [q₀, B_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem q₀_single (i : Index) : q₀ (Pi.single i 1) = 0 := by
  rcases i with i | i <;> simp [q₀, Pi.single_apply]

/-- The difference of two refinements is additive. -/
def diff (q q' : V → ZMod 2) (hq : IsRefinement q) (hq' : IsRefinement q') : V →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => q x - q' x) (by intro x y; rw [hq, hq']; ring)

/-- A refinement is `q₀` plus the linear functional with the same values on the basis. -/
theorem refinement_expand {q : V → ZMod 2} (hq : IsRefinement q) (x : V) :
    q x = q₀ x + ∑ i, q (Pi.single i 1) * x i := by
  let ℓ := AddMonoidHom.toZModLinearMap 2 (diff q q₀ hq q₀_isRefinement)
  have hℓ : ∀ v, ℓ v = q v - q₀ v := fun v => rfl
  have hexp := LinearMap.pi_apply_eq_sum_univ ℓ x
  have hbasis : ∀ i : Index, (fun j : Index => if i = j then (1 : ZMod 2) else 0) = Pi.single i 1 := by
    intro i; ext j; simp [Pi.single_apply, eq_comm]
  simp only [hbasis, hℓ, q₀_single, sub_zero, smul_eq_mul] at hexp
  rw [← sub_eq_iff_eq_add', hexp]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Refinements correspond to their values on the standard basis. -/
noncomputable def refinementEquiv : Refinement ≃ V where
  toFun q i := q.1 (Pi.single i 1)
  invFun c := ⟨fun x => q₀ x + ∑ i, c i * x i, by
    intro x y
    dsimp only
    rw [q₀_isRefinement]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring⟩
  left_inv q := by
    apply Subtype.ext
    funext x
    exact (refinement_expand q.2 x).symm
  right_inv c := by
    funext i
    simp [q₀_single, Pi.single_apply]

/-- **There are `2¹⁰ = 1024` spin structures.** -/
theorem card_refinement : Fintype.card Refinement = 1024 := by
  rw [Fintype.card_congr refinementEquiv]
  simp [V, Index]

/-! ## The action of `A` -/

theorem isRefinement_comp {q : V → ZMod 2} (hq : IsRefinement q) : IsRefinement (q ∘ A) := by
  intro x y
  simp only [Function.comp, map_add]
  rw [hq (A x) (A y), A_preserves_B]

/-- `q ↦ q ∘ A` on refinements. -/
noncomputable def act (q : Refinement) : Refinement := ⟨q.1 ∘ A, isRefinement_comp q.2⟩

theorem act_injective : Function.Injective act := by
  intro q q' h
  apply Subtype.ext
  exact A_bijective.2.injective_comp_right (congrArg Subtype.val h)

/-- The permutation of spin structures induced by Lehmer's matrix mod 2. -/
noncomputable def σ : Equiv.Perm Refinement :=
  Equiv.ofBijective act (Finite.injective_iff_bijective.mp act_injective)

theorem σ_apply (q : Refinement) : (σ q).1 = q.1 ∘ A := rfl

theorem σ_pow_apply (k : ℕ) (q : Refinement) : ((σ ^ k) q).1 = q.1 ∘ ⇑(A ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, σ_apply, ih, pow_succ, Module.End.coe_mul]
    rfl

theorem σ_pow_31 : σ ^ 31 = 1 := by
  ext q : 1
  apply Subtype.ext
  rw [σ_pow_apply, A_pow_31, Module.End.coe_one, Function.comp_id]
  rfl

/-- **Exactly one spin structure is fixed.** -/
theorem fixed_unique {q q' : Refinement} (hq : σ q = q) (hq' : σ q' = q') : q = q' := by
  have h := invariant_additive_eq_zero (diff q.1 q'.1 q.2 q'.2) (fun x => by
    have e1 := congrFun (congrArg Subtype.val hq) x
    have e2 := congrFun (congrArg Subtype.val hq') x
    simp only [σ_apply, Function.comp] at e1 e2
    simp [diff, e1, e2])
  apply Subtype.ext
  funext x
  have := DFunLike.congr_fun h x
  simpa [diff, sub_eq_zero] using this

theorem σ_ne_one : σ ≠ 1 := by
  intro h
  have hcard : 1 < Fintype.card Refinement := by rw [card_refinement]; norm_num
  obtain ⟨q, q', hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  exact hne (fixed_unique (by rw [h]; rfl) (by rw [h]; rfl))

theorem orderOf_σ : orderOf σ = 31 := by
  have hdvd : orderOf σ ∣ 31 := orderOf_dvd_of_pow_eq_one σ_pow_31
  rcases (Nat.prime_def.mp (by norm_num : Nat.Prime 31)).2 _ hdvd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) σ_ne_one
  · exact h

/-- **Cycle type: 33 disjoint 31-cycles.** Together with the unique fixed point this accounts
for all `1 + 33 · 31 = 1024` spin structures. -/
theorem lehmer_spin_cycleType : σ.cycleType = Multiset.replicate 33 31 := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [orderOf_σ]; norm_num)
  rw [orderOf_σ] at hn
  have hsum : σ.support.card = (n + 1) * 31 := by
    rw [← Equiv.Perm.sum_cycleType, hn, Multiset.sum_replicate, smul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Refinement)) (fun q => σ q = q)
  have hsupp : σ.support = Finset.univ.filter (fun q => ¬ σ q = q) := by
    ext q; simp [Equiv.Perm.mem_support]
  have hfix : (Finset.univ.filter (fun q => σ q = q)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      fixed_unique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rw [← hsupp, hsum, Finset.card_univ, card_refinement] at hsplit
  have hn33 : n + 1 = 33 := by omega
  rw [hn, hn33]

/-- **Existence and uniqueness of the fixed spin structure.** -/
theorem exists_unique_fixed : ∃! q : Refinement, σ q = q := by
  have hsum : σ.support.card = 1023 := by
    rw [← Equiv.Perm.sum_cycleType, lehmer_spin_cycleType, Multiset.sum_replicate, smul_eq_mul]
  have hlt : σ.support.card < Fintype.card Refinement := by
    rw [hsum, card_refinement]; norm_num
  obtain ⟨q, hq⟩ : ∃ q, q ∉ σ.support := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have : σ.support = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  refine ⟨q, Equiv.Perm.notMem_support.mp hq, fun q' hq' => ?_⟩
  exact fixed_unique hq' (Equiv.Perm.notMem_support.mp hq)

end LehmerSpin
