import SpectralArithmetic.LehmerSpin

/-! # The Arf invariant of the spin structures under Lehmer's matrix mod 2

Continues `LehmerSpin`. The **Arf invariant** of a quadratic refinement `q` of the symplectic form
`B` on `V = 𝔽₂¹⁰` is `Arf q = ∑ᵢ q(eᵢ)·q(fᵢ)` over the standard symplectic basis
(`eᵢ = Pi.single (inl i) 1`, `fᵢ = Pi.single (inr i) 1`). Here it is `q₀` evaluated at `q`'s basis
values (`arf`).

**Proved (standard axioms):**
* `gauss_sum`: `∑ₓ (−1)^{q x} = 32 · (−1)^{Arf q}`. `V` splits into five hyperbolic planes, and on
  each one the sum is `2·(−1)^{ab}`.
* `card_zeros`: `q` vanishes on `528` vectors if `Arf q = 0` and on `496` if `Arf q = 1`. So
  `Arf q` is the value `q` takes on the majority of vectors, a description that does not depend on
  the basis.
* `arf_σ`: **Lehmer's matrix preserves the Arf invariant.**
* `card_even`, `card_odd`: `528 = 2⁴(2⁵+1)` even and `496 = 2⁴(2⁵−1)` odd spin structures.
* `arf_of_fixed`: **the fixed spin structure is even.**
* `even_cycleType`, `odd_cycleType`: on the even ones the action is 17 disjoint 31-cycles plus the
  fixed point (`528 = 1 + 17·31`); on the odd ones it is 16 disjoint 31-cycles (`496 = 16·31`).

**Scope.** For a closed surface of genus `g` with
`V = H₁(Σ; 𝔽₂)`, spin structures correspond to quadratic refinements of the intersection form
(Johnson 1980), and the Arf invariant is the spin structure's parity (Atiyah 1971). Those
identifications are **not** formalized: Mathlib has no spin structures, surface intersection forms
or mapping class groups. What *is* proved is the whole algebraic side: the refinement set, its Arf
split, and the action of Lehmer's matrix on both parts.
-/

namespace LehmerSpin

open LehmerLagrangian

/-! ## The sign character and the Gauss sum -/

/-- The sign character `ε : 𝔽₂ → ℤ`, `ε 0 = 1`, `ε 1 = −1`. -/
def ε (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem ε_add (a b : ZMod 2) : ε (a + b) = ε a * ε b := by
  revert a b; decide

theorem ε_sum {ι : Type*} (s : Finset ι) (t : ι → ZMod 2) :
    ε (∑ i ∈ s, t i) = ∏ i ∈ s, ε (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ε]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ε_add, ih]

/-- One hyperbolic plane: `∑_{u,v} (−1)^{uv + au + bv} = 2·(−1)^{ab}`. -/
theorem plane_sum (a b : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, ε (p.1 * p.2 + a * p.1 + b * p.2) = 2 * ε (a * b) := by
  revert a b; decide

/-- The Arf invariant, `∑ᵢ q(eᵢ)·q(fᵢ)`: `q₀` at the basis values of `q`. -/
noncomputable def arf (q : Refinement) : ZMod 2 := q₀ (refinementEquiv q)

/-- `V ≅ (𝔽₂ × 𝔽₂)⁵`, one hyperbolic plane per coordinate. -/
def planes : (Fin 5 → ZMod 2 × ZMod 2) ≃ V where
  toFun y := Sum.elim (fun i => (y i).1) (fun i => (y i).2)
  invFun x i := (x (Sum.inl i), x (Sum.inr i))
  left_inv y := by funext i; rfl
  right_inv x := by funext j; cases j <;> rfl

/-- A refinement in plane coordinates. -/
theorem refinement_planes (q : Refinement) (x : V) :
    q.1 x = ∑ i, (x (Sum.inl i) * x (Sum.inr i)
      + q.1 (Pi.single (Sum.inl i) 1) * x (Sum.inl i)
      + q.1 (Pi.single (Sum.inr i) 1) * x (Sum.inr i)) := by
  rw [refinement_expand q.2 x, q₀, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Gauss sum.** `∑ₓ (−1)^{q x} = 32 · (−1)^{Arf q}`. -/
theorem gauss_sum (q : Refinement) : ∑ x : V, ε (q.1 x) = 32 * ε (arf q) := by
  set a : Fin 5 → ZMod 2 := fun i => q.1 (Pi.single (Sum.inl i) 1)
  set b : Fin 5 → ZMod 2 := fun i => q.1 (Pi.single (Sum.inr i) 1)
  have hsum : ∑ x : V, ε (q.1 x)
      = ∑ y : Fin 5 → ZMod 2 × ZMod 2,
          ∏ i, ε ((y i).1 * (y i).2 + a i * (y i).1 + b i * (y i).2) := by
    refine (Fintype.sum_equiv planes _ _ fun y => ?_).symm
    rw [refinement_planes q, ε_sum]
    rfl
  have harf : arf q = ∑ i, a i * b i := rfl
  rw [hsum, ← Fintype.prod_sum (fun i (p : ZMod 2 × ZMod 2) =>
      ε (p.1 * p.2 + a i * p.1 + b i * p.2))]
  simp only [plane_sum]
  rw [Finset.prod_mul_distrib, ← ε_sum, ← harf]
  simp

theorem card_V : Fintype.card V = 1024 := by simp [V, Index]

/-- **`Arf q` is the majority value of `q`:** `q` vanishes on `528` vectors when `Arf q = 0` and
on `496` when `Arf q = 1`. -/
theorem card_zeros (q : Refinement) :
    (Finset.univ.filter fun x : V => q.1 x = 0).card = if arf q = 0 then 528 else 496 := by
  have hg := gauss_sum q
  have hε : ∑ x : V, ε (q.1 x)
      = ((Finset.univ.filter fun x : V => q.1 x = 0).card : ℤ)
        - ((Finset.univ.filter fun x : V => ¬ q.1 x = 0).card : ℤ) := by
    simp only [ε]
    rw [Finset.sum_ite]
    simp [sub_eq_add_neg]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun x => q.1 x = 0)
  rw [Finset.card_univ, card_V] at htot
  rw [hε] at hg
  have hcases : arf q = 0 ∨ arf q = 1 := by
    generalize arf q = c; revert c; decide
  rcases hcases with h | h
  · rw [h] at hg; simp [ε] at hg; rw [if_pos h]; omega
  · rw [h] at hg; simp only [ε] at hg; rw [if_neg (by rw [h]; decide)]
    norm_num at hg; omega

/-! ## Invariance and the even/odd counts -/

/-- **Lehmer's matrix preserves the Arf invariant.** -/
theorem arf_σ (q : Refinement) : arf (σ q) = arf q := by
  have hz : (Finset.univ.filter fun x : V => (σ q).1 x = 0).card
      = (Finset.univ.filter fun x : V => q.1 x = 0).card :=
    Finset.card_equiv (Equiv.ofBijective _ A_bijective) (fun x =>
      (Finset.mem_filter_univ x).trans (Finset.mem_filter_univ (p := fun y : V => q.1 y = 0) (A x)).symm)
  rw [card_zeros, card_zeros] at hz
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hcases (arf (σ q)) with h1 | h1 <;> rcases hcases (arf q) with h2 | h2 <;>
    simp [h1, h2] at hz ⊢

/-- The base refinement `q₀`, as an element of `Refinement`. -/
def r₀ : Refinement := ⟨q₀, q₀_isRefinement⟩

theorem arf_r₀ : arf r₀ = 0 := by
  have : refinementEquiv r₀ = 0 := by
    funext i; exact q₀_single i
  rw [arf, this]; simp [q₀]

/-- **528 even spin structures.** -/
theorem card_even : Fintype.card {q : Refinement // arf q = 0} = 528 := by
  rw [Fintype.card_subtype]
  have h := card_zeros r₀
  rw [arf_r₀, if_pos rfl] at h
  rw [← h]
  exact Finset.card_equiv refinementEquiv (fun q =>
    (Finset.mem_filter_univ q).trans (Finset.mem_filter_univ (p := fun y : V => r₀.1 y = 0) (refinementEquiv q)).symm)

/-- **496 odd spin structures.** -/
theorem card_odd : Fintype.card {q : Refinement // arf q = 1} = 496 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Refinement)) (fun q => arf q = 0)
  rw [Finset.card_univ, card_refinement, ← Fintype.card_subtype, card_even] at hsplit
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun q : Refinement => arf q = 1)
      = Finset.univ.filter fun q => ¬ arf q = 0 := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize arf q = c; revert c; decide
  rw [this]; omega

/-! ## The action on each parity class -/

/-- A permutation with `τ³¹ = 1` is a product of `|supp τ| / 31` disjoint 31-cycles. -/
theorem cycleType_of_pow_31 {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α)
    (h : τ ^ 31 = 1) : τ.cycleType = Multiset.replicate (τ.support.card / 31) 31 := by
  by_cases h1 : τ = 1
  · subst h1; simp
  have hord : orderOf τ = 31 := by
    rcases (Nat.prime_def.mp (by norm_num : Nat.Prime 31)).2 _ (orderOf_dvd_of_pow_eq_one h)
      with h' | h'
    · exact absurd (orderOf_eq_one_iff.mp h') h1
    · exact h'
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := τ) (by rw [hord]; norm_num)
  rw [hord] at hn
  have hs : τ.support.card = (n + 1) * 31 := by
    rw [← Equiv.Perm.sum_cycleType, hn, Multiset.sum_replicate, smul_eq_mul]
  rw [hn, hs, Nat.mul_div_cancel _ (by norm_num)]

theorem support_card_add_fixed {β : Type*} [Fintype β] [DecidableEq β] (τ : Equiv.Perm β) :
    τ.support.card + (Finset.univ.filter fun x => τ x = x).card = Fintype.card β := by
  have hsupp : τ.support = Finset.univ.filter (fun x => ¬ τ x = x) := by
    ext x; simp [Equiv.Perm.mem_support]
  rw [hsupp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- `σ` restricted to the spin structures of Arf invariant `c`. -/
noncomputable def σOn (c : ZMod 2) : Equiv.Perm {q : Refinement // arf q = c} :=
  σ.subtypePerm fun q => by rw [arf_σ]

theorem σOn_pow_31 (c : ZMod 2) : σOn c ^ 31 = 1 := by
  rw [σOn, Equiv.Perm.subtypePerm_pow]
  simp only [σ_pow_31]
  exact Equiv.Perm.subtypePerm_one _

theorem fixed_card_le_one (c : ZMod 2) :
    (Finset.univ.filter fun q : {q : Refinement // arf q = c} => σOn c q = q).card ≤ 1 :=
  Finset.card_le_one.mpr fun _x hx _y hy => Subtype.ext <| fixed_unique
    (congrArg Subtype.val (Finset.mem_filter.mp hx).2)
    (congrArg Subtype.val (Finset.mem_filter.mp hy).2)

/-- **The fixed spin structure is even.** No odd one is fixed: `496 = 16·31`, so a fixed odd
structure would leave `495` odd ones to fill 31-cycles. -/
theorem arf_of_fixed {q : Refinement} (hq : σ q = q) : arf q = 0 := by
  by_contra hne
  have h1 : arf q = 1 := by
    revert hne; generalize arf q = c; revert c; decide
  have hfix : (Finset.univ.filter fun r : {r : Refinement // arf r = 1} => σOn 1 r = r).card = 1 :=
    le_antisymm (fixed_card_le_one 1) (Finset.card_pos.mpr
      ⟨⟨q, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hq⟩⟩)
  have hsum := Equiv.Perm.sum_cycleType (σOn 1)
  rw [cycleType_of_pow_31 _ (σOn_pow_31 1), Multiset.sum_replicate, smul_eq_mul] at hsum
  have hsupp := support_card_add_fixed (σOn 1)
  rw [hfix, card_odd] at hsupp
  omega

/-- **Even spin structures:** the fixed point plus 17 disjoint 31-cycles (`528 = 1 + 17·31`). -/
theorem even_cycleType : (σOn 0).cycleType = Multiset.replicate 17 31 := by
  obtain ⟨q, hq, -⟩ := exists_unique_fixed
  have hfix : (Finset.univ.filter fun r : {r : Refinement // arf r = 0} => σOn 0 r = r).card = 1 :=
    le_antisymm (fixed_card_le_one 0) (Finset.card_pos.mpr
      ⟨⟨q, arf_of_fixed hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hq⟩⟩)
  have hsupp := support_card_add_fixed (σOn 0)
  rw [hfix, card_even] at hsupp
  rw [cycleType_of_pow_31 _ (σOn_pow_31 0)]
  congr 1
  omega

/-- **Odd spin structures:** 16 disjoint 31-cycles, no fixed point (`496 = 16·31`). -/
theorem odd_cycleType : (σOn 1).cycleType = Multiset.replicate 16 31 := by
  have hfix : (Finset.univ.filter fun r : {r : Refinement // arf r = 1} => σOn 1 r = r).card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun r _ hr => by
      have := arf_of_fixed (congrArg Subtype.val hr)
      rw [r.2] at this; exact absurd this (by decide)
  have hsupp := support_card_add_fixed (σOn 1)
  rw [hfix, card_odd] at hsupp
  rw [cycleType_of_pow_31 _ (σOn_pow_31 1)]
  congr 1
  omega

end LehmerSpin
