/-
# The derivative clause in Mason–Stothers is needed: Frobenius pullbacks

Mathlib's Mason–Stothers theorem (`Polynomial.abc`): if `a + b + c = 0`, all nonzero, and `IsCoprime a b`, then
either `deg a + 1 ≤ deg rad(abc)` (and the same for `b` and `c`), or `a' = b' = c' = 0`.

This file shows that the second case cannot be dropped. Over `ZMod p`, the Frobenius pullback
`expand p` (`t ↦ t^p`)
* fixes `radical (a*b*c)` (`radical_expand_mul`),
* multiplies `natDegree` by `p` (`natDegree_expand_eq`),
* kills `derivative` (`derivative_expand_eq_zero`).

**Witness.** The triple `(t, 1, -(t+1))`, pulled back once, satisfies every hypothesis of `Polynomial.abc` and
violates the degree bound (`frobenius_escape`).

**Converse.** `derivative_eq_zero_iff_mem_range_expand`: zero derivative means a Frobenius pullback, so the
second case is exactly the image of `expand p`.

**The identity behind it.** `expand q f = f ^ q` over a field with `q` elements (`FiniteField.expand_card`).
It fails over `ℤ`: `expand ℤ 2 (X + 1) = X^2 + 1 ≠ (X + 1)^2`. The same identity gives the congruence
`χ_{M^p} ≡ χ_M (mod p)` used in `Dobrowolski.lean`.

**Related.** Mathlib's `Mathlib/NumberTheory/FLT/Polynomial.lean` uses the converse direction
(`expand_contract`) in its descent.

A note on elaboration: `abc_forced_into_escape` needs `(k := ZMod p)` given explicitly; without it,
elaboration times out at `whnf`.
-/
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.FieldTheory.Finite.Basic

open Polynomial UniqueFactorizationMonoid

namespace FrobeniusEscape

/-! ### The witness triple: (t, 1, -(t+1)) pulled back along Frobenius once -/

/-- `t ↦ t^p` applied to `t`. -/
noncomputable abbrev trA (p : ℕ) : (ZMod p)[X] := expand (ZMod p) p X
/-- `t ↦ t^p` applied to `1`. -/
noncomputable abbrev trB (p : ℕ) : (ZMod p)[X] := expand (ZMod p) p 1
/-- `t ↦ t^p` applied to `-(t+1)`. -/
noncomputable abbrev trC (p : ℕ) : (ZMod p)[X] := expand (ZMod p) p (-(X + 1))

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Frobenius pullback: radical fixed, degree × p, derivative 0 -/

/-- Over `ZMod p`, `expand p f = f ^ p` (`ZMod.expand_card`), so the radical is unchanged. -/
theorem radical_expand (f : (ZMod p)[X]) :
    radical (expand (ZMod p) p f) = radical f := by
  rw [ZMod.expand_card, radical_pow f hp.out.ne_zero]

/-- The radical of a pulled-back triple is the radical of the original triple. -/
theorem radical_expand_mul (a b c : (ZMod p)[X]) :
    radical (expand (ZMod p) p a * expand (ZMod p) p b * expand (ZMod p) p c)
      = radical (a * b * c) := by
  rw [← map_mul, ← map_mul, radical_expand]

/-- Degree is multiplied by `p`. -/
theorem natDegree_expand_eq (f : (ZMod p)[X]) :
    (expand (ZMod p) p f).natDegree = f.natDegree * p :=
  natDegree_expand p f

/-- Every Frobenius pullback has zero derivative in characteristic `p`. -/
theorem derivative_expand_eq_zero (f : (ZMod p)[X]) :
    derivative (expand (ZMod p) p f) = 0 := by
  rw [derivative_expand, CharP.cast_eq_zero ((ZMod p)[X]) p, zero_mul, mul_zero]

/-- Conversely, zero derivative means `f` is a Frobenius pullback (`expand_contract`). So the
escape disjunct of `Polynomial.abc` is exactly the image of `expand p`, nothing larger. -/
theorem derivative_eq_zero_iff_mem_range_expand (f : (ZMod p)[X]) :
    derivative f = 0 ↔ ∃ g, expand (ZMod p) p g = f :=
  ⟨fun hf => ⟨contract p f, expand_contract p hf hp.out.ne_zero⟩,
    fun ⟨g, hg⟩ => hg ▸ derivative_expand_eq_zero g⟩

/-! ### The witness satisfies the hypotheses and breaks the bound -/

theorem tr_sum : trA p + trB p + trC p = 0 := by
  show expand (ZMod p) p X + expand (ZMod p) p 1 + expand (ZMod p) p (-(X + 1)) = 0
  rw [← map_add, ← map_add, add_neg_cancel, map_zero]

theorem tr_coprime : IsCoprime (trA p) (trB p) := by
  show IsCoprime (expand (ZMod p) p X) (expand (ZMod p) p 1)
  rw [map_one]
  exact isCoprime_one_right

theorem trA_natDegree : (trA p).natDegree = p := by
  show (expand (ZMod p) p X).natDegree = p
  rw [natDegree_expand, natDegree_X, one_mul]

theorem radical_trABC_natDegree_le :
    (radical (trA p * trB p * trC p)).natDegree ≤ 2 := by
  show (radical (expand (ZMod p) p X * expand (ZMod p) p 1
    * expand (ZMod p) p (-(X + 1)))).natDegree ≤ 2
  rw [radical_expand_mul]
  refine natDegree_radical_le.trans ?_
  compute_degree!

/-- **The derivative clause is needed.** The Frobenius-pulled triple satisfies the sum and
coprimality hypotheses of `Polynomial.abc`, fails the degree bound (`p + 1 > 2`), and has all
three derivatives zero. -/
theorem frobenius_escape :
    trA p + trB p + trC p = 0 ∧ IsCoprime (trA p) (trB p) ∧
    ¬ ((trA p).natDegree + 1 ≤ (radical (trA p * trB p * trC p)).natDegree) ∧
    (derivative (trA p) = 0 ∧ derivative (trB p) = 0 ∧ derivative (trC p) = 0) := by
  refine ⟨tr_sum, tr_coprime, ?_, derivative_expand_eq_zero _, derivative_expand_eq_zero _,
    derivative_expand_eq_zero _⟩
  have h2 : 2 ≤ p := hp.out.two_le
  have hr := radical_trABC_natDegree_le (p := p)
  rw [trA_natDegree]
  omega

/-! ### Cross-check against Mathlib's own statement (signature-sensitive) -/

theorem trA_ne_zero : trA p ≠ 0 := by
  show expand (ZMod p) p X ≠ 0
  rw [expand_X]
  exact pow_ne_zero _ X_ne_zero

theorem trB_ne_zero : trB p ≠ 0 := by
  show expand (ZMod p) p 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

theorem trC_ne_zero : trC p ≠ 0 := by
  show expand (ZMod p) p (-(X + 1)) ≠ 0
  rw [ZMod.expand_card]
  refine pow_ne_zero _ (neg_ne_zero.mpr ?_)
  simpa using X_add_C_ne_zero (1 : ZMod p)

/-- `Polynomial.abc` itself is forced into its escape disjunct on the witness. -/
theorem abc_forced_into_escape :
    derivative (trA p) = 0 ∧ derivative (trB p) = 0 ∧ derivative (trC p) = 0 := by
  have h := Polynomial.abc (k := ZMod p) (trA_ne_zero (p := p)) trB_ne_zero trC_ne_zero
    tr_coprime tr_sum
  exact h.resolve_left fun h' => frobenius_escape.2.2.1 h'.1

end FrobeniusEscape
