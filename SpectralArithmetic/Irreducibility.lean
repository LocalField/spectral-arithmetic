import SpectralArithmetic.Dynamical
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Dickson

/-! # Lehmer's polynomial is irreducible, and a criterion for polynomials given by a trace polynomial

* `lehmerPoly_irreducible` (§3): Lehmer's polynomial is irreducible over `ℤ`.
* `exists_isSalem` (§4): Lehmer's number `λ ≈ 1.17628` is a Salem number.
* `irreducible_poly_of_trace` (§5): if the trace polynomial `q` is irreducible with a real root `> 2`, and
  `poly_of_trace q g` satisfies `IsSalemPoly`, then `poly_of_trace q g` is irreducible.

## The argument for Lehmer's polynomial (after Salem)

`lehmerPoly = poly_of_trace lehmerTrace 5` (`lehmerPoly_eq_trace`).

**The trace polynomial.** `lehmerTrace mod 2 = X⁵ + X⁴ + X³ + X² + 1` is irreducible over `𝔽₂`: it has no
root in `𝔽₂`, and the only irreducible quadratic, `X²+X+1`, does not divide it (the remainder is `X`). A monic
`q ∈ ℤ[X]` whose reduction mod `p` is irreducible of the same degree is irreducible over `ℤ`, so `lehmerTrace`
is irreducible over `ℤ`.

**No factorization.** Suppose `lehmerPoly = f · h` nontrivially over `ℤ`, with `f` and `h` monic. The ten complex
roots are `λ`, `1/λ` and four conjugate pairs on the unit circle.

1. *Degrees.* `lehmerPoly mod 2` is a product of two distinct irreducible quintics, so a factor has degree `0`,
   `5` or `10` (§2a). Only `5 + 5` is left.
2. *The closed disk.* `λ` is a simple root, so one of the two quintics, say `h`, has all its roots in the closed
   unit disk. `h(0)` divides `lehmerPoly(0) = 1`, so the root norms have product `1` and each of them is `1` (§2b).
3. *A real root.* `h` has odd degree, so it has a real root, which must be `±1`. But `lehmerPoly(1) = −1` and
   `lehmerPoly(−1) = 1`. ⊥

§5 replaces the use of the degree in steps 1 and 3 by Kronecker's theorem and Dickson polynomials.
-/

open Polynomial Matrix

namespace Irreducibility

section Salem
open Polynomial

/-! ## §0. Mod-2 reduction of `lehmerTrace`

`lehmerTrace = X⁵ + X⁴ − 5X³ − 5X² + 4X + 3`.
Coefficients (deg 5→0): `1, 1, −5, −5, 4, 3`.
Mod 2: `1, 1, 1, 1, 0, 1`.
So `lehmerTrace mod 2 = X⁵ + X⁴ + X³ + X² + 1` over `𝔽₂`. -/

/-! `decide` cannot evaluate Mathlib's noncomputable `Polynomial`, so the case analysis below only asks the
kernel to check scalars in `ZMod 2`. -/

/-- The mod-2 image of `lehmerTrace` in all-plus normal form. -/
private noncomputable def mod2Target : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private lemma neg_one_eq : (-1 : (ZMod 2)[X]) = 1 := by
  have h2 : ((1 : (ZMod 2)[X])) + 1 = 0 := by
    rw [← C_1, ← C_add, show ((1 : ZMod 2) + 1) = 0 from by decide, C_0]
  exact neg_eq_of_add_eq_zero_left h2

private lemma sub_eq_add' (a b : (ZMod 2)[X]) : a - b = a + b := by
  rw [sub_eq_add_neg, ← neg_one_mul, neg_one_eq, one_mul]

private lemma map_eq_mod2Target :
    lehmerTrace.map (Int.castRingHom (ZMod 2)) = mod2Target := by
  have hdef : lehmerTrace = X ^ 5 + X ^ 4 - C 5 * X ^ 3 - C 5 * X ^ 2 + C 4 * X + C 3 := rfl
  have h5 : ((Int.castRingHom (ZMod 2)) 5) = 1 := by decide
  have h4 : ((Int.castRingHom (ZMod 2)) 4) = 0 := by decide
  have h3 : ((Int.castRingHom (ZMod 2)) 3) = 1 := by decide
  rw [hdef]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, h5, h4, h3, C_1, C_0, one_mul, zero_mul, add_zero]
  rw [sub_eq_add', sub_eq_add']
  unfold mod2Target
  ring

private lemma mod2Target_natDegree : mod2Target.natDegree = 5 := by
  unfold mod2Target; compute_degree!

private lemma mod2Target_monic : mod2Target.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5 (le_of_eq mod2Target_natDegree)
  unfold mod2Target
  simp [coeff_add, coeff_X_pow, coeff_one]

private lemma mod2Target_ne_one : mod2Target ≠ 1 := by
  intro h
  have h5 := mod2Target_natDegree
  rw [h, natDegree_one] at h5
  omega

private lemma mod2Target_no_root (x : ZMod 2) : mod2Target.eval x ≠ 0 := by
  have h : ∀ y : ZMod 2, y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + 1 ≠ 0 := by decide
  unfold mod2Target
  simpa only [eval_add, eval_pow, eval_X, eval_one] using h x

/-- No monic linear divisor: a linear factor would give `mod2Target` a root in `𝔽₂`. -/
private lemma no_linear_divisor (q : (ZMod 2)[X]) (hq : q.Monic) (h1 : q.natDegree = 1) :
    ¬ q ∣ mod2Target := by
  intro hdvd
  set c := q.coeff 0 with hc
  have hform := hq.eq_X_add_C h1
  have hroot : q.eval c = 0 := by
    rw [hform]
    simp only [eval_add, eval_X, eval_C]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) c
  exact mod2Target_no_root _ (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hroot)

/-- Monic quadratic normal form over any commutative ring (here `𝔽₂`). -/
private lemma quad_form (q : (ZMod 2)[X]) (hq : q.Monic) (h2 : q.natDegree = 2) :
    q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have hlead := hq.coeff_natDegree
    rw [h2] at hlead
    simp [hlead, coeff_X_pow]
  · have hhi : q.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hhi, coeff_X_pow]

/-- No monic quadratic divisor: three of the four monic quadratics over `𝔽₂` have roots
(excluded by `mod2Target_no_root`); the irreducible one, `X²+X+1`, is excluded by the division
identity `(X²+X+1)·(X³+1) = mod2Target + X`. -/
private lemma no_quad_divisor (q : (ZMod 2)[X]) (hq : q.Monic) (h2 : q.natDegree = 2) :
    ¬ q ∣ mod2Target := by
  intro hdvd
  have hform := quad_form q hq h2
  have hroot : ∀ x : ZMod 2, q.eval x ≠ 0 :=
    fun x hx => mod2Target_no_root x (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hx)
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (q.coeff 0) with hb | hb
  · -- constant term 0 ⟹ root at 0
    refine hroot 0 ?_
    rw [hform, hb]
    simp
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (q.coeff 1) with ha | ha
    · -- q = X² + 1 ⟹ root at 1
      refine hroot 1 ?_
      rw [hform, ha, hb]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      decide
    · -- q = X² + X + 1: division identity forces q ∣ X, impossible by degree
      have hq_eq : q = X ^ 2 + X + 1 := by
        rw [hform, ha, hb, C_1, one_mul]
      have hkey : q * (X ^ 3 + 1) = mod2Target + X := by
        rw [hq_eq]
        unfold mod2Target
        ring
      have hdvd_sum : q ∣ mod2Target + X := ⟨X ^ 3 + 1, hkey.symm⟩
      have hdvdX : q ∣ X := by
        have := dvd_sub hdvd_sum hdvd
        simpa using this
      have hle := natDegree_le_of_dvd hdvdX X_ne_zero
      rw [h2, natDegree_X] at hle
      omega

/-- `lehmerTrace mod 2` is irreducible over `𝔽₂`.
**Proof.** Degree 5, so it is irreducible iff it has no factor of degree 1 or 2.
- No roots: `eval 0 = 1`, `eval 1 = 1 + 1 + 1 + 1 + 0 + 1 = 1` (in `𝔽₂`).
- No quadratic factor: the only irreducible quadratic over `𝔽₂` is `X² + X + 1`.
  Long division: `(X⁵+X⁴+X³+X²+1) = (X²+X+1)(X³+1) + X`, remainder `X ≠ 0`.

(`decide` does not work here: Mathlib's `Polynomial` is noncomputable, so kernel
reduction cannot evaluate `Irreducible` — only the `ZMod 2` scalar checks decide.) -/
theorem lehmerTrace_mod2_irreducible :
    Irreducible (lehmerTrace.map (Int.castRingHom (ZMod 2))) := by
  rw [map_eq_mod2Target]
  rw [mod2Target_monic.irreducible_iff_lt_natDegree_lt mod2Target_ne_one]
  intro q hq hmem
  rw [mod2Target_natDegree] at hmem
  simp only [Finset.mem_Ioc] at hmem
  have : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases this with h1 | h2
  · exact no_linear_divisor q hq h1
  · exact no_quad_divisor q hq h2

/-! ## §1. Irreducibility of `lehmerTrace` over `ℤ` -/

/-- `lehmerTrace` is irreducible over `ℤ`: it is monic, and its reduction mod 2 is irreducible of the same
degree (`lehmerTrace_mod2_irreducible`, `Polynomial.Monic.irreducible_of_irreducible_map`). -/
theorem lehmerTrace_irreducible : Irreducible lehmerTrace := by
  have hmonic : lehmerTrace.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one 5
      (le_of_eq lehmerTrace_natDegree) lehmerTrace_coeff_five
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
    lehmerTrace hmonic lehmerTrace_mod2_irreducible

/-! ### λ-simplicity, step one: `lehmerTrace` has no repeated roots

The argument needs `λ` to be a **simple** root of `lehmerPoly`: if it were a root of both quintic factors,
neither would have all its roots in the closed unit disk.

This must not be derived from the irreducibility of `lehmerPoly`, which is what is being proved. It is derived
from `lehmerTrace_irreducible`, which rests on the reduction mod 2 alone.

Chain: monic ⟹ primitive ⟹
`IsPrimitive.Int.irreducible_iff_irreducible_map_cast` lifts ℤ-irreducibility to `ℚ[X]` ⟹
`Irreducible.separable` (ℚ is `CharZero`) ⟹ `Separable.aeval_derivative_ne_zero`. -/

/-- `lehmerTrace` is monic. -/
theorem lehmerTrace_monic : lehmerTrace.Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one 5
    (le_of_eq lehmerTrace_natDegree) lehmerTrace_coeff_five

/-- `lehmerTrace` stays irreducible over `ℚ`. -/
theorem lehmerTrace_map_rat_irreducible :
    Irreducible (lehmerTrace.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    lehmerTrace_monic.isPrimitive).mp lehmerTrace_irreducible

/-- `lehmerTrace` is separable over `ℚ`: irreducible in characteristic zero. -/
theorem lehmerTrace_map_rat_separable :
    (lehmerTrace.map (Int.castRingHom ℚ)).Separable :=
  lehmerTrace_map_rat_irreducible.separable

/-- **`lehmerTrace` has no repeated real roots.** At any real root `y₀` the derivative is nonzero.
This is the `T′(y₀) ≠ 0` factor of `L′(λ) = λ⁵·T′(y₀)·(1 − λ⁻²)`. -/
theorem lehmerTrace_aeval_derivative_ne_zero {y₀ : ℝ}
    (hy : Polynomial.aeval y₀ lehmerTrace = 0) :
    Polynomial.aeval y₀ (Polynomial.derivative lehmerTrace) ≠ 0 := by
  have hcast : (Int.castRingHom ℚ) = algebraMap ℤ ℚ := rfl
  have hy' : Polynomial.aeval y₀ (lehmerTrace.map (Int.castRingHom ℚ)) = 0 := by
    rw [hcast, Polynomial.aeval_map_algebraMap]
    exact hy
  have hne := lehmerTrace_map_rat_separable.aeval_derivative_ne_zero hy'
  rw [Polynomial.derivative_map, hcast, Polynomial.aeval_map_algebraMap] at hne
  exact hne

/-! ### λ-simplicity, step two — the derivative transfer

`eval_poly_of_trace` is an **evaluation** identity valid only away from `0`
(`L(x) = x⁵·T(x + x⁻¹)` for `x ≠ 0`), not a polynomial identity, so the derivative is taken
analytically: the two functions agree on the open set `{x ≠ 0}`, which is a neighbourhood of
`lam > 1`, and `Polynomial.hasDerivAt` converts back to `derivative.eval` on both ends.

The `T(y₀) = 0` term kills the `5x⁴·T` summand, leaving exactly
`L′(lam) = lam⁵ · T′(y₀) · (1 − lam⁻²)`, whose three factors are nonzero because `lam > 1` and by
`lehmerTrace_aeval_derivative_ne_zero`. -/

/-- Evaluation of an integer polynomial in any commutative ring is evaluation of its image under
the integer cast. Used at `K = ℝ` and `K = ℂ`. -/
private theorem aeval_eq_eval_intCast_map {K : Type*} [CommRing K] (p : ℤ[X]) (x : K) :
    Polynomial.aeval x p = (p.map (Int.castRingHom K)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]

/-- **λ is a simple root of `lehmerPoly`.** For a real root `lam > 1`,
`L′(lam) = lam⁵·T′(y₀)·(1 − lam⁻²) ≠ 0`. Derived from `lehmerTrace_irreducible`, not from
`lehmerPoly_irreducible`. -/
theorem lehmerPoly_aeval_derivative_ne_zero {lam : ℝ} (hlam : 1 < lam)
    (hroot : Polynomial.aeval lam lehmerPoly = 0) :
    Polynomial.aeval lam (Polynomial.derivative lehmerPoly) ≠ 0 := by
  have hlam0 : lam ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlam)
  -- Step A: the trace value vanishes at `y₀ = lam + lam⁻¹`.
  have hsub := eval_poly_of_trace (K := ℝ) (le_of_eq lehmerTrace_natDegree) lam hlam0
  rw [← lehmerPoly_eq_trace] at hsub
  have hT0 : Polynomial.aeval (lam + lam⁻¹) lehmerTrace = 0 := by
    rw [hroot] at hsub
    exact (mul_eq_zero.mp hsub.symm).resolve_left (pow_ne_zero _ hlam0)
  -- Step B: the FORMAL derivative identity, specialised to `g + 1 = 5`, then evaluated at `lam`.
  have hid := X_mul_derivative_poly_of_trace lehmerTrace 4
  rw [show (4 : ℕ) + 1 = 5 by norm_num, ← lehmerPoly_eq_trace] at hid
  have hev := congrArg (fun p : ℤ[X] => Polynomial.aeval (lam : ℝ) p) hid
  simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
    eq_intCast] at hev
  rw [hroot, mul_zero, zero_add] at hev
  -- Step C: devectorise the trace-derivative factor with the (undifferentiated) eval identity.
  have hdegT : (Polynomial.derivative lehmerTrace).natDegree ≤ 4 := by
    have h := Polynomial.natDegree_derivative_le lehmerTrace
    rw [lehmerTrace_natDegree] at h
    omega
  rw [eval_poly_of_trace (K := ℝ) hdegT lam hlam0] at hev
  -- hev : lam * L′(lam) = (lam² − 1) * (lam⁴ * T′(y₀))
  intro hcon
  rw [hcon, mul_zero] at hev
  have h1 : (lam : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (lam : ℝ) ^ 4 ≠ 0 := pow_ne_zero _ hlam0
  exact mul_ne_zero h1 (mul_ne_zero h2 (lehmerTrace_aeval_derivative_ne_zero hT0)) hev.symm

/-! ## §2. Structural lemmas for the factorization argument -/

/-- `lehmerPoly` is monic — the trace transform of a monic quintic. -/
theorem lehmerPoly_monic : lehmerPoly.Monic :=
  lehmerPoly_eq_trace ▸ poly_of_trace_monic lehmerTrace_coeff_five

/-- `lehmerPoly` is not a unit (degree 10, units in `ℤ[X]` have degree 0). -/
theorem lehmerPoly_not_isUnit : ¬ IsUnit lehmerPoly := by
  intro h
  have hdeg : lehmerPoly.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
  have : lehmerPoly.natDegree = 10 := by
    rw [lehmerPoly_eq_trace, poly_of_trace_natDegree lehmerTrace_coeff_five]
  omega

/-- `lehmerPoly` evaluates to 1 at 0 (as an integer). -/
theorem lehmerPoly_eval_zero : lehmerPoly.eval 0 = 1 := by
  unfold lehmerPoly; simp

/-- `L(1) = −1`. Integer-level record of the final archimedean contradiction: no root of
`lehmerPoly` is `+1`. -/
theorem lehmerPoly_eval_one : lehmerPoly.eval 1 = -1 := by
  unfold lehmerPoly; simp

/-- `L(−1) = 1`. Integer-level record of the final archimedean contradiction: no root of
`lehmerPoly` is `−1`. -/
theorem lehmerPoly_eval_neg_one : lehmerPoly.eval (-1) = 1 := by
  unfold lehmerPoly; norm_num

/-- **Conjugation closure for integer polynomials.** If `z` is a root of `h ∈ ℤ[X]` over `ℂ`,
then `z̄` is also a root: integer coefficients are fixed by conjugation, so `aeval z̄ h` is the conjugate of
`aeval z h`. -/
theorem aeval_conj_of_aeval_int_eq_zero {h : ℤ[X]} {z : ℂ}
    (hz : aeval z h = 0) :
    aeval (starRingEnd ℂ z) h = 0 := by
  have key : aeval (starRingEnd ℂ z) h = starRingEnd ℂ (aeval z h) :=
    Polynomial.aeval_algHom_apply ((starRingEnd ℂ).toIntAlgHom) z h
  rw [key, hz, map_zero]

/-! ## §2a. The degrees of factors, from the reduction mod 2

`lehmerPoly mod 2 = mod2Q1 * mod2Target`, a product of two *distinct irreducible
quintics* (`mod2Target = lehmerTrace mod 2`, irreducible by §0; `mod2Q1 = X⁵+X³+X²+X+1`, its
reciprocal). So a monic integer factor of `lehmerPoly`, reduced mod 2, is a product of some of these two
primes, and its degree is `0`, `5` or `10`. -/

/-- The reciprocal quintic `X⁵ + X³ + X² + X + 1` over `𝔽₂` (the second factor of
`lehmerPoly mod 2`). -/
private noncomputable def mod2Q1 : (ZMod 2)[X] := X ^ 5 + X ^ 3 + X ^ 2 + X + 1

private lemma mod2Q1_natDegree : mod2Q1.natDegree = 5 := by unfold mod2Q1; compute_degree!

private lemma mod2Q1_monic : mod2Q1.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5 (le_of_eq mod2Q1_natDegree)
  unfold mod2Q1; simp [coeff_add, coeff_X_pow, coeff_X, coeff_one]

private lemma mod2Q1_ne_one : mod2Q1 ≠ 1 := by
  intro h; have h5 := mod2Q1_natDegree; rw [h, natDegree_one] at h5; omega

private lemma mod2Q1_no_root (x : ZMod 2) : mod2Q1.eval x ≠ 0 := by
  have h : ∀ y : ZMod 2, y ^ 5 + y ^ 3 + y ^ 2 + y + 1 ≠ 0 := by decide
  unfold mod2Q1
  simpa only [eval_add, eval_pow, eval_X, eval_one] using h x

/-- The `C 2 ↦ 0` witness: `(2 : ℤ[X])` maps to `0` over `𝔽₂`. -/
private lemma two_map_zero : ((2 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 := by
  rw [show (2 : ℤ[X]) = C 2 by norm_num, Polynomial.map_C,
      show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, C_0]

private lemma mod2Q1_no_linear (q : (ZMod 2)[X]) (hq : q.Monic) (h1 : q.natDegree = 1) :
    ¬ q ∣ mod2Q1 := by
  intro hdvd
  set c := q.coeff 0 with hc
  have hform := hq.eq_X_add_C h1
  have hroot : q.eval c = 0 := by
    rw [hform]; simp only [eval_add, eval_X, eval_C]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) c
  exact mod2Q1_no_root _ (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hroot)

private lemma mod2Q1_no_quad (q : (ZMod 2)[X]) (hq : q.Monic) (h2 : q.natDegree = 2) :
    ¬ q ∣ mod2Q1 := by
  intro hdvd
  have hform := quad_form q hq h2
  have hroot : ∀ x : ZMod 2, q.eval x ≠ 0 :=
    fun x hx => mod2Q1_no_root x (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hx)
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (q.coeff 0) with hb | hb
  · refine hroot 0 ?_; rw [hform, hb]; simp
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (q.coeff 1) with ha | ha
    · refine hroot 1 ?_; rw [hform, ha, hb]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]; decide
    · have hq_eq : q = X ^ 2 + X + 1 := by rw [hform, ha, hb, C_1, one_mul]
      have hkey : q * (X ^ 3 + X ^ 2 + X + 1) = mod2Q1 + X := by
        have hz : ((X ^ 2 + X + 1 : ℤ[X]) * (X ^ 3 + X ^ 2 + X + 1)
              - ((X ^ 5 + X ^ 3 + X ^ 2 + X + 1) + X)).map (Int.castRingHom (ZMod 2)) = 0 := by
          rw [show (X ^ 2 + X + 1 : ℤ[X]) * (X ^ 3 + X ^ 2 + X + 1)
                - ((X ^ 5 + X ^ 3 + X ^ 2 + X + 1) + X)
                = 2 * (X ^ 4 + X ^ 3 + X ^ 2) by ring, Polynomial.map_mul, two_map_zero, zero_mul]
        rw [Polynomial.map_sub, sub_eq_zero] at hz
        rw [hq_eq]
        simpa [mod2Q1, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one] using hz
      have hdvdX : q ∣ X := by
        have hs : q ∣ mod2Q1 + X := ⟨X ^ 3 + X ^ 2 + X + 1, hkey.symm⟩
        have := dvd_sub hs hdvd; simpa using this
      have hle := natDegree_le_of_dvd hdvdX X_ne_zero
      rw [h2, natDegree_X] at hle; omega

private lemma mod2Q1_irreducible : Irreducible mod2Q1 := by
  rw [mod2Q1_monic.irreducible_iff_lt_natDegree_lt mod2Q1_ne_one]
  intro q hq hmem
  rw [mod2Q1_natDegree] at hmem
  simp only [Finset.mem_Ioc] at hmem
  have : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases this with h1 | h2
  · exact mod2Q1_no_linear q hq h1
  · exact mod2Q1_no_quad q hq h2

private lemma mod2Target_irreducible : Irreducible mod2Target := by
  rw [← map_eq_mod2Target]; exact lehmerTrace_mod2_irreducible

private lemma mod2Q1_ne_mod2Target : mod2Q1 ≠ mod2Target := by
  intro h
  have hc : mod2Q1.coeff 4 = mod2Target.coeff 4 := by rw [h]
  rw [show mod2Q1.coeff 4 = 0 by unfold mod2Q1; simp [coeff_add, coeff_X_pow, coeff_X, coeff_one],
      show mod2Target.coeff 4 = 1 by unfold mod2Target; simp [coeff_add, coeff_X_pow, coeff_one]] at hc
  exact absurd hc (by decide)

/-- `lehmerPoly mod 2` factors as the two irreducible quintics. -/
private lemma lehmerPoly_map2 :
    lehmerPoly.map (Int.castRingHom (ZMod 2)) = mod2Q1 * mod2Target := by
  have hsub : ((X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
      - lehmerPoly).map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [show (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) - lehmerPoly
          = 2 * (X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2) by
          unfold lehmerPoly; ring,
        Polynomial.map_mul, two_map_zero, zero_mul]
  rw [Polynomial.map_sub, sub_eq_zero] at hsub
  rw [← hsub, Polynomial.map_mul]
  congr 1
  · simp [mod2Q1, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  · simp [mod2Target, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

private lemma mod2Quintics_coprime : IsCoprime mod2Q1 mod2Target := by
  apply isCoprime_of_irreducible_dvd (by rintro ⟨h0, _⟩; exact mod2Q1_irreducible.ne_zero h0)
  intro z hz hzQ1 hzQ2
  have e1 := hz.associated_of_dvd mod2Q1_irreducible hzQ1
  have e2 := hz.associated_of_dvd mod2Target_irreducible hzQ2
  exact mod2Q1_ne_mod2Target
    (Polynomial.eq_of_monic_of_associated mod2Q1_monic mod2Target_monic (e1.symm.trans e2))

/-- Over 𝔽₂ the trace quintic and its reverse give the two coprime primary factors of Lehmer's polynomial. -/
theorem lehmerPoly_mod2_reciprocal_factors :
    let f := lehmerTrace.map (Int.castRingHom (ZMod 2))
    f.coeff 0 ≠ 0 ∧ IsCoprime f f.reverse ∧
      lehmerPoly.map (Int.castRingHom (ZMod 2)) = f * f.reverse := by
  dsimp only
  rw [map_eq_mod2Target]
  have hrev : mod2Target.reverse = mod2Q1 := by
    ext n
    rw [coeff_reverse, mod2Target_natDegree]
    by_cases h : n ≤ 5
    · rw [revAt_le h]
      interval_cases n <;> norm_num [mod2Target, mod2Q1, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    · have hn : 5 < n := Nat.lt_of_not_ge h
      rw [revAt_eq_self_of_lt hn, coeff_eq_zero_of_natDegree_lt (mod2Target_natDegree ▸ hn),
        coeff_eq_zero_of_natDegree_lt (mod2Q1_natDegree ▸ hn)]
  rw [hrev]
  refine ⟨?_, mod2Quintics_coprime.symm, lehmerPoly_map2.trans (mul_comm _ _)⟩
  simp [mod2Target, coeff_add, coeff_X_pow, coeff_one]

/-- **Any monic factor of `lehmerPoly` has degree divisible by 5.** Reducing mod 2 gives a
sub-product of the two distinct irreducible quintics `mod2Q1`, `mod2Target`, so the factor's
degree is `0`, `5`, or `10`. Concrete replacement for the Frobenius-orbit degree constraint. -/
theorem lehmer_factor_natDegree_dvd_five {f : ℤ[X]} (hf : f.Monic) (hdvd : f ∣ lehmerPoly) :
    5 ∣ f.natDegree := by
  have hLmonic : lehmerPoly.Monic :=
    lehmerPoly_eq_trace ▸ poly_of_trace_monic lehmerTrace_coeff_five
  obtain ⟨g, hg⟩ := hdvd
  have hgm : g.Monic := hf.of_mul_monic_left (hg ▸ hLmonic)
  set f2 := f.map (Int.castRingHom (ZMod 2)) with hf2
  set g2 := g.map (Int.castRingHom (ZMod 2)) with hg2
  have hf2ne : f2 ≠ 0 := (hf.map _).ne_zero
  have hg2ne : g2 ≠ 0 := (hgm.map _).ne_zero
  have hprod : f2 * g2 = mod2Q1 * mod2Target := by
    rw [hf2, hg2, ← Polynomial.map_mul, ← hg, lehmerPoly_map2]
  have hdegf : f.natDegree = f2.natDegree := (hf.natDegree_map _).symm
  have hQ1ne : mod2Q1 ≠ 0 := mod2Q1_irreducible.ne_zero
  have hQ2ne : mod2Target ≠ 0 := mod2Target_irreducible.ne_zero
  have htot : f2.natDegree + g2.natDegree = 10 := by
    have h1 : (f2 * g2).natDegree = f2.natDegree + g2.natDegree :=
      Polynomial.natDegree_mul hf2ne hg2ne
    have h2 : (mod2Q1 * mod2Target).natDegree = 10 := by
      rw [Polynomial.natDegree_mul hQ1ne hQ2ne, mod2Q1_natDegree, mod2Target_natDegree]
    rw [hprod, h2] at h1; omega
  rw [hdegf]
  have hQ1p : Prime mod2Q1 := mod2Q1_irreducible.prime
  have hQ2p : Prime mod2Target := mod2Target_irreducible.prime
  have hcop := mod2Quintics_coprime
  have hQ1dvd : mod2Q1 ∣ f2 * g2 := by rw [hprod]; exact dvd_mul_right _ _
  have hQ2dvd : mod2Target ∣ f2 * g2 := by rw [hprod]; exact dvd_mul_left _ _
  rcases hQ1p.dvd_or_dvd hQ1dvd with hQ1f | hQ1g <;>
    rcases hQ2p.dvd_or_dvd hQ2dvd with hQ2f | hQ2g
  · have hboth : mod2Q1 * mod2Target ∣ f2 := hcop.mul_dvd hQ1f hQ2f
    have hge : 10 ≤ f2.natDegree := by
      have := natDegree_le_of_dvd hboth hf2ne
      rwa [Polynomial.natDegree_mul hQ1ne hQ2ne, mod2Q1_natDegree, mod2Target_natDegree] at this
    omega
  · have hd1 : 5 ≤ f2.natDegree := by
      have := natDegree_le_of_dvd hQ1f hf2ne; rwa [mod2Q1_natDegree] at this
    have hd2 : 5 ≤ g2.natDegree := by
      have := natDegree_le_of_dvd hQ2g hg2ne; rwa [mod2Target_natDegree] at this
    omega
  · have hd1 : 5 ≤ g2.natDegree := by
      have := natDegree_le_of_dvd hQ1g hg2ne; rwa [mod2Q1_natDegree] at this
    have hd2 : 5 ≤ f2.natDegree := by
      have := natDegree_le_of_dvd hQ2f hf2ne; rwa [mod2Target_natDegree] at this
    omega
  · have hboth : mod2Q1 * mod2Target ∣ g2 := hcop.mul_dvd hQ1g hQ2g
    have hge : 10 ≤ g2.natDegree := by
      have := natDegree_le_of_dvd hboth hg2ne
      rwa [Polynomial.natDegree_mul hQ1ne hQ2ne, mod2Q1_natDegree, mod2Target_natDegree] at this
    omega

private lemma norm_multiset_prod' (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod :=
  Multiset.induction_on s (by simp) (fun a t ih => by simp [ih])

/-- **The absolute value of the constant term is the product of the root norms.** For monic `h ∈ ℤ[X]`,
`|h(0)| = ∏_{z ∈ roots} ‖z‖`, the roots taken in `ℂ`: evaluate `h = ∏ (X − z_i)` at `0` and take norms. -/
theorem abs_eval_zero_eq_prod_norm_roots {h : ℤ[X]} (hm : h.Monic)
    (hsplit : (h.map (Int.castRingHom ℂ)).Splits) :
    ‖(algebraMap ℤ ℂ (h.eval 0))‖ =
      ((h.map (Int.castRingHom ℂ)).roots.map (‖·‖)).prod := by
  set q := h.map (Int.castRingHom ℂ) with hq
  have hqm : q.Monic := hm.map _
  have h0 : (algebraMap ℤ ℂ) (h.eval 0) = q.coeff 0 := by
    rw [hq, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
    rfl
  rw [h0, hsplit.coeff_zero_eq_prod_roots_of_monic hqm, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  exact norm_multiset_prod' _

/-! ## §2b. The closed disk, and a real root at `±1`

This is the `5 + 5` case of `lehmerPoly_irreducible`, in four steps.

1. **Choosing the factor** (`no_deg_five_split_of_root`). `λ` is a *simple* root of `lehmerPoly`
   (`lehmerPoly_aeval_derivative_ne_zero`), so it is a root of exactly one of the two quintic factors. For the
   *other* factor, the alternative `‖z‖ ≤ 1 ∨ z = λ` in `IsSalemPoly` leaves only the first case: all of its
   complex roots lie in the **closed unit disk**.
2. **Disk and product** (`no_disk_factor_deg_five`, steps 1–3). That factor's constant term divides
   `lehmerPoly(0) = 1`, so its absolute value is `1`, and `abs_eval_zero_eq_prod_norm_roots` reads this as "the
   product of the root norms is `1`". Reals in `[0,1]` whose product is `1` are all `1`, so **every** root of the
   factor has norm exactly `1`.
3. **A real root** (step 4). Over `ℝ` the factor is monic of degree `5`. Splitting off a monic real quadratic
   twice with `IsMonicOfDegree.eq_isMonicOfDegree_two_mul_isMonicOfDegree` (`5 = 2 + 2 + 1`) leaves a monic
   linear factor `X + C c`, hence the real root `−c`.
4. **`L(±1) ≠ 0`** (step 5). That real root has norm `1`, so it is `±1`; but `L(1) = −1` and
   `L(−1) = 1` (`lehmerPoly_eval_one`, `lehmerPoly_eval_neg_one`). ⊥ -/

/-- A multiset of reals in `[0,1]` has product in `[0,1]`. -/
private lemma prod_mem_unit_interval (s : Multiset ℝ) :
    (∀ a ∈ s, 0 ≤ a) → (∀ a ∈ s, a ≤ 1) → 0 ≤ s.prod ∧ s.prod ≤ 1 := by
  refine Multiset.induction_on s ?_ ?_
  · intro _ _; simp
  · intro a t ih hnn hle
    obtain ⟨h0, h1⟩ :=
      ih (fun b hb => hnn b (Multiset.mem_cons_of_mem hb))
        (fun b hb => hle b (Multiset.mem_cons_of_mem hb))
    have ha0 : 0 ≤ a := hnn a (by simp)
    have ha1 : a ≤ 1 := hle a (by simp)
    rw [Multiset.prod_cons]
    exact ⟨mul_nonneg ha0 h0, by nlinarith⟩

/-- Reals in `[0,1]` whose product is `1` are all `1`. (Mathlib's
`Multiset.all_one_of_le_one_le_of_prod_eq_one` is about factors `≥ 1` in an ordered monoid.) -/
private lemma all_eq_one_of_le_one_of_prod_eq_one {s : Multiset ℝ}
    (hnn : ∀ a ∈ s, 0 ≤ a) (hle : ∀ a ∈ s, a ≤ 1) (hprod : s.prod = 1) {a : ℝ} (ha : a ∈ s) :
    a = 1 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨h0, h1⟩ :=
    prod_mem_unit_interval t (fun b hb => hnn b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hle b (Multiset.mem_cons_of_mem hb))
  have ha0 : 0 ≤ a := hnn a (by simp)
  have ha1 : a ≤ 1 := hle a (by simp)
  rw [Multiset.prod_cons] at hprod
  exact le_antisymm ha1 (by nlinarith)

/-- **No monic degree-5 integer factor of `lehmerPoly` has all its complex roots in the closed
unit disk.**

Steps 1–3 show that every root norm is exactly `1`: the constant term divides `L(0) = 1`, so the
product of the norms is `1`. Steps 4–5 produce a real root (`5 = 2 + 2 + 1`), which has to be `±1`, against
`L(1) = −1` and `L(−1) = 1`. -/
private theorem no_disk_factor_deg_five {H : ℤ[X]} (hHm : H.Monic) (hH5 : H.natDegree = 5)
    (hdvd : H ∣ lehmerPoly)
    (hdisk : ∀ z ∈ (H.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1) : False := by
  -- (1) `|H(0)| = 1`: the constant term divides `L(0) = 1`.
  have h0dvd : H.eval 0 ∣ (1 : ℤ) := by
    have h : H.eval 0 ∣ lehmerPoly.eval 0 := Polynomial.eval_dvd hdvd
    rwa [lehmerPoly_eval_zero] at h
  have habs : ‖(algebraMap ℤ ℂ) (H.eval 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h0dvd) with h | h <;> rw [h] <;> simp
  -- (2) so the product of the root norms is `1`.
  have hprod := abs_eval_zero_eq_prod_norm_roots hHm (IsAlgClosed.splits _)
  rw [habs] at hprod
  -- (3) closed disk + product `1` ⟹ every root norm is exactly `1`.
  have hall : ∀ z ∈ (H.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := by
    have hnn : ∀ a ∈ (H.map (Int.castRingHom ℂ)).roots.map (‖·‖), 0 ≤ a := by
      intro a ha
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp ha
      exact norm_nonneg w
    have hle : ∀ a ∈ (H.map (Int.castRingHom ℂ)).roots.map (‖·‖), a ≤ 1 := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
      exact hdisk w hw
    intro z hz
    exact all_eq_one_of_le_one_of_prod_eq_one hnn hle hprod.symm (Multiset.mem_map_of_mem _ hz)
  -- (4) a real root, by peeling monic real quadratics: `5 = 2 + 2 + 1`.
  have hHRdeg : (H.map (Int.castRingHom ℝ)).natDegree = 3 + 2 := by
    rw [hHm.natDegree_map, hH5]
  have hHRm : IsMonicOfDegree (H.map (Int.castRingHom ℝ)) (3 + 2) := ⟨hHRdeg, hHm.map _⟩
  obtain ⟨q₁, q₂, -, hq₂, hHeq⟩ := hHRm.eq_isMonicOfDegree_two_mul_isMonicOfDegree
  obtain ⟨r₁, r₂, -, hr₂, hq₂eq⟩ :=
    (show IsMonicOfDegree q₂ (1 + 2) from hq₂).eq_isMonicOfDegree_two_mul_isMonicOfDegree
  obtain ⟨c, hc⟩ : ∃ c : ℝ, r₂ = X + C c :=
    ⟨r₂.coeff 0, hr₂.monic.eq_X_add_C hr₂.natDegree_eq⟩
  have hrootR : aeval (-c : ℝ) H = 0 := by
    rw [aeval_eq_eval_intCast_map, hHeq, hq₂eq, hc]; simp
  -- (5) that real root has norm `1`, hence is `±1` — and `L(±1) ≠ 0`.
  have hmemC : ((-c : ℝ) : ℂ) ∈ (H.map (Int.castRingHom ℂ)).roots := by
    refine (Polynomial.mem_roots ((hHm.map _).ne_zero)).mpr ?_
    have hz : aeval ((-c : ℝ) : ℂ) H = 0 := by rw [aeval_ofReal_int, hrootR]; simp
    rwa [aeval_eq_eval_intCast_map] at hz
  have hc1 : |(-c : ℝ)| = 1 := by
    have h := hall _ hmemC
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  obtain ⟨k, hk⟩ := hdvd
  have hLroot : aeval (-c : ℝ) lehmerPoly = 0 := by
    rw [hk, map_mul, hrootR, zero_mul]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hc1 with h1 | h1 <;> rw [h1] at hLroot <;>
    · rw [aeval_eq_eval_intCast_map] at hLroot
      norm_num [lehmerPoly] at hLroot

/-- **Choosing the factor.** Given monic quintics with `F · H = lehmerPoly` and `λ` a root
of `F`, the *other* factor `H` has all its complex roots in the closed unit disk, and
`no_disk_factor_deg_five` applies. That `λ` is not also a root of `H` is λ-simplicity
(`lehmerPoly_aeval_derivative_ne_zero`). -/
private theorem no_deg_five_split_of_root {F H : ℤ[X]} (hHm : H.Monic) (hH5 : H.natDegree = 5)
    (hFH : F * H = lehmerPoly) {lam : ℝ} (hlam1 : 1 < lam)
    (hdich : ∀ z ∈ (lehmerPoly.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 ∨ z = (lam : ℂ))
    (hFlam : aeval lam F = 0) : False := by
  have hdvd : H ∣ lehmerPoly := ⟨F, by rw [← hFH]; ring⟩
  have hLlam : aeval lam lehmerPoly = 0 := by rw [← hFH, map_mul, hFlam, zero_mul]
  -- λ-simplicity: it cannot be a root of both factors.
  have hsimple := lehmerPoly_aeval_derivative_ne_zero hlam1 hLlam
  have hHlam : aeval lam H ≠ 0 := by
    intro hz
    refine hsimple ?_
    rw [← hFH, Polynomial.derivative_mul]
    simp only [map_add, map_mul, hFlam, hz]
    ring
  refine no_disk_factor_deg_five hHm hH5 hdvd ?_
  intro z hz
  have hzL : z ∈ (lehmerPoly.map (Int.castRingHom ℂ)).roots :=
    Multiset.mem_of_le
      (Polynomial.roots.le_of_dvd (lehmerPoly_monic.map _).ne_zero (Polynomial.map_dvd _ hdvd)) hz
  rcases hdich z hzL with h | h
  · exact h
  · exact absurd (by
      have hroot : (H.map (Int.castRingHom ℂ)).eval ((lam : ℝ) : ℂ) = 0 :=
        (Polynomial.mem_roots ((hHm.map _).ne_zero)).mp (h ▸ hz)
      rw [← aeval_eq_eval_intCast_map, aeval_ofReal_int] at hroot
      exact_mod_cast hroot) hHlam

/-! ## §3. The main theorem -/

/-- **Lehmer's polynomial is irreducible over `ℤ`.**

The degree constraint `lehmer_factor_natDegree_dvd_five` (from the mod-2 factorization into two
irreducible quintics) forces every monic factor to have degree `0`, `5`, or `10`. Degrees `0`/`10`
give a unit factor immediately; the `5 × 5` split is the remaining Salem/archimedean case. -/
theorem lehmerPoly_irreducible : Irreducible lehmerPoly := by
  have hLm : lehmerPoly.Monic :=
    lehmerPoly_eq_trace ▸ poly_of_trace_monic lehmerTrace_coeff_five
  refine ⟨lehmerPoly_not_isUnit, ?_⟩
  intro f h hfh
  -- Leading coefficients are integer units multiplying to `1`.
  have hu : f.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfh]; exact hLm
  have hfu : IsUnit f.leadingCoeff := ⟨Units.mkOfMulEqOne _ _ hu, rfl⟩
  have hhu : IsUnit h.leadingCoeff := ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hu), rfl⟩
  have hfne : f ≠ 0 := by rintro rfl; simp at hu
  have hhne : h ≠ 0 := by rintro rfl; simp at hu
  -- Monicization of `f` to feed the degree lemma (`C uf * f`, with `uf² = 1`).
  have hufsq : f.leadingCoeff * f.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hfu with h1 | h1 <;> rw [h1] <;> ring
  have hCfne : (C f.leadingCoeff) ≠ 0 := by
    simp only [ne_eq, C_eq_zero]; exact fun hz => hfne (leadingCoeff_eq_zero.mp hz)
  have hFmonic : (C f.leadingCoeff * f).Monic := by
    rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hufsq]
  have hFdeg : (C f.leadingCoeff * f).natDegree = f.natDegree := by
    rw [Polynomial.natDegree_mul hCfne hfne, Polynomial.natDegree_C, zero_add]
  have hFdvd : (C f.leadingCoeff * f) ∣ lehmerPoly := ⟨C h.leadingCoeff * h, by
    rw [show C f.leadingCoeff * f * (C h.leadingCoeff * h)
          = C (f.leadingCoeff * h.leadingCoeff) * (f * h) by rw [C_mul]; ring,
        hu, map_one, one_mul, ← hfh]⟩
  have h5 : 5 ∣ f.natDegree := hFdeg ▸ lehmer_factor_natDegree_dvd_five hFmonic hFdvd
  -- Degrees sum to 10.
  have hdegsum : f.natDegree + h.natDegree = 10 := by
    have hLdeg : lehmerPoly.natDegree = 10 := by
      rw [lehmerPoly_eq_trace, poly_of_trace_natDegree lehmerTrace_coeff_five]
    rw [hfh, Polynomial.natDegree_mul hfne hhne] at hLdeg; exact hLdeg
  rcases (show f.natDegree = 0 ∨ f.natDegree = 5 ∨ f.natDegree = 10 by omega) with h0 | h5' | h10
  · -- `deg f = 0`: `f` is a unit constant.
    left
    have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hcoeff : f.coeff 0 = f.leadingCoeff := by rw [Polynomial.leadingCoeff, h0]
    rw [hfC, Polynomial.isUnit_C, hcoeff]; exact hfu
  · -- `deg f = deg h = 5`: excluded by §2b.
    exfalso
    have hh5 : h.natDegree = 5 := by omega
    -- Monicize `h` the same way `f` was monicized above, then `F · H = lehmerPoly`.
    have huhsq : h.leadingCoeff * h.leadingCoeff = 1 := by
      rcases Int.isUnit_iff.mp hhu with h1 | h1 <;> rw [h1] <;> ring
    have hChne : (C h.leadingCoeff) ≠ 0 := by
      simp only [ne_eq, C_eq_zero]; exact fun hz => hhne (leadingCoeff_eq_zero.mp hz)
    have hHmonic : (C h.leadingCoeff * h).Monic := by
      rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, huhsq]
    have hHdeg : (C h.leadingCoeff * h).natDegree = 5 := by
      rw [Polynomial.natDegree_mul hChne hhne, Polynomial.natDegree_C, zero_add, hh5]
    have hFdeg5 : (C f.leadingCoeff * f).natDegree = 5 := by rw [hFdeg, h5']
    have hFHeq : (C f.leadingCoeff * f) * (C h.leadingCoeff * h) = lehmerPoly := by
      rw [show (C f.leadingCoeff * f) * (C h.leadingCoeff * h)
            = C (f.leadingCoeff * h.leadingCoeff) * (f * h) by rw [C_mul]; ring,
          hu, map_one, one_mul, ← hfh]
    -- The Salem data for `lehmerPoly`: the unique root outside the closed disk.
    obtain ⟨-, -, lam, hlam1, hlamroot, hdich, -⟩ := lehmerPoly_isSalem
    have hlamR : aeval lam lehmerPoly = 0 := by
      rw [aeval_ofReal_int] at hlamroot; exact_mod_cast hlamroot
    -- λ sits in one of the two quintics; the other one is the closed-disk factor.
    have hsplit : aeval lam (C f.leadingCoeff * f) = 0 ∨ aeval lam (C h.leadingCoeff * h) = 0 := by
      rw [← hFHeq, map_mul] at hlamR
      exact mul_eq_zero.mp hlamR
    rcases hsplit with hL | hL
    · exact no_deg_five_split_of_root hHmonic hHdeg hFHeq hlam1 hdich hL
    · exact no_deg_five_split_of_root hFmonic hFdeg5 (by rw [mul_comm]; exact hFHeq) hlam1 hdich hL
  · -- `deg f = 10 ⟹ deg h = 0`: `h` is a unit constant.
    right
    have hh0 : h.natDegree = 0 := by omega
    have hhC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh0
    have hcoeff : h.coeff 0 = h.leadingCoeff := by rw [Polynomial.leadingCoeff, hh0]
    rw [hhC, Polynomial.isUnit_C, hcoeff]; exact hhu

/-! ## §4. Corollaries -/

set_option maxHeartbeats 800000 in
/-- `lehmerPoly` is the minimal polynomial over `ℤ` of **each** of its real roots.
The minimal polynomial divides `lehmerPoly`, and `lehmerPoly` is irreducible, so the two are associated; both
are monic, so they are equal. -/
theorem lehmerPoly_eq_minpoly_of_root {lam₀ : ℝ}
    (hroot : aeval lam₀ lehmerPoly = 0) (hint : IsIntegral ℤ lam₀) :
    minpoly ℤ lam₀ = lehmerPoly := by
  have hLm : lehmerPoly.Monic := lehmerPoly_monic
  have hmm : (minpoly ℤ lam₀).Monic := minpoly.monic hint
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  rcases lehmerPoly_irreducible.isUnit_or_isUnit hc with hu | hu
  · -- `minpoly` a unit ⟹ monic ⟹ `= 1` ⟹ `aeval λ₀ 1 = 1 ≠ 0`, contradiction
    exfalso
    have h1 : minpoly ℤ lam₀ = 1 := hmm.eq_one_of_isUnit hu
    have h0 := minpoly.aeval ℤ lam₀
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  · -- cofactor a unit ⟹ `minpoly` and `lehmerPoly` associated ⟹ equal (both monic)
    have hassoc : Associated (minpoly ℤ lam₀) lehmerPoly := by
      rw [hc]; exact associated_mul_unit_right _ _ hu
    exact Polynomial.eq_of_monic_of_associated hmm hLm hassoc

/-- **Lehmer's number is Salem**, for a given root: if `lam₀ > 1` is a real root of
`lehmerPoly` with `IsIntegral ℤ lam₀`, its minimal polynomial is Salem. -/
theorem lehmer_isSalem {lam₀ : ℝ} (hlam₀ : 1 < lam₀)
    (hroot : aeval lam₀ lehmerPoly = 0) (hint : IsIntegral ℤ lam₀) :
    IsSalem lam₀ := by
  refine ⟨hlam₀, hint, ?_⟩
  rw [lehmerPoly_eq_minpoly_of_root hroot hint]
  exact lehmerPoly_isSalem

/-- **Lehmer's number is a Salem number.**

`lehmer_isSalem` takes a root as a hypothesis, and this theorem supplies one. `lehmerPoly_isSalem` already
carries a real `lam > 1` with `aeval (lam : ℂ) lehmerPoly = 0`; `aeval_ofReal_int` brings the root back to
`ℝ`, and integrality follows from `lehmerPoly_monic`. -/
theorem exists_isSalem : ∃ lam : ℝ, 1 < lam ∧ aeval lam lehmerPoly = 0 ∧ IsSalem lam := by
  obtain ⟨-, -, lam, hlam1, hlamroot, -, -⟩ := lehmerPoly_isSalem
  have hlamR : aeval lam lehmerPoly = 0 := by
    rw [aeval_ofReal_int] at hlamroot; exact_mod_cast hlamroot
  have hint : IsIntegral ℤ lam := ⟨lehmerPoly, lehmerPoly_monic, hlamR⟩
  exact ⟨lam, hlam1, hlamR, lehmer_isSalem hlam1 hlamR hint⟩

/-! ## §5. The general theorem

**If the trace polynomial `q` is irreducible with a real root `> 2`, and `poly_of_trace q g` satisfies
`IsSalemPoly`, then `poly_of_trace q g` is irreducible**, for every `(q, g)`.

There is no hypothesis on `q` mod 2. For Lehmer's polynomial the reduction mod 2 gave two things: the
irreducibility of `lehmerTrace`, which is a hypothesis here, and the degree constraint of §2a. §2b used that
constraint to get a real root, which needs a factor of **odd** degree. Here instead:

* the factor `H` in the closed disk has all root norms `= 1` (steps 1–3, as in §2b), so its Mahler measure
  is `1` (`mahlerMeasure_eq_leadingCoeff_mul_prod_roots`);
* **Kronecker's theorem** (`Polynomial.pow_eq_one_of_mahlerMeasure_eq_one`) then makes every root of
  `H` a root of unity, whatever the degree of `H`;
* if `ζ ^ n = 1` then `y = ζ + ζ⁻¹` is a root of `q` *and* of `dickson 1 1 n - C 2`, because
  `dickson_one_one_eval_add_inv` gives `Dₙ(ζ + ζ⁻¹) = ζ ^ n + ζ⁻ⁿ = 2`;
* `q` irreducible ⟹ `q = minpoly ℤ y` ⟹ `q ∣ Dₙ - C 2`, so `Dₙ(y₀) = 2` too;
* but `y₀ > 2` writes as `s + s⁻¹` with `s > 1` (`fiber_real`), giving `Dₙ(y₀) = sⁿ + s⁻ⁿ > 2`. ⊥ -/

section General

variable {q : ℤ[X]} {g : ℕ}

/-- `q.natDegree ≤ g` with `q.coeff g = 1` makes `q` monic of degree exactly `g`. -/
theorem trace_monic (hq : q.natDegree ≤ g) (hlead : q.coeff g = 1) : q.Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one g hq hlead

/-! ### §5a. λ-simplicity, in general

Both halves of the argument in §1 generalize: the separability of `q`, and the derivative formula, since
`X_mul_derivative_poly_of_trace` is already stated for general `(q, g)`. -/

/-- **An irreducible integer polynomial has no repeated real root.** Generalizes
`lehmerTrace_aeval_derivative_ne_zero`. -/
theorem trace_aeval_derivative_ne_zero (hmon : q.Monic) (hqirr : Irreducible q)
    {y₀ : ℝ} (hy : Polynomial.aeval y₀ q = 0) :
    Polynomial.aeval y₀ (Polynomial.derivative q) ≠ 0 := by
  have hcast : (Int.castRingHom ℚ) = algebraMap ℤ ℚ := rfl
  have hirrQ : Irreducible (q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hqirr
  have hy' : Polynomial.aeval y₀ (q.map (Int.castRingHom ℚ)) = 0 := by
    rw [hcast, Polynomial.aeval_map_algebraMap]; exact hy
  have hne := hirrQ.separable.aeval_derivative_ne_zero hy'
  rw [Polynomial.derivative_map, hcast, Polynomial.aeval_map_algebraMap] at hne
  exact hne

/-- **λ is a simple root of `poly_of_trace q g`.** Generalizes
`lehmerPoly_aeval_derivative_ne_zero`: `lam · P′(lam) = lam^(g−1)·(lam²−1)·q′(y₀)`, and all three factors on the
right are nonzero. It uses irreducibility of the **trace** polynomial `q`, not of `poly_of_trace q g`. -/
theorem poly_of_trace_aeval_derivative_ne_zero (hg : 0 < g) (hq : q.natDegree ≤ g)
    (hlead : q.coeff g = 1) (hqirr : Irreducible q) {lam : ℝ} (hlam : 1 < lam)
    (hroot : Polynomial.aeval lam (poly_of_trace q g) = 0) :
    Polynomial.aeval lam (Polynomial.derivative (poly_of_trace q g)) ≠ 0 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hlam0 : lam ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlam)
  -- Step A: the trace value vanishes at `y₀ = lam + lam⁻¹`.
  have hsub := eval_poly_of_trace (K := ℝ) hq lam hlam0
  have hT0 : Polynomial.aeval (lam + lam⁻¹) q = 0 := by
    rw [hroot] at hsub
    exact (mul_eq_zero.mp hsub.symm).resolve_left (pow_ne_zero _ hlam0)
  -- Step B: the formal derivative identity, evaluated at `lam`.
  have hid := X_mul_derivative_poly_of_trace q g'
  have hev := congrArg (fun p : ℤ[X] => Polynomial.aeval (lam : ℝ) p) hid
  simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
    eq_intCast] at hev
  rw [hroot, mul_zero, zero_add] at hev
  -- Step C: devectorise the trace-derivative factor.
  have hdegT : (Polynomial.derivative q).natDegree ≤ g' := by
    have h := Polynomial.natDegree_derivative_le q
    omega
  rw [eval_poly_of_trace (K := ℝ) hdegT lam hlam0] at hev
  intro hcon
  rw [hcon, mul_zero] at hev
  have h1 : (lam : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (lam : ℝ) ^ g' ≠ 0 := pow_ne_zero _ hlam0
  exact mul_ne_zero h1 (mul_ne_zero h2
    (trace_aeval_derivative_ne_zero (trace_monic hq hlead) hqirr hT0)) hev.symm

/-! ### §5b. The factor in the closed disk: Kronecker and Dickson -/

/-- An irreducible monic integer polynomial is the minimal polynomial of each of its complex
roots. (`lehmerPoly_eq_minpoly_of_root` is the `ℝ` instance of the same three lines.) -/
theorem eq_minpoly_of_root_complex {p : ℤ[X]} (hmon : p.Monic) (hirr : Irreducible p)
    {y : ℂ} (hroot : Polynomial.aeval y p = 0) (hint : IsIntegral ℤ y) :
    minpoly ℤ y = p := by
  have hmm : (minpoly ℤ y).Monic := minpoly.monic hint
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  rcases hirr.isUnit_or_isUnit hc with hu | hu
  · exfalso
    have h1 : minpoly ℤ y = 1 := hmm.eq_one_of_isUnit hu
    have h0 := minpoly.aeval ℤ y
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  · exact Polynomial.eq_of_monic_of_associated hmm hmon
      (by rw [hc]; exact associated_mul_unit_right _ _ hu)

/-- **No monic factor of positive degree has all its complex roots in the closed unit disk.**
The general form of `no_disk_factor_deg_five`: steps 1–3 are the same, and Kronecker's theorem with Dickson
polynomials replaces the real root and `L(±1) ≠ 0`, so the degree of `H` does not matter. -/
theorem no_disk_factor_of_trace (hq : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (hqirr : Irreducible q) {y₀ : ℝ} (hy₀gt : 2 < y₀) (hy₀ : Polynomial.aeval y₀ q = 0)
    {H : ℤ[X]} (hHm : H.Monic) (hHdeg : 0 < H.natDegree) (hdvd : H ∣ poly_of_trace q g)
    (hdisk : ∀ z ∈ (H.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1) : False := by
  have hqmon : q.Monic := trace_monic hq hlead
  -- (1) `|H(0)| = 1`: the constant term divides `P(0) = q.coeff g = 1`.
  have hP0 : (poly_of_trace q g).eval 0 = 1 := by
    have h := eval_zero_poly_of_trace (K := ℤ) q g
    rw [hlead] at h
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h
  have h0dvd : H.eval 0 ∣ (1 : ℤ) := by
    have h : H.eval 0 ∣ (poly_of_trace q g).eval 0 := Polynomial.eval_dvd hdvd
    rwa [hP0] at h
  have habs : ‖(algebraMap ℤ ℂ) (H.eval 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h0dvd) with h | h <;> rw [h] <;> simp
  -- (2)–(3) product of root norms is `1`, hence every root norm is exactly `1`.
  have hprod := abs_eval_zero_eq_prod_norm_roots hHm (IsAlgClosed.splits _)
  rw [habs] at hprod
  have hall : ∀ z ∈ (H.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := by
    have hnn : ∀ a ∈ (H.map (Int.castRingHom ℂ)).roots.map (‖·‖), 0 ≤ a := by
      intro a ha; obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg w
    have hle : ∀ a ∈ (H.map (Int.castRingHom ℂ)).roots.map (‖·‖), a ≤ 1 := by
      intro a ha; obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha; exact hdisk w hw
    intro z hz
    exact all_eq_one_of_le_one_of_prod_eq_one hnn hle hprod.symm (Multiset.mem_map_of_mem _ hz)
  -- (4) `H` has Mahler measure `1`, so by Kronecker every root of `H` is a root of unity.
  have hmm : (H.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hHm.map _).leadingCoeff]
    rw [Multiset.prod_eq_one, norm_one, mul_one]
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ha
    rw [hall w hw, max_self]
  -- pick a root: `H` has positive degree over the algebraically closed `ℂ`.
  have hdegne : (H.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree ((hHm.map _).ne_zero), hHm.natDegree_map]
    exact_mod_cast hHdeg.ne'
  obtain ⟨zeta, hzeta⟩ := IsAlgClosed.exists_root _ hdegne
  have hzmem : zeta ∈ (H.map (Int.castRingHom ℂ)).roots :=
    (Polynomial.mem_roots ((hHm.map _).ne_zero)).mpr hzeta
  have hznorm : ‖zeta‖ = 1 := hall zeta hzmem
  have hz0 : zeta ≠ 0 := by intro h; rw [h, norm_zero] at hznorm; exact zero_ne_one hznorm
  obtain ⟨n, hn0, hzn⟩ :
      ∃ n, 0 < n ∧ zeta ^ n = 1 := by
    refine Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hmm hz0 ?_
    rwa [Polynomial.aroots, algebraMap_int_eq]
  -- (5) `y = ζ + ζ⁻¹` is a root of `q` and of `dickson 1 1 n - C 2`.
  have hzinv : zeta * zeta⁻¹ = 1 := mul_inv_cancel₀ hz0
  have hPz : Polynomial.aeval zeta (poly_of_trace q g) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    have hHz : Polynomial.aeval zeta H = 0 := by
      rw [aeval_eq_eval_intCast_map]; exact hzeta
    rw [hk, map_mul, hHz, zero_mul]
  have hyq : Polynomial.aeval (zeta + zeta⁻¹) q = 0 := by
    have h := eval_poly_of_trace (K := ℂ) hq zeta hz0
    rw [hPz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hz0)
  have hyD : Polynomial.aeval (zeta + zeta⁻¹)
      (Polynomial.dickson 1 (1 : ℤ) n - Polynomial.C 2) = 0 := by
    have hmapD : (Polynomial.dickson 1 (1 : ℤ) n).map (Int.castRingHom ℂ)
        = Polynomial.dickson 1 (1 : ℂ) n := by
      rw [Polynomial.map_dickson]; norm_num
    have hD := Polynomial.dickson_one_one_eval_add_inv zeta zeta⁻¹ hzinv n
    rw [inv_pow, hzn, inv_one] at hD
    rw [map_sub, aeval_eq_eval_intCast_map, hmapD, hD]
    norm_num [map_ofNat]
  -- `q` is the minimal polynomial of `y`, so `q ∣ dickson 1 1 n - C 2`.
  have hint : IsIntegral ℤ (zeta + zeta⁻¹) := ⟨q, hqmon, hyq⟩
  have hqdvd : q ∣ Polynomial.dickson 1 (1 : ℤ) n - Polynomial.C 2 := by
    rw [← eq_minpoly_of_root_complex hqmon hqirr hyq hint]
    exact minpoly.isIntegrallyClosed_dvd hint hyD
  -- so `Dₙ(y₀) = 2` as well.
  have hDy₀ : (Polynomial.dickson 1 (1 : ℝ) n).eval y₀ = 2 := by
    obtain ⟨c, hc⟩ := hqdvd
    have h : Polynomial.aeval y₀ (Polynomial.dickson 1 (1 : ℤ) n - Polynomial.C 2) = 0 := by
      rw [hc, map_mul, hy₀, zero_mul]
    have hmapD : (Polynomial.dickson 1 (1 : ℤ) n).map (Int.castRingHom ℝ)
        = Polynomial.dickson 1 (1 : ℝ) n := by
      rw [Polynomial.map_dickson]; norm_num
    rw [map_sub, aeval_eq_eval_intCast_map, hmapD] at h
    simp only [map_ofNat] at h
    linarith
  -- but `y₀ = s + s⁻¹` with `s > 1`, so `Dₙ(y₀) = sⁿ + s⁻ⁿ > 2`. ⊥
  obtain ⟨s, hs1, hsroot, -, -, -⟩ := fiber_real hy₀gt
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs1)
  have hsum : s + s⁻¹ = y₀ := by field_simp; linear_combination hsroot
  have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hD := Polynomial.dickson_one_one_eval_add_inv s s⁻¹ hsinv n
  rw [hsum, hDy₀, inv_pow] at hD
  have hsn : 1 < s ^ n := one_lt_pow₀ hs1 (by omega)
  have hsnpos : 0 < s ^ n := lt_trans zero_lt_one hsn
  have hclear : s ^ n * 2 = s ^ n * (s ^ n) + 1 := by
    rw [hD, mul_add, mul_inv_cancel₀ (ne_of_gt hsnpos)]
  nlinarith [mul_pos (sub_pos.mpr hsn) (sub_pos.mpr hsn)]

/-- **Factor selection, in general.** Given a monic split `F · H = poly_of_trace q g` with `λ` a
root of `F` and `H` of positive degree, `H`'s roots all lie in the closed unit disk — and
`no_disk_factor_of_trace` closes it out. -/
theorem no_split_of_root_of_trace (hg : 0 < g) (hq : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (hqirr : Irreducible q) {y₀ : ℝ} (hy₀gt : 2 < y₀) (hy₀ : Polynomial.aeval y₀ q = 0)
    {F H : ℤ[X]} (hHm : H.Monic) (hHdeg : 0 < H.natDegree)
    (hFH : F * H = poly_of_trace q g) {lam : ℝ} (hlam1 : 1 < lam)
    (hdich : ∀ z ∈ ((poly_of_trace q g).map (Int.castRingHom ℂ)).roots,
      ‖z‖ ≤ 1 ∨ z = (lam : ℂ))
    (hFlam : Polynomial.aeval lam F = 0) : False := by
  have hdvd : H ∣ poly_of_trace q g := ⟨F, by rw [← hFH]; ring⟩
  have hPlam : Polynomial.aeval lam (poly_of_trace q g) = 0 := by
    rw [← hFH, map_mul, hFlam, zero_mul]
  -- λ-simplicity ⟹ λ is not also a root of `H`.
  have hsimple := poly_of_trace_aeval_derivative_ne_zero hg hq hlead hqirr hlam1 hPlam
  have hHlam : Polynomial.aeval lam H ≠ 0 := by
    intro hz
    refine hsimple ?_
    rw [← hFH, Polynomial.derivative_mul]
    simp only [map_add, map_mul, hFlam, hz]
    ring
  refine no_disk_factor_of_trace hq hlead hqirr hy₀gt hy₀ hHm hHdeg hdvd ?_
  intro z hz
  have hPmon : (poly_of_trace q g).Monic := poly_of_trace_monic hlead
  have hzP : z ∈ ((poly_of_trace q g).map (Int.castRingHom ℂ)).roots :=
    Multiset.mem_of_le
      (Polynomial.roots.le_of_dvd (hPmon.map _).ne_zero (Polynomial.map_dvd _ hdvd)) hz
  rcases hdich z hzP with h | h
  · exact h
  · exact absurd (by
      have hroot : (H.map (Int.castRingHom ℂ)).eval ((lam : ℝ) : ℂ) = 0 :=
        (Polynomial.mem_roots ((hHm.map _).ne_zero)).mp (h ▸ hz)
      rw [← aeval_eq_eval_intCast_map, aeval_ofReal_int] at hroot
      exact_mod_cast hroot) hHlam

/-- **The general theorem.** If the trace polynomial `q` is monic of degree `g`, **irreducible**,
has a real root `y₀ > 2`, and `poly_of_trace q g` satisfies `IsSalemPoly`, then
`poly_of_trace q g` is irreducible.

Combined with `is_salem_poly_of_trace_poly_roots` (which supplies the `IsSalemPoly` hypothesis from
sign checks on `q`), this is the statement the decision procedure needs: **every Salem certificate
the trace transform emits certifies a Salem *number*, not merely a Salem polynomial.** -/
theorem irreducible_poly_of_trace (hg : 0 < g) (hq : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (hqirr : Irreducible q) {y₀ : ℝ} (hy₀gt : 2 < y₀) (hy₀ : Polynomial.aeval y₀ q = 0)
    (hsalem : IsSalemPoly (poly_of_trace q g)) :
    Irreducible (poly_of_trace q g) := by
  have hPm : (poly_of_trace q g).Monic := poly_of_trace_monic hlead
  have hPdeg : (poly_of_trace q g).natDegree = 2 * g := poly_of_trace_natDegree hlead
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hPdeg] at h0; omega
  intro f h hfh
  have hu : f.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfh]; exact hPm
  have hfu : IsUnit f.leadingCoeff := ⟨Units.mkOfMulEqOne _ _ hu, rfl⟩
  have hhu : IsUnit h.leadingCoeff := ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hu), rfl⟩
  have hfne : f ≠ 0 := by rintro rfl; simp at hu
  have hhne : h ≠ 0 := by rintro rfl; simp at hu
  -- The degree-0 branches give a unit factor outright.
  by_cases hf0 : f.natDegree = 0
  · left
    have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hcoeff : f.coeff 0 = f.leadingCoeff := by rw [Polynomial.leadingCoeff, hf0]
    rw [hfC, Polynomial.isUnit_C, hcoeff]; exact hfu
  by_cases hh0 : h.natDegree = 0
  · right
    have hhC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh0
    have hcoeff : h.coeff 0 = h.leadingCoeff := by rw [Polynomial.leadingCoeff, hh0]
    rw [hhC, Polynomial.isUnit_C, hcoeff]; exact hhu
  -- Both factors have positive degree: monicize and derive a contradiction.
  exfalso
  have hufsq : f.leadingCoeff * f.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hfu with h1 | h1 <;> rw [h1] <;> ring
  have huhsq : h.leadingCoeff * h.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hhu with h1 | h1 <;> rw [h1] <;> ring
  have hCfne : (C f.leadingCoeff) ≠ 0 := by
    simp only [ne_eq, C_eq_zero]; exact fun hz => hfne (leadingCoeff_eq_zero.mp hz)
  have hChne : (C h.leadingCoeff) ≠ 0 := by
    simp only [ne_eq, C_eq_zero]; exact fun hz => hhne (leadingCoeff_eq_zero.mp hz)
  have hFmonic : (C f.leadingCoeff * f).Monic := by
    rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hufsq]
  have hHmonic : (C h.leadingCoeff * h).Monic := by
    rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, huhsq]
  have hFdeg : (C f.leadingCoeff * f).natDegree = f.natDegree := by
    rw [Polynomial.natDegree_mul hCfne hfne, Polynomial.natDegree_C, zero_add]
  have hHdeg : (C h.leadingCoeff * h).natDegree = h.natDegree := by
    rw [Polynomial.natDegree_mul hChne hhne, Polynomial.natDegree_C, zero_add]
  have hFHeq : (C f.leadingCoeff * f) * (C h.leadingCoeff * h) = poly_of_trace q g := by
    rw [show (C f.leadingCoeff * f) * (C h.leadingCoeff * h)
          = C (f.leadingCoeff * h.leadingCoeff) * (f * h) by rw [C_mul]; ring,
        hu, map_one, one_mul, ← hfh]
  obtain ⟨-, -, lam, hlam1, hlamroot, hdich, -⟩ := hsalem
  have hlamR : Polynomial.aeval lam (poly_of_trace q g) = 0 := by
    rw [aeval_ofReal_int] at hlamroot; exact_mod_cast hlamroot
  have hsplit : Polynomial.aeval lam (C f.leadingCoeff * f) = 0
      ∨ Polynomial.aeval lam (C h.leadingCoeff * h) = 0 := by
    rw [← hFHeq, map_mul] at hlamR
    exact mul_eq_zero.mp hlamR
  rcases hsplit with hL | hL
  · exact no_split_of_root_of_trace hg hq hlead hqirr hy₀gt hy₀ hHmonic
      (by rw [hHdeg]; omega) hFHeq hlam1 hdich hL
  · exact no_split_of_root_of_trace hg hq hlead hqirr hy₀gt hy₀ hFmonic
      (by rw [hFdeg]; omega) (by rw [mul_comm]; exact hFHeq) hlam1 hdich hL

/-! ### §5c. The hypotheses can be met: the general theorem gives the Lehmer case

`irreducible_poly_of_trace` derives `False` from its hypotheses in two places, so it is worth
checking that they can hold together. `lehmerPoly_irreducible_of_trace` below proves §3's theorem from §5,
without the degree constraint of §2a and without §2b. The irreducibility of `lehmerTrace` still comes from
§0 and §1. -/

/-- `lehmerTrace` has a real root `> 2`, from the sign
change `T(2) = −1 < 0 < 159 = T(3)`. -/
theorem lehmerTrace_exists_root_gt_two :
    ∃ y₀ : ℝ, 2 < y₀ ∧ Polynomial.aeval y₀ lehmerTrace = 0 := by
  obtain ⟨y₀, hI, hr⟩ : ∃ x ∈ Set.Ioo (2 : ℝ) 3, Polynomial.aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [lehmerTrace_aeval]; norm_num)
      (by rw [lehmerTrace_aeval]; norm_num)
  exact ⟨y₀, hI.1, hr⟩

/-- **`lehmerPoly_irreducible`, from the general theorem**, without §2a and §2b. -/
theorem lehmerPoly_irreducible_of_trace : Irreducible lehmerPoly := by
  obtain ⟨y₀, hy₀gt, hy₀⟩ := lehmerTrace_exists_root_gt_two
  have h := irreducible_poly_of_trace (q := lehmerTrace) (g := 5) (by norm_num)
    (le_of_eq lehmerTrace_natDegree) lehmerTrace_coeff_five lehmerTrace_irreducible
    hy₀gt hy₀ (lehmerPoly_eq_trace ▸ lehmerPoly_isSalem)
  rwa [← lehmerPoly_eq_trace] at h

end General

end Salem

end Irreducibility
