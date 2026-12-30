import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import SpectralArithmetic.Hecke

/-! # Salem polynomials and symplectic matrices

**Part 1.** The predicates `IsSalemPoly`, `IsSalem` and `IsSalemMonodromy`, and two explicit certificates.
* `symplectic_charpoly_reverse`: the characteristic polynomial of a symplectic matrix is reciprocal.
* `poly_of_trace` and `eval_poly_of_trace`: the trace transform `q ↦ x^g q(x + 1/x)`.
* `is_salem_poly_of_trace_poly_roots`: a criterion that turns root locations of `q` into `IsSalemPoly`.
* `lehmerPoly_isSalem`: Lehmer's polynomial satisfies `IsSalemPoly`; `smokeTestPoly_isSalem`: so does
  `x⁴ − x³ − x² − x + 1`.
* `lehmerMatrix_isSalemMonodromy`: an explicit matrix in `Sp(10, ℤ)` whose characteristic polynomial is
  Lehmer's (`lehmerMatrix_mem`, `lehmerMatrix_charpoly`).

These are statements about polynomials and matrices. The statement about the *number*, `IsSalem`, also needs
Lehmer's polynomial to be irreducible; that is `lehmerPoly_irreducible` and `exists_isSalem` in
`Irreducibility.lean`.

**Part 2.** `order_zero_preserved`: conjugating a left action by an algebra automorphism keeps it
commuting with the right action.
-/

/-! ## 1. Salem polynomials and the symplectic form

For the characteristic polynomial of a symplectic matrix, reciprocity (roots closed under `α ↔ 1/α`) is a
theorem: `symplectic_charpoly_reverse`.

`Sp(2g,ℤ)` is Mathlib's `symplecticGroup`, indexed over `l ⊕ l`. `det = 1` is a hypothesis where it is
needed, checked for each integer witness. -/

section Salem
open Polynomial Matrix

/-- Monic, reciprocal (`reverse = self`), with a unique root outside the closed unit disk, a real
`λ > 1`, and at least one root on the unit circle.

Irreducibility is **not** part of the definition. The clause on roots is about the root *set*
(`∀ z, ‖z‖ ≤ 1 ∨ z = λ`), so it admits `λ` with multiplicity: `q²` satisfies it when `q` does. A Salem
*number* also needs irreducibility; see `Irreducibility.lean` and `SalemPisotGap.lean`. -/
def IsSalemPoly (p : ℤ[X]) : Prop :=
  p.Monic ∧ p.reverse = p ∧
    ∃ lam : ℝ, 1 < lam ∧ aeval (lam : ℂ) p = 0 ∧
      (∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 ∨ z = (lam : ℂ)) ∧
      (∃ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1)

/-- A Salem *number*: an algebraic integer `α > 1` whose minimal polynomial is Salem. -/
def IsSalem (α : ℝ) : Prop := 1 < α ∧ IsIntegral ℤ α ∧ IsSalemPoly (minpoly ℤ α)

/-- A symplectic integer matrix whose characteristic polynomial is Salem. -/
def IsSalemMonodromy {l : Type*} [DecidableEq l] [Fintype l]
    (M : Matrix (l ⊕ l) (l ⊕ l) ℤ) : Prop :=
  M ∈ symplecticGroup l ℤ ∧ IsSalemPoly M.charpoly

/-! ### Root trichotomy for reciprocal polynomials

`IsSalemPoly`'s root clause is a **dichotomy** — `‖z‖ ≤ 1 ∨ z = λ` — deliberately stated on the
root *set*, multiplicity-agnostic (see the `q²` warning above). Combined with the reciprocity clause
`p.reverse = p` it upgrades to a **trichotomy**: every root norm is `λ`, `λ⁻¹`, or exactly `1`.

This is the structural fact the Salem endgame rides on, and it is reusable for any `IsSalemPoly` —
it says nothing about Lehmer specifically. Note it still asserts nothing about *multiplicity*: λ
could a priori repeat. That is a separate question (λ-simplicity), settled elsewhere. -/

/-- **Root inversion for reciprocal polynomials.** If `p.reverse = p` and `z ≠ 0` is a root of `p`
over `ℂ`, then so is `z⁻¹`. The engine is upstream `eval₂_reverse_eq_zero_iff`. -/
theorem isRoot_inv_of_reverse_eq {p : ℤ[X]} (hrev : p.reverse = p) {z : ℂ} (hz : z ≠ 0)
    (hroot : (p.map (Int.castRingHom ℂ)).IsRoot z) :
    (p.map (Int.castRingHom ℂ)).IsRoot z⁻¹ := by
  haveI : Invertible z := invertibleOfNonzero hz
  have h1 : Polynomial.eval₂ (Int.castRingHom ℂ) z p = 0 := by
    rwa [Polynomial.eval₂_eq_eval_map]
  have h2 : Polynomial.eval₂ (Int.castRingHom ℂ) (⅟z) p.reverse = 0 :=
    (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z p).mpr h1
  rw [hrev] at h2
  rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
  simpa [invOf_eq_inv] using h2

/-- A monic reciprocal polynomial has nonzero constant term — its `coeff 0` is the leading
coefficient, hence `1`. This is what makes `0` never a root, so inversion is total on roots. -/
theorem coeff_zero_eq_one_of_monic_reverse {p : ℤ[X]} (hmon : p.Monic) (hrev : p.reverse = p) :
    p.coeff 0 = 1 := by
  have := Polynomial.coeff_zero_reverse p
  rw [hrev] at this
  rw [this, hmon.leadingCoeff]

/-- **The trichotomy.** For a Salem polynomial, every complex root has norm `λ`, `λ⁻¹`, or `1`.

Dichotomy gives `‖z‖ ≤ 1 ∨ z = λ`; applying it to `z⁻¹` as well (legal by
`isRoot_inv_of_reverse_eq`) closes the `‖z‖ ≤ 1` branch into `‖z‖ = λ⁻¹ ∨ ‖z‖ = 1`. -/
theorem IsSalemPoly.norm_trichotomy {p : ℤ[X]} (hp : IsSalemPoly p) :
    ∃ lam : ℝ, 1 < lam ∧
      ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ = lam ∨ ‖z‖ = lam⁻¹ ∨ ‖z‖ = 1 := by
  obtain ⟨hmon, hrev, lam, hlam1, hlamroot, hdich, hcirc⟩ := hp
  have hlam0 : (0 : ℝ) < lam := lt_trans one_pos hlam1
  refine ⟨lam, hlam1, fun z hz => ?_⟩
  have hpne : (p.map (Int.castRingHom ℂ)) ≠ 0 := by
    intro h
    rw [h] at hz
    simpa using hz
  have hzroot : (p.map (Int.castRingHom ℂ)).IsRoot z := (Polynomial.mem_roots hpne).mp hz
  -- `0` is never a root: the constant term is `1`.
  have hz0 : z ≠ 0 := by
    intro h
    have hc : p.coeff 0 = 1 := coeff_zero_eq_one_of_monic_reverse hmon hrev
    have h0 : (p.map (Int.castRingHom ℂ)).eval 0 = 0 := by
      have hev : (p.map (Int.castRingHom ℂ)).eval z = 0 := hzroot
      rwa [h] at hev
    rw [Polynomial.eval_zero_map, ← Polynomial.coeff_zero_eq_eval_zero, hc] at h0
    simp at h0
  have hznorm : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  rcases hdich z hz with hle | heq
  · -- `‖z‖ ≤ 1`: bring in the inverse root.
    have hinv : (p.map (Int.castRingHom ℂ)).IsRoot z⁻¹ :=
      isRoot_inv_of_reverse_eq hrev hz0 hzroot
    have hinvmem : z⁻¹ ∈ (p.map (Int.castRingHom ℂ)).roots :=
      (Polynomial.mem_roots hpne).mpr hinv
    rcases hdich _ hinvmem with hle' | heq'
    · -- both `‖z‖ ≤ 1` and `‖z⁻¹‖ ≤ 1` force `‖z‖ = 1`.
      right; right
      rw [norm_inv] at hle'
      have h1 : 1 ≤ ‖z‖ := by
        have hmul := mul_le_mul_of_nonneg_right hle' (le_of_lt hznorm)
        rwa [inv_mul_cancel₀ (ne_of_gt hznorm), one_mul] at hmul
      exact le_antisymm hle h1
    · -- `z⁻¹ = λ`, so `‖z‖ = λ⁻¹`.
      right; left
      have hn : ‖z⁻¹‖ = lam := by
        rw [heq', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
      rw [norm_inv] at hn
      rw [← hn, inv_inv]
  · left
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]

/-- **The shadow theorem — reciprocity is free for symplectic matrices.**

For `M ∈ Sp(l⊕l, ℤ)` with `det M = 1`, `charpoly(M).reverse = charpoly(M)`. So the reciprocity half
of `IsSalemPoly (charpoly M)` costs nothing on the symplectic side; the predicate content reduces to
root location. This is "reciprocity = the symplectic/polarization shadow" as one lemma.

Proof: `reverse(charpoly M) = charpolyRev M = charpoly(M⁻¹)` (via `charpoly_inv`, using `det = 1` and
`|l⊕l|` even); and `M⁻¹ = J·Mᵀ·J⁻¹` (from `M·J·Mᵀ = J`) is similar to `Mᵀ`, so
`charpoly(M⁻¹) = charpoly(Mᵀ) = charpoly(M)`. -/
theorem symplectic_charpoly_reverse {l : Type*} [DecidableEq l] [Fintype l]
    {M : Matrix (l ⊕ l) (l ⊕ l) ℤ} (hM : M ∈ symplecticGroup l ℤ) (hdet : M.det = 1) :
    M.charpoly.reverse = M.charpoly := by
  have hMunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (hdet ▸ isUnit_one)
  -- (A) reverse(charpoly M) = charpoly(M⁻¹); `det = 1` and even dimension kill the sign/scalar
  have hA : M.charpoly.reverse = M⁻¹.charpoly := by
    rw [Matrix.reverse_charpoly, Matrix.charpoly_inv M hMunit, hdet]
    simp [Ring.inverse_one]
  -- (B) charpoly(M⁻¹) = charpoly(M):  M⁻¹ = J Mᵀ J⁻¹  is similar to Mᵀ
  have hJdet : IsUnit (J l ℤ).det :=
    SymplecticGroup.symplectic_det (SymplecticGroup.J_mem l ℤ)
  have hJunit : IsUnit (J l ℤ) := (Matrix.isUnit_iff_isUnit_det _).mpr hJdet
  have hmem : M * J l ℤ * Mᵀ = J l ℤ := (SymplecticGroup.mem_iff).mp hM
  have hrel : M⁻¹ = J l ℤ * Mᵀ * (J l ℤ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmem, Matrix.mul_nonsing_inv _ hJdet]
  have hB : M⁻¹.charpoly = M.charpoly := by
    rw [hrel, ← Matrix.charpoly_transpose M, ← hJunit.unit_spec]
    exact Matrix.charpoly_units_conj hJunit.unit Mᵀ
  rw [hA, hB]

/-! ### Trace-transform foundation — the fiber lemmas

Half of the decision procedure `p(x) = xᵍ q(x + 1/x)`: a real trace-root `y` of `q` lifts to two
roots of `p` in the fiber `x² − yx + 1`, whose type is fixed by where `y` sits relative to `±2`.
`y ∈ (−2,2)` ↦ a conjugate pair **on the unit circle**; `y > 2` ↦ a real pair `λ, 1/λ` with `λ > 1`.
These (plus `card_roots_le_degree`) are what reduce Salem-ness to sign checks on `q`. -/

/-- **Fiber on the circle.** For real `y` with `|y| < 2`, any complex root of `z² − y z + 1` lies on
the unit circle. -/
theorem fiber_on_circle {y : ℝ} (hy : |y| < 2) {z : ℂ}
    (hz : z ^ 2 - (y : ℂ) * z + 1 = 0) : ‖z‖ = 1 := by
  have hre : z.re ^ 2 - z.im ^ 2 - y * z.re + 1 = 0 := by
    have h := congrArg Complex.re hz
    simpa [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im] using h
  have him : (2 * z.re - y) * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h
    linear_combination h
  have hb : z.im ≠ 0 := by
    intro hb0
    rw [hb0] at hre; rw [abs_lt] at hy
    nlinarith [sq_nonneg (z.re - y / 2), hy.1, hy.2]
  have ha : z.re = y / 2 := by
    rcases mul_eq_zero.mp him with h | h
    · linarith
    · exact absurd h hb
  have hbsq : z.im ^ 2 = 1 - y ^ 2 / 4 := by nlinarith [hre, ha]
  have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; nlinarith [ha, hbsq]
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hnsq
  have hnn := norm_nonneg z
  have h3 : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · linarith

/-- **Fiber off the circle (real).** For real `y > 2`, the fiber `x² − y x + 1` has a real root
`λ > 1`, and its reciprocal `1/λ ∈ (0,1)` is the other root. This is the `y > 2`-trace-root ↦
Salem-pair half of the decision procedure (the single root outside the unit disk). -/
theorem fiber_real {y : ℝ} (hy : 2 < y) :
    ∃ lam : ℝ, 1 < lam ∧ lam ^ 2 - y * lam + 1 = 0 ∧
      lam⁻¹ ^ 2 - y * lam⁻¹ + 1 = 0 ∧ 0 < lam⁻¹ ∧ lam⁻¹ < 1 := by
  have hd2 : (0 : ℝ) ≤ y ^ 2 - 4 := by nlinarith
  have hd_sq : Real.sqrt (y ^ 2 - 4) ^ 2 = y ^ 2 - 4 := Real.sq_sqrt hd2
  have hd_nonneg : 0 ≤ Real.sqrt (y ^ 2 - 4) := Real.sqrt_nonneg _
  set d := Real.sqrt (y ^ 2 - 4)
  have hlam1 : 1 < (y + d) / 2 := by nlinarith [hd_nonneg]
  have hlam_pos : 0 < (y + d) / 2 := by linarith
  have hne : (y + d) / 2 ≠ 0 := ne_of_gt hlam_pos
  have hroot : ((y + d) / 2) ^ 2 - y * ((y + d) / 2) + 1 = 0 := by
    have e : ((y + d) / 2) ^ 2 - y * ((y + d) / 2) + 1 = (d ^ 2 - (y ^ 2 - 4)) / 4 := by ring
    rw [e, hd_sq]; ring
  refine ⟨(y + d) / 2, hlam1, hroot, ?_, inv_pos.mpr hlam_pos, ?_⟩
  · have h : ((y + d) / 2)⁻¹ ^ 2 - y * ((y + d) / 2)⁻¹ + 1
        = (((y + d) / 2) ^ 2 - y * ((y + d) / 2) + 1) * ((y + d) / 2)⁻¹ ^ 2 := by
      field_simp; ring
    rw [h, hroot, zero_mul]
  · nlinarith [mul_inv_cancel₀ hne, hlam1, inv_pos.mpr hlam_pos]

/-- Forward trace reconstruction (the polynomial-native side of the trace transform):
`poly_of_trace q g = Σᵢ (q.coeff i) · X^(g−i) · (X²+1)ⁱ`. For `deg q ≤ g` it satisfies the
substitution identity `p(x) = xᵍ · q(x + 1/x)` (`eval_poly_of_trace`). A certificate exhibits its
trace `q` and checks `p = poly_of_trace q g` by `decide`, reducing Salem-ness of the degree-`2g` `p`
to root analysis of the degree-`g` real polynomial `q` via the fiber lemmas. -/
noncomputable def poly_of_trace (q : ℤ[X]) (g : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (g + 1), C (q.coeff i) * X ^ (g - i) * (X ^ 2 + 1) ^ i

/-- **Substitution identity** — the trace transform as an evaluation identity. For `x ≠ 0` in a
field, `poly_of_trace q g` evaluated at `x` equals `xᵍ · q(x + 1/x)`. -/
theorem eval_poly_of_trace {K : Type*} [Field K] {q : ℤ[X]} {g : ℕ} (hq : q.natDegree ≤ g)
    (x : K) (hx : x ≠ 0) :
    aeval x (poly_of_trace q g) = x ^ g * aeval (x + x⁻¹) q := by
  rw [poly_of_trace, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hle : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have key : x ^ (g - i) * (x ^ 2 + 1) ^ i = x ^ g * (x + x⁻¹) ^ i := by
    have h : x ^ i * (x + x⁻¹) ^ i = (x ^ 2 + 1) ^ i := by
      rw [← mul_pow]; congr 1; rw [mul_add, mul_inv_cancel₀ hx]; ring
    calc x ^ (g - i) * (x ^ 2 + 1) ^ i
        = x ^ (g - i) * (x ^ i * (x + x⁻¹) ^ i) := by rw [h]
      _ = x ^ (g - i) * x ^ i * (x + x⁻¹) ^ i := by ring
      _ = x ^ g * (x + x⁻¹) ^ i := by rw [← pow_add, Nat.sub_add_cancel hle]
  simp only [map_mul, map_pow, aeval_X, map_add, map_one, eq_intCast, zsmul_eq_mul, map_intCast]
  rw [mul_assoc, key]; ring

/-! ### Formal derivative of the trace transform

`eval_poly_of_trace` is an *evaluation* identity — it holds only away from `0`, because the
substitution `x ↦ x + x⁻¹` is a **rational** map. So it cannot be differentiated inside `ℤ[X]`.
`poly_of_trace` is itself a polynomial definition, though, and there is a `ℤ[X]`
identity relating its formal derivative to that of the trace:

```
X · (poly_of_trace q (g+1))′ = (g+1)·poly_of_trace q (g+1) + (X²−1)·poly_of_trace q′ g
```

Evaluating at a root `λ` of `poly_of_trace q (g+1)` kills the first term and yields
`L′(λ) = λ^(g+1)·q′(y₀)·(1 − λ⁻²)` — algebraically, with no analysis. Stated at `g+1` so that no
`ℕ`-subtraction appears on the outer index (the identity is false at `g = 0` unless `deg q ≤ 0`). -/

/-- `X · (m · X^(m−1)) = m · X^m`, including `m = 0` where the coefficient kills both sides. -/
private lemma X_mul_natCast_pow_pred (m : ℕ) :
    X * (C (m : ℤ) * X ^ (m - 1)) = C (m : ℤ) * X ^ m := by
  cases m with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one]; push_cast; ring

/-- Single-monomial form: the derivative of `X^m · (X²+1)^(k+1)`, multiplied by `X`. -/
private lemma X_mul_derivative_mono (m k : ℕ) :
    X * derivative (X ^ m * (X ^ 2 + 1) ^ (k + 1))
      = C (m : ℤ) * (X ^ m * (X ^ 2 + 1) ^ (k + 1))
        + (2 * (C (k : ℤ) + 1)) * (X ^ (m + 2) * (X ^ 2 + 1) ^ k) := by
  rw [derivative_mul, derivative_X_pow, derivative_pow]
  simp only [derivative_add, derivative_X_pow, derivative_one, Nat.add_sub_cancel,
    pow_one, add_zero]
  cases m with
  | zero => simp; ring
  | succ j =>
    simp only [Nat.succ_sub_one, map_add, map_one, map_natCast, map_ofNat]
    push_cast
    ring

/-- **Formal derivative of the trace transform** — the algebraic companion to
`eval_poly_of_trace`. A genuine identity in `ℤ[X]`: no evaluation, no rational substitution, no
analysis. -/
theorem X_mul_derivative_poly_of_trace (q : ℤ[X]) (g : ℕ) :
    X * derivative (poly_of_trace q (g + 1))
      = C ((g : ℤ) + 1) * poly_of_trace q (g + 1)
        + (X ^ 2 - 1) * poly_of_trace (derivative q) g := by
  unfold poly_of_trace
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_range_succ' (fun i => X * derivative
      (C (q.coeff i) * X ^ (g + 1 - i) * (X ^ 2 + 1) ^ i)) (g + 1),
    Finset.sum_range_succ' (fun i => C ((g : ℤ) + 1) *
      (C (q.coeff i) * X ^ (g + 1 - i) * (X ^ 2 + 1) ^ i)) (g + 1)]
  -- the `i = 0` terms agree outright
  have base : X * derivative (C (q.coeff 0) * X ^ (g + 1 - 0) * (X ^ 2 + 1) ^ 0)
      = C ((g : ℤ) + 1) * (C (q.coeff 0) * X ^ (g + 1 - 0) * (X ^ 2 + 1) ^ 0) := by
    simp only [pow_zero, mul_one, Nat.sub_zero, derivative_C_mul, derivative_X_pow]
    rw [← mul_assoc, mul_comm X (C (q.coeff 0)), mul_assoc, ← mul_assoc _ _ (X ^ (g + 1 - 1))]
    simp only [Nat.add_sub_cancel]
    rw [mul_comm (C ((g : ℤ) + 1)), ← mul_assoc]
    push_cast
    ring
  -- the shifted terms match the `(X²−1)` sum termwise
  have key : ∀ i ∈ Finset.range (g + 1),
      X * derivative (C (q.coeff (i + 1)) * X ^ (g + 1 - (i + 1)) * (X ^ 2 + 1) ^ (i + 1))
        = C ((g : ℤ) + 1) *
            (C (q.coeff (i + 1)) * X ^ (g + 1 - (i + 1)) * (X ^ 2 + 1) ^ (i + 1))
          + (X ^ 2 - 1) *
            (C ((derivative q).coeff i) * X ^ (g - i) * (X ^ 2 + 1) ^ i) := by
    intro i hi
    have hle : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm : g + 1 - (i + 1) = g - i := by omega
    have hgsplit : (g : ℤ) = ((g - i : ℕ) : ℤ) + (i : ℤ) := by
      have h : (g - i) + i = g := Nat.sub_add_cancel hle
      exact_mod_cast (congrArg (Nat.cast : ℕ → ℤ) h).symm
    rw [hm, Polynomial.coeff_derivative, mul_assoc, derivative_C_mul,
      show X * (C (q.coeff (i + 1)) * derivative (X ^ (g - i) * (X ^ 2 + 1) ^ (i + 1)))
          = C (q.coeff (i + 1)) * (X * derivative (X ^ (g - i) * (X ^ 2 + 1) ^ (i + 1))) from by
        ring,
      X_mul_derivative_mono, hgsplit]
    simp only [map_mul, map_add, map_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, base]
  ring

/-- **Substitution core of the decision procedure** — the downward map `p.roots → q.roots`.
A nonzero root `z` of `p = poly_of_trace q g` yields a **real** value `w = z + 1/z` that is a root of
`q`, with `z² − w z + 1 = 0`. Since `w` is real (supplied by `hall`), the fiber lemmas
(`fiber_on_circle` for `|w|<2`, `fiber_real` for `w>2`) then control `z` — this is what avoids any
multiset root-counting: control flows downward, one root of `p` at a time. -/
theorem exists_real_fiber_of_root {q : ℤ[X]} {g : ℕ} (hq : q.natDegree ≤ g)
    (hall : ∀ w : ℂ, aeval w q = 0 → w.im = 0)
    {z : ℂ} (hz0 : z ≠ 0) (hz : aeval z (poly_of_trace q g) = 0) :
    ∃ w : ℝ, z ^ 2 - (w : ℂ) * z + 1 = 0 ∧ aeval (w : ℂ) q = 0 := by
  rw [eval_poly_of_trace hq z hz0] at hz
  have hqz : aeval (z + z⁻¹) q = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero g hz0)
  have him : (z + z⁻¹).im = 0 := hall _ hqz
  have hreal : z + z⁻¹ = ((z + z⁻¹).re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (z + z⁻¹)]
    rw [him]; simp
  refine ⟨(z + z⁻¹).re, ?_, hreal ▸ hqz⟩
  have hkey : z * z + 1 = ((z + z⁻¹).re : ℂ) * z := by
    have h : z * (z + z⁻¹) = ((z + z⁻¹).re : ℂ) * z := by rw [← hreal]; ring
    rwa [mul_add, mul_inv_cancel₀ hz0] at h
  linear_combination hkey

/-- `poly_of_trace q g` at `0` is the top trace coefficient, so with `q.coeff g = 1` the
constant term is a unit, giving `0` is not a root of `p` and `p ≠ 0`. -/
theorem eval_zero_poly_of_trace {K : Type*} [CommRing K] (q : ℤ[X]) (g : ℕ) :
    aeval (0 : K) (poly_of_trace q g) = algebraMap ℤ K (q.coeff g) := by
  rw [poly_of_trace, map_sum, Finset.sum_eq_single g]
  · simp
  · intro i hi hig
    have hlt : i < g := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hig
    simp [zero_pow (show g - i ≠ 0 by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h

/-- `aeval` of an integer polynomial at a real point equals the real evaluation cast to `ℂ`
(both directions of the ℝ↔ℂ root correspondence). -/
theorem aeval_ofReal_int (q : ℤ[X]) (w : ℝ) :
    aeval ((w : ℂ)) q = ((aeval w q : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n a => simp [aeval_monomial]

/-- **Part-5 helper.** For real `y` with `|y| < 2`, the fiber `x² − y x + 1` *has* a root on the unit
circle — the existential companion to `fiber_on_circle`. Witness `z = (y + i√(4−y²))/2`. -/
theorem fiber_circle_exists {y : ℝ} (hy : |y| < 2) :
    ∃ z : ℂ, z ^ 2 - (y : ℂ) * z + 1 = 0 ∧ ‖z‖ = 1 := by
  have h4 : (0 : ℝ) ≤ 4 - y * y := by nlinarith [abs_lt.mp hy]
  have hb : Real.sqrt (4 - y * y) * Real.sqrt (4 - y * y) = 4 - y * y := Real.mul_self_sqrt h4
  refine ⟨⟨y / 2, Real.sqrt (4 - y * y) / 2⟩, ?_, ?_⟩
  · rw [Complex.ext_iff]
    refine ⟨?_, ?_⟩ <;>
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.zero_im] <;> nlinarith [hb]
  · have hnsq : Complex.normSq ⟨y / 2, Real.sqrt (4 - y * y) / 2⟩ = 1 := by
      rw [Complex.normSq_mk]; nlinarith [hb]
    have h2 : ‖(⟨y / 2, Real.sqrt (4 - y * y) / 2⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact hnsq
    nlinarith [norm_nonneg (⟨y / 2, Real.sqrt (4 - y * y) / 2⟩ : ℂ), h2,
      sq_nonneg (‖(⟨y / 2, Real.sqrt (4 - y * y) / 2⟩ : ℂ)‖ - 1)]

/-! #### Small lemmas -/

theorem natDegree_X_sq_add_one : ((X ^ 2 + 1 : ℤ[X])).natDegree = 2 := by
  compute_degree!

theorem monic_X_sq_add_one : ((X ^ 2 + 1 : ℤ[X])).Monic := by
  rw [← C_1]; exact monic_X_pow_add_C 1 (by norm_num)

theorem reflect_two_X_sq_add_one : ((X ^ 2 + 1 : ℤ[X])).reflect 2 = X ^ 2 + 1 := by
  have h1 : (1 : ℤ[X]) = X ^ 0 := (pow_zero X).symm
  rw [h1, reflect_add, reflect_monomial, reflect_monomial,
      revAt_le (le_refl 2), revAt_le (Nat.zero_le 2)]
  simp [add_comm]

theorem reflect_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext n
  simp [coeff_reflect, finset_sum_coeff]

/-! #### `poly_of_trace q g` is monic -/

theorem poly_of_trace_natDegree_le (q : ℤ[X]) (g : ℕ) :
    (poly_of_trace q g).natDegree ≤ 2 * g := by
  unfold poly_of_trace
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hle : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (C (q.coeff i) * X ^ (g - i) * (X ^ 2 + 1) ^ i).natDegree ≤ 0 + (g - i) + 2 * i := by
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      simp
    · calc ((X ^ 2 + 1 : ℤ[X]) ^ i).natDegree
          ≤ i * (X ^ 2 + 1 : ℤ[X]).natDegree := natDegree_pow_le
        _ = 2 * i := by rw [natDegree_X_sq_add_one]; ring
  omega

theorem poly_of_trace_coeff_top (q : ℤ[X]) (g : ℕ) :
    (poly_of_trace q g).coeff (2 * g) = q.coeff g := by
  unfold poly_of_trace
  rw [finset_sum_coeff, Finset.sum_eq_single g]
  · have hdeg : ((X ^ 2 + 1 : ℤ[X]) ^ g).natDegree = 2 * g := by
      rw [monic_X_sq_add_one.natDegree_pow, natDegree_X_sq_add_one]; ring
    rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul, ← hdeg,
        (monic_X_sq_add_one.pow g).coeff_natDegree, mul_one]
  · intro i hi hig
    have hlt : i < g := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hig
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (C (q.coeff i) * X ^ (g - i) * (X ^ 2 + 1) ^ i).natDegree ≤ 0 + (g - i) + 2 * i := by
      refine natDegree_mul_le.trans (add_le_add ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        simp
      · calc ((X ^ 2 + 1 : ℤ[X]) ^ i).natDegree
            ≤ i * (X ^ 2 + 1 : ℤ[X]).natDegree := natDegree_pow_le
          _ = 2 * i := by rw [natDegree_X_sq_add_one]; ring
    omega
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self g)) h

theorem poly_of_trace_natDegree {q : ℤ[X]} {g : ℕ} (hlead : q.coeff g = 1) :
    (poly_of_trace q g).natDegree = 2 * g := by
  refine le_antisymm (poly_of_trace_natDegree_le q g) (le_natDegree_of_ne_zero ?_)
  rw [poly_of_trace_coeff_top, hlead]; exact one_ne_zero

theorem poly_of_trace_monic {q : ℤ[X]} {g : ℕ} (hlead : q.coeff g = 1) :
    (poly_of_trace q g).Monic := by
  have h := poly_of_trace_coeff_top q g
  rw [hlead] at h
  exact monic_of_natDegree_le_of_coeff_eq_one _ (poly_of_trace_natDegree_le q g) h

/-! #### `poly_of_trace q g` is reciprocal (`reverse = self`) -/

theorem reflect_X_sq_add_one_pow (i : ℕ) :
    (((X ^ 2 + 1 : ℤ[X])) ^ i).reflect (2 * i) = (X ^ 2 + 1) ^ i := by
  induction i with
  | zero =>
      simp only [pow_zero]
      have h1 : (1 : ℤ[X]) = X ^ 0 := (pow_zero X).symm
      rw [h1, reflect_monomial]; simp [revAt_le]
  | succ n ih =>
      have hdegn : ((X ^ 2 + 1 : ℤ[X]) ^ n).natDegree ≤ 2 * n := by
        calc ((X ^ 2 + 1 : ℤ[X]) ^ n).natDegree
            ≤ n * (X ^ 2 + 1 : ℤ[X]).natDegree := natDegree_pow_le
          _ = 2 * n := by rw [natDegree_X_sq_add_one]; ring
      have hdeg2 : ((X ^ 2 + 1 : ℤ[X])).natDegree ≤ 2 := le_of_eq natDegree_X_sq_add_one
      have hw : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [pow_succ, hw, reflect_mul _ _ hdegn hdeg2, ih, reflect_two_X_sq_add_one]

theorem reflect_term {a : ℤ} {g i : ℕ} (hig : i ≤ g) :
    (C a * X ^ (g - i) * (X ^ 2 + 1) ^ i).reflect (2 * g)
      = C a * X ^ (g - i) * (X ^ 2 + 1) ^ i := by
  have hw : 2 * g = 2 * (g - i) + 2 * i := by omega
  have hdegX : (X ^ (g - i) : ℤ[X]).natDegree ≤ 2 * (g - i) := by
    rw [natDegree_X_pow]; omega
  have hdegP : ((X ^ 2 + 1 : ℤ[X]) ^ i).natDegree ≤ 2 * i := by
    calc ((X ^ 2 + 1 : ℤ[X]) ^ i).natDegree
        ≤ i * (X ^ 2 + 1 : ℤ[X]).natDegree := natDegree_pow_le
      _ = 2 * i := by rw [natDegree_X_sq_add_one]; ring
  rw [mul_assoc, hw, reflect_C_mul, reflect_mul _ _ hdegX hdegP, reflect_monomial,
      revAt_le (show g - i ≤ 2 * (g - i) by omega),
      show 2 * (g - i) - (g - i) = g - i from by omega,
      reflect_X_sq_add_one_pow, ← mul_assoc]

theorem poly_of_trace_reverse {q : ℤ[X]} {g : ℕ} (hlead : q.coeff g = 1) :
    (poly_of_trace q g).reverse = poly_of_trace q g := by
  unfold Polynomial.reverse
  rw [poly_of_trace_natDegree hlead]
  unfold poly_of_trace
  rw [reflect_finset_sum]
  exact Finset.sum_congr rfl fun i hi =>
    reflect_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-! #### The criterion -/

/-- **The decision procedure, soundness direction.** If the trace polynomial `q` has all complex
roots real (`hall`), all real roots either in `(−2,2)` or equal to a single `y₀ > 2` (`hloc`), with
`y₀` a root and at least one `(−2,2)` root, then `poly_of_trace q g` is a Salem polynomial. The count
(`hall`) is discharged per-instance by the certificate's cardinality squeeze; the converse is a
deliberate non-claim. -/
theorem is_salem_poly_of_trace_poly_roots {q : ℤ[X]} {g : ℕ} {y₀ : ℝ}
    (hq : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (hall : ∀ w : ℂ, aeval w q = 0 → w.im = 0)
    (hloc : ∀ w : ℝ, aeval w q = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 ∨ w = y₀)
    (hy₀gt : 2 < y₀) (hy₀ : aeval y₀ q = 0)
    (hcirc : ∃ w : ℝ, aeval w q = 0 ∧ w ∈ Set.Ioo (-2 : ℝ) 2) :
    IsSalemPoly (poly_of_trace q g) := by
  have hp0 : aeval (0 : ℂ) (poly_of_trace q g) = 1 := by
    rw [eval_zero_poly_of_trace, hlead, map_one]
  have hpne : poly_of_trace q g ≠ 0 := by intro h; rw [h] at hp0; simp at hp0
  have hmapne : (poly_of_trace q g).map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hpne
  have hroot_iff : ∀ z : ℂ,
      z ∈ ((poly_of_trace q g).map (Int.castRingHom ℂ)).roots ↔
        aeval z (poly_of_trace q g) = 0 := fun z => by
    rw [Polynomial.mem_roots hmapne]
    simp [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  obtain ⟨lam, hlam1, hlamroot, -, hinvpos, hinvlt⟩ := fiber_real hy₀gt
  have hlamne : lam ≠ 0 := ne_of_gt (lt_trans one_pos hlam1)
  have hsum : lam + lam⁻¹ = y₀ := by field_simp; linear_combination hlamroot
  have hlamCne : ((lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamne
  have hsumC : ((lam : ℂ)) + ((lam : ℂ))⁻¹ = (y₀ : ℂ) := by exact_mod_cast hsum
  have hsumC' : ((lam : ℂ)) + (((lam⁻¹ : ℝ)) : ℂ) = (y₀ : ℂ) := by exact_mod_cast hsum
  have hprod : ((lam : ℂ)) * (((lam⁻¹ : ℝ)) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hlamne
  have hlam_root : aeval ((lam : ℝ) : ℂ) (poly_of_trace q g) = 0 := by
    rw [eval_poly_of_trace hq _ hlamCne, hsumC, aeval_ofReal_int, hy₀]; simp
  have hdich : ∀ z ∈ ((poly_of_trace q g).map (Int.castRingHom ℂ)).roots,
      ‖z‖ ≤ 1 ∨ z = ((lam : ℝ) : ℂ) := by
    intro z hz
    have hz' : aeval z (poly_of_trace q g) = 0 := (hroot_iff z).mp hz
    have hz0 : z ≠ 0 := by intro h; rw [h, hp0] at hz'; exact one_ne_zero hz'
    obtain ⟨w, hfib, hwq⟩ := exists_real_fiber_of_root hq hall hz0 hz'
    have hwR : aeval w q = 0 := by rw [aeval_ofReal_int] at hwq; exact_mod_cast hwq
    rcases hloc w hwR with hIoo | hEq
    · exact Or.inl (le_of_eq (fiber_on_circle (abs_lt.mpr ⟨hIoo.1, hIoo.2⟩) hfib))
    · subst hEq
      have hfac : (z - ((lam : ℝ) : ℂ)) * (z - (((lam⁻¹ : ℝ)) : ℂ)) = 0 := by
        linear_combination hfib - z * hsumC' + hprod
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inr (sub_eq_zero.mp h)
      · left; rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinvpos]
        linarith
  obtain ⟨wc, hwcq, hwcIoo⟩ := hcirc
  obtain ⟨zc, hzcfib, hzcnorm⟩ := fiber_circle_exists (abs_lt.mpr ⟨hwcIoo.1, hwcIoo.2⟩)
  have hzc0 : zc ≠ 0 := by intro h; rw [h, norm_zero] at hzcnorm; exact zero_ne_one hzcnorm
  have hzcsum : zc + zc⁻¹ = (wc : ℂ) := by field_simp; linear_combination hzcfib
  have hzc_mem : zc ∈ ((poly_of_trace q g).map (Int.castRingHom ℂ)).roots := by
    refine (hroot_iff zc).mpr ?_
    rw [eval_poly_of_trace hq _ hzc0, hzcsum, aeval_ofReal_int, hwcq]; simp
  exact ⟨poly_of_trace_monic hlead, poly_of_trace_reverse hlead,
    lam, hlam1, hlam_root, hdich, zc, hzc_mem, hzcnorm⟩

/-- The Lehmer polynomial — degree-10 Salem, smallest known Mahler measure `≈ 1.176`. -/
noncomputable def lehmerPoly : ℤ[X] := X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- The degree-4 Salem polynomial `x⁴ − x³ − x² − x + 1` (trace quadratic `y² − y − 3`). -/
noncomputable def smokeTestPoly : ℤ[X] := X ^ 4 - X ^ 3 - X ^ 2 - X + 1

/-! #### Interval certificates for the roots -/

/-- Increasing sign change: `q(a) < 0 < q(b)` yields a root in `(a, b)`. -/
theorem exists_aeval_root_Ioo {q : ℤ[X]} {a b : ℝ} (hab : a < b)
    (ha : aeval a q < 0) (hb : 0 < aeval b q) :
    ∃ x ∈ Set.Ioo a b, aeval x q = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (aeval a q) (aeval b q) := ⟨ha, hb⟩
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Ioo hab.le (Polynomial.continuous_aeval q).continuousOn hmem
  exact ⟨x, hx, hx0⟩

/-- Decreasing sign change: `q(b) < 0 < q(a)` yields a root in `(a, b)`. -/
theorem exists_aeval_root_Ioo' {q : ℤ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < aeval a q) (hb : aeval b q < 0) :
    ∃ x ∈ Set.Ioo a b, aeval x q = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (aeval b q) (aeval a q) := ⟨hb, ha⟩
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Ioo' hab.le (Polynomial.continuous_aeval q).continuousOn hmem
  exact ⟨x, hx, hx0⟩

/-- **Cardinality squeeze.** `deg q ≤ g`, `coeff g = 1`, and a finset `S` of at least `g` distinct
real roots force every complex root of `q` to be the cast of an element of `S`. -/
theorem complex_root_mem_of_real_roots {q : ℤ[X]} {g : ℕ}
    (hdeg : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (S : Finset ℝ) (hcard : g ≤ S.card) (hS : ∀ w ∈ S, aeval w q = 0) :
    ∀ z : ℂ, aeval z q = 0 → ∃ w ∈ S, z = (w : ℂ) := by
  have hq0 : q ≠ 0 := fun h => by simp [h] at hlead
  set P : ℂ[X] := q.map (Int.castRingHom ℂ) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hq0
  have hroot_iff : ∀ z : ℂ, z ∈ P.roots ↔ aeval z q = 0 := fun z => by
    rw [hP, Polynomial.mem_roots hP0]
    simp [hP, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  set T : Finset ℂ := S.image ((↑·) : ℝ → ℂ) with hT
  have hTcard : T.card = S.card :=
    Finset.card_image_of_injective S Complex.ofReal_injective
  have hsub : T.val ⊆ P.roots := by
    intro z hzT
    rw [Finset.mem_val] at hzT
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hzT
    refine (hroot_iff _).mpr ?_
    rw [aeval_ofReal_int, hS w hwS]; simp
  have hle : T.val ≤ P.roots := (Multiset.le_iff_subset T.nodup).mpr hsub
  have hcards : P.roots.card ≤ T.val.card := by
    have h1 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have h2 : P.natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
    have : P.roots.card ≤ g := le_trans h1 (le_trans h2 hdeg)
    calc P.roots.card ≤ g := this
      _ ≤ S.card := hcard
      _ = T.card := hTcard.symm
      _ = T.val.card := rfl
  have heq : T.val = P.roots := Multiset.eq_of_le_of_card_le hle hcards
  intro z hz
  have hzT : z ∈ T := by rw [← Finset.mem_val, heq]; exact (hroot_iff z).mpr hz
  obtain ⟨w, hwS, hwz⟩ := Finset.mem_image.mp hzT
  exact ⟨w, hwS, hwz.symm⟩

/-- Squeeze corollary — `hall`: every complex root of `q` is real. -/
theorem all_roots_real_of_real_roots {q : ℤ[X]} {g : ℕ}
    (hdeg : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (S : Finset ℝ) (hcard : g ≤ S.card) (hS : ∀ w ∈ S, aeval w q = 0) :
    ∀ z : ℂ, aeval z q = 0 → z.im = 0 := by
  intro z hz
  obtain ⟨w, -, rfl⟩ := complex_root_mem_of_real_roots hdeg hlead S hcard hS z hz
  exact Complex.ofReal_im w

/-- Squeeze corollary — the `hloc` feeder: every real root of `q` lies in `S`. -/
theorem real_root_mem_of_real_roots {q : ℤ[X]} {g : ℕ}
    (hdeg : q.natDegree ≤ g) (hlead : q.coeff g = 1)
    (S : Finset ℝ) (hcard : g ≤ S.card) (hS : ∀ w ∈ S, aeval w q = 0) :
    ∀ w : ℝ, aeval w q = 0 → w ∈ S := by
  intro w hw
  have hz : aeval ((w : ℝ) : ℂ) q = 0 := by rw [aeval_ofReal_int, hw]; simp
  obtain ⟨w', hw'S, hww'⟩ := complex_root_mem_of_real_roots hdeg hlead S hcard hS _ hz
  exact (Complex.ofReal_inj.mp hww') ▸ hw'S

/-! ##### The degree-4 certificate (trace quadratic `y² − y − 3`) -/

noncomputable def smokeTrace : ℤ[X] := X ^ 2 - X - C 3

theorem smokeTrace_aeval (x : ℝ) : aeval x smokeTrace = x ^ 2 - x - 3 := by
  unfold smokeTrace; simp [map_ofNat]

theorem smokeTrace_natDegree : smokeTrace.natDegree = 2 := by unfold smokeTrace; compute_degree!

theorem smokeTrace_coeff_two : smokeTrace.coeff 2 = 1 := by
  unfold smokeTrace; simp [coeff_sub, coeff_X_pow, coeff_X]

theorem smokeTestPoly_eq_trace : smokeTestPoly = poly_of_trace smokeTrace 2 := by
  have c0 : smokeTrace.coeff 0 = -3 := by
    unfold smokeTrace; simp [coeff_sub, coeff_X_pow, coeff_X]
  have c1 : smokeTrace.coeff 1 = -1 := by
    unfold smokeTrace; simp [coeff_sub, coeff_X_pow, coeff_X]
  unfold smokeTestPoly poly_of_trace
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      c0, c1, smokeTrace_coeff_two]
  simp only [map_neg, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

theorem smokeTestPoly_isSalem : IsSalemPoly smokeTestPoly := by
  have e := smokeTrace_aeval
  obtain ⟨w₁, hI₁, hr₁⟩ : ∃ x ∈ Set.Ioo (-2 : ℝ) (-1), aeval x smokeTrace = 0 :=
    exists_aeval_root_Ioo' (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  obtain ⟨y₀, hI₂, hr₂⟩ : ∃ x ∈ Set.Ioo (2 : ℝ) 3, aeval x smokeTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  have hne : w₁ ≠ y₀ := by
    have h1 := hI₁.2; have h2 := hI₂.1; intro h; rw [h] at h1; linarith
  set S : Finset ℝ := {w₁, y₀} with hS
  have hcard : 2 ≤ S.card := by
    rw [hS, Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
  have hSroots : ∀ w ∈ S, aeval w smokeTrace = 0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hr₁
    · rw [Finset.mem_singleton.mp hw']; exact hr₂
  have hdeg : smokeTrace.natDegree ≤ 2 := le_of_eq smokeTrace_natDegree
  have hall := all_roots_real_of_real_roots hdeg smokeTrace_coeff_two S hcard hSroots
  have hmem := real_root_mem_of_real_roots hdeg smokeTrace_coeff_two S hcard hSroots
  have hloc : ∀ w : ℝ, aeval w smokeTrace = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 ∨ w = y₀ := by
    intro w hw
    rcases Finset.mem_insert.mp (hmem w hw) with rfl | hw'
    · exact Or.inl ⟨hI₁.1, by have := hI₁.2; linarith⟩
    · exact Or.inr (Finset.mem_singleton.mp hw')
  rw [smokeTestPoly_eq_trace]
  exact is_salem_poly_of_trace_poly_roots hdeg smokeTrace_coeff_two hall hloc
    hI₂.1 hr₂ ⟨w₁, hr₁, hI₁.1, by have := hI₁.2; linarith⟩

/-! ##### Lehmer certificate (trace quintic `y⁵+y⁴−5y³−5y²+4y+3`) -/

noncomputable def lehmerTrace : ℤ[X] :=
  X ^ 5 + X ^ 4 - C 5 * X ^ 3 - C 5 * X ^ 2 + C 4 * X + C 3

theorem lehmerTrace_aeval (x : ℝ) :
    aeval x lehmerTrace = x ^ 5 + x ^ 4 - 5 * x ^ 3 - 5 * x ^ 2 + 4 * x + 3 := by
  unfold lehmerTrace; simp [map_ofNat]

theorem lehmerTrace_natDegree : lehmerTrace.natDegree = 5 := by unfold lehmerTrace; compute_degree!

theorem lehmerTrace_coeff_five : lehmerTrace.coeff 5 = 1 := by
  unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]

theorem lehmerPoly_eq_trace : lehmerPoly = poly_of_trace lehmerTrace 5 := by
  have c0 : lehmerTrace.coeff 0 = 3 := by
    unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  have c1 : lehmerTrace.coeff 1 = 4 := by
    unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  have c2 : lehmerTrace.coeff 2 = -5 := by
    unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  have c3 : lehmerTrace.coeff 3 = -5 := by
    unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  have c4 : lehmerTrace.coeff 4 = 1 := by
    unfold lehmerTrace; simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  unfold lehmerPoly poly_of_trace
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      c0, c1, c2, c3, c4, lehmerTrace_coeff_five]
  simp only [map_neg, map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul]
  ring

theorem lehmerPoly_isSalem : IsSalemPoly lehmerPoly := by
  have e := lehmerTrace_aeval
  obtain ⟨w₁, hI₁, hr₁⟩ : ∃ x ∈ Set.Ioo (-2 : ℝ) (-9/5), aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  obtain ⟨w₂, hI₂, hr₂⟩ : ∃ x ∈ Set.Ioo (-9/5 : ℝ) (-1), aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo' (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  obtain ⟨w₃, hI₃, hr₃⟩ : ∃ x ∈ Set.Ioo (-1 : ℝ) 0, aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  obtain ⟨w₄, hI₄, hr₄⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo' (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  obtain ⟨y₀, hI₅, hr₅⟩ : ∃ x ∈ Set.Ioo (2 : ℝ) 3, aeval x lehmerTrace = 0 :=
    exists_aeval_root_Ioo (by norm_num) (by rw [e]; norm_num) (by rw [e]; norm_num)
  have h12 : w₁ < w₂ := lt_trans hI₁.2 hI₂.1
  have h23 : w₂ < w₃ := lt_trans hI₂.2 hI₃.1
  have h34 : w₃ < w₄ := lt_trans hI₃.2 hI₄.1
  have h45 : w₄ < y₀ := by have := hI₄.2; have := hI₅.1; linarith
  set S : Finset ℝ := {w₁, w₂, w₃, w₄, y₀} with hS
  have hcard : 5 ≤ S.card := by
    apply le_of_eq; symm
    rw [hS,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          exact ⟨by linarith, by linarith, by linarith⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
          exact ⟨by linarith, by linarith⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact ne_of_lt h45),
        Finset.card_singleton]
  have hSroots : ∀ w ∈ S, aeval w lehmerTrace = 0 := by
    intro w hw
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [hr₁, hr₂, hr₃, hr₄, hr₅]
  have hdeg : lehmerTrace.natDegree ≤ 5 := le_of_eq lehmerTrace_natDegree
  have hall := all_roots_real_of_real_roots hdeg lehmerTrace_coeff_five S hcard hSroots
  have hmem := real_root_mem_of_real_roots hdeg lehmerTrace_coeff_five S hcard hSroots
  have hloc : ∀ w : ℝ, aeval w lehmerTrace = 0 → w ∈ Set.Ioo (-2 : ℝ) 2 ∨ w = y₀ := by
    intro w hw
    have hwS := hmem w hw
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hI₁.1, by have := hI₁.2; linarith⟩
    · exact Or.inl ⟨by have := hI₂.1; linarith, by have := hI₂.2; linarith⟩
    · exact Or.inl ⟨by have := hI₃.1; linarith, by have := hI₃.2; linarith⟩
    · exact Or.inl ⟨by have := hI₄.1; linarith, by have := hI₄.2; linarith⟩
    · exact Or.inr rfl
  rw [lehmerPoly_eq_trace]
  exact is_salem_poly_of_trace_poly_roots hdeg lehmerTrace_coeff_five hall hloc
    hI₅.1 hr₅ ⟨w₃, hr₃, by have := hI₃.1; linarith, by have := hI₃.2; linarith⟩

/-! ##### An explicit symplectic matrix with Lehmer's polynomial

`M = fromBlocks 0 (-I₅) I₅ B`, with `B` the symmetric tridiagonal matrix whose `charpoly` is the
trace quintic of Lehmer's polynomial. For the standard `J`, membership is a `decide`.
`charpoly M = lehmerPoly` is a block determinant identity, proven here **without a fraction field**: the
off-diagonal `−I₅` block is a unit over `ℤ[X]`, so a single left-multiply by the lower-triangular
`det = 1` matrix `fromBlocks 1 0 (1−D) 1` lands the bottom-right block on `1`, and
`det_fromBlocks_one₂₂` collapses the `10×10` to `det(1 + X·D) = det((X²+1)·1 − X·B)`, a `5×5`
tridiagonal determinant, `= lehmerPoly` by cofactor recursion (`det_succ_row_zero`). -/

/-- The symmetric tridiagonal `B` with `charpoly B =` the Lehmer trace quintic. -/
def lehmerB : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 1, 1, 1; 0, 0, 0, 1, -1]

/-- The explicit `10×10` integer symplectic matrix realizing Lehmer's number as a pseudo-Anosov-type
homological action (`charpoly = lehmerPoly`). -/
def lehmerMatrix : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℤ :=
  Matrix.fromBlocks 0 (-1) 1 lehmerB

/-- `lehmerMatrix ∈ Sp(5, ℤ)` — the symplectic condition `M·J·Mᵀ = J`, by `decide` on the explicit
integer matrix (Mathlib's standard `J`, no basis change). -/
theorem lehmerMatrix_mem : lehmerMatrix ∈ Matrix.symplecticGroup (Fin 5) ℤ := by
  rw [SymplecticGroup.mem_iff]; decide

/-- Local abbreviation for the `5×5` polynomial matrices the charpoly computation lives in. -/
private abbrev M5 := Matrix (Fin 5) (Fin 5) ℤ[X]

/-- The tridiagonal `5×5` determinant of `lehmerMatrix_charpoly`, over any commutative ring. A lemma of its own because
the kernel (v4.35) runs out of recursion depth when it is expanded over `ℤ[X]` inside that proof. -/
private theorem lehmer_tridiagonal_det {R : Type*} [CommRing R] (x : R) :
    (!![x ^ 2 + x + 1, -x, 0, 0, 0; -x, x ^ 2 + 1, -x, 0, 0; 0, -x, x ^ 2 + 1, -x, 0;
        0, 0, -x, x ^ 2 - x + 1, -x; 0, 0, 0, -x, x ^ 2 + x + 1] : Matrix (Fin 5) (Fin 5) R).det
      = x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := by
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_of_le_castSucc,
        Fin.succAbove_of_castSucc_lt]
  ring

/-- The block step of `lehmerMatrix_charpoly`, over any commutative ring (same reason): left-multiplying by the
lower-triangular `det = 1` matrix `fromBlocks 1 0 (1 - D) 1` and using `det_fromBlocks_one₂₂`. -/
private theorem det_fromBlocks_smul_one_neg_one {R : Type*} [CommRing R] (x : R) (D : Matrix (Fin 5) (Fin 5) R) :
    (fromBlocks (x • (1 : Matrix (Fin 5) (Fin 5) R)) 1 (-1) D).det = (1 + x • D).det := by
  have hLdet : (fromBlocks (1 : Matrix (Fin 5) (Fin 5) R) 0 (1 - D) 1).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have hmul : (fromBlocks (1 : Matrix (Fin 5) (Fin 5) R) 0 (1 - D) 1) * fromBlocks (x • 1) 1 (-1) D
      = fromBlocks (x • 1) 1 ((1 - D) * (x • 1) - 1) 1 := by
    rw [fromBlocks_multiply]; simp [sub_eq_add_neg]
  have halg : (x • (1 : Matrix (Fin 5) (Fin 5) R)) - 1 * ((1 - D) * (x • 1) - 1) = 1 + x • D := by
    rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_sub]; abel
  rw [← one_mul (fromBlocks (x • (1 : Matrix (Fin 5) (Fin 5) R)) 1 (-1) D).det, ← hLdet, ← det_mul, hmul,
    det_fromBlocks_one₂₂, halg]

/-- **`charpoly lehmerMatrix = lehmerPoly`.** The trace-transform block-determinant identity,
fraction-field-free (the `−I₅` block is a `ℤ[X]`-unit): a lower-triangular `det = 1` left-multiply +
`det_fromBlocks_one₂₂` collapses the `10×10` charmatrix to the `5×5` tridiagonal `(X²+1)·1 − X·B`,
whose cofactor expansion is Lehmer's polynomial. -/
theorem lehmerMatrix_charpoly : lehmerMatrix.charpoly = lehmerPoly := by
  have hneg : -(((-1 : Matrix (Fin 5) (Fin 5) ℤ)).map ⇑(C : ℤ →+* ℤ[X])) = (1 : M5) := by
    ext i j; simp [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
  have hchar : charmatrix lehmerMatrix
      = fromBlocks ((X : ℤ[X]) • (1 : M5)) 1 (-1)
          ((X : ℤ[X]) • (1 : M5) - lehmerB.map (C : ℤ →+* ℤ[X])) := by
    rw [charmatrix, RingHom.mapMatrix_apply, lehmerMatrix, fromBlocks_map,
        Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
        ← fromBlocks_one (l := Fin 5) (m := Fin 5) (α := ℤ[X]), fromBlocks_smul,
        sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [Matrix.map_zero, Matrix.map_one, hneg, sub_eq_add_neg]
  -- the reduced `5×5` is the tridiagonal `(X²+1)·1 − X·B`
  have hbridge : (1 : M5) + (X : ℤ[X]) • ((X : ℤ[X]) • 1 - lehmerB.map (C : ℤ →+* ℤ[X]))
      = !![X ^ 2 + X + 1, -X, 0, 0, 0; -X, X ^ 2 + 1, -X, 0, 0; 0, -X, X ^ 2 + 1, -X, 0;
           0, 0, -X, X ^ 2 - X + 1, -X; 0, 0, 0, -X, X ^ 2 + X + 1] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lehmerB, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.map_apply, smul_eq_mul] <;> ring
  exact (congrArg Matrix.det hchar).trans ((det_fromBlocks_smul_one_neg_one _ _).trans
    ((congrArg Matrix.det hbridge).trans (lehmer_tridiagonal_det (X : ℤ[X]))))

/-- `det lehmerMatrix = 1`, from `charpoly = lehmerPoly` (constant term `1`, dimension even) via
`det_eq_sign_charpoly_coeff`. This is the `det = 1` hypothesis the symplectic shadow theorem needs
(Mathlib only gives `IsUnit det = ±1` for `Sp`). -/
theorem lehmerMatrix_det : lehmerMatrix.det = 1 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, lehmerMatrix_charpoly, lehmerPoly]
  simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_X]

/-- **Reciprocity of `charpoly lehmerMatrix` through the symplectic shadow theorem**, independently
of the trace-transform route that `lehmerPoly_isSalem` uses internally (`poly_of_trace_reverse`).
A live use of `symplectic_charpoly_reverse` and a two-route consistency check: the palindromic
symmetry is forced *both* by the polynomial's construction *and* by `lehmerMatrix ∈ Sp(5, ℤ)`. -/
example : lehmerMatrix.charpoly.reverse = lehmerMatrix.charpoly :=
  symplectic_charpoly_reverse lehmerMatrix_mem lehmerMatrix_det

/-- **Lehmer's polynomial is the characteristic polynomial of an explicit `Sp(10, ℤ)` element.**
`lehmerMatrix ∈ Sp(10, ℤ)` by `decide`, and `charpoly lehmerMatrix = lehmerPoly`, which satisfies
`IsSalemPoly` (`lehmerPoly_isSalem`).

This is a statement about a polynomial and a matrix. That `lehmerPoly` is the minimal polynomial of Lehmer's
number is proved in `Irreducibility.lean` (`lehmerPoly_irreducible`, `lehmerPoly_eq_minpoly_of_root`,
`exists_isSalem`). The general statement is `Irreducibility.irreducible_poly_of_trace`: if `q` is monic of
degree `g`, irreducible, with a real root `> 2`, and `poly_of_trace q g` is `IsSalemPoly`, then
`poly_of_trace q g` is irreducible. -/
theorem lehmerMatrix_isSalemMonodromy : IsSalemMonodromy lehmerMatrix := by
  refine ⟨lehmerMatrix_mem, ?_⟩
  rw [lehmerMatrix_charpoly]
  exact lehmerPoly_isSalem

end Salem

/-! ## 2. Order zero is preserved by algebra automorphisms

For the regular bimodule, `[L_a, R_b] = 0` holds for every `a, b` by associativity. The statement here is
that conjugating the left action by a map `U` keeps it commuting with the right action. That needs `U` to
be an **algebra** automorphism `A ≃ₐ[ℝ] A`, not merely linear: for a bare `≃ₗ` the conclusion is false,
since the proof must split `U.symm (x * b)` and `U (a * _)` as products.
-/

variable {A : Type*} [Ring A] [Algebra ℝ A]

def L_act (a : A) : A →ₗ[ℝ] A := LinearMap.mulLeft ℝ a
def R_act (b : A) : A →ₗ[ℝ] A := LinearMap.mulRight ℝ b

/-- Conjugating the left action `L_a` by an **algebra** automorphism `U` keeps it
commuting with every right action `R_b`. The algebra-hom property is essential: both
`U.symm (x * b)` and `U (a * _)` must distribute over the product, which a bare linear
equivalence does not provide. -/
theorem order_zero_preserved (U : A ≃ₐ[ℝ] A) (a b : A) :
    (U.toLinearMap ∘ₗ L_act a ∘ₗ U.symm.toLinearMap) ∘ₗ R_act b =
    R_act b ∘ₗ (U.toLinearMap ∘ₗ L_act a ∘ₗ U.symm.toLinearMap) := by
  ext x
  simp only [LinearMap.comp_apply, L_act, R_act, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, AlgEquiv.toLinearMap_apply, map_mul,
    AlgEquiv.apply_symm_apply, mul_assoc]
