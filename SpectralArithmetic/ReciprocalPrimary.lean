import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic

/-! Reciprocal primary spaces of a linear isometry. For a symplectic form they give
complementary Lagrangians. The proof also applies to any nondegenerate bilinear form. -/

namespace ReciprocalPrimary

open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (A : Module.End K V)

private theorem invariant_pow (hA : ∀ x y, B (A x) (A y) = B x y)
    (k : ℕ) (x y : V) : B ((A ^ k) x) ((A ^ k) y) = B x y := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ', Module.End.mul_apply, hA] using ih

/-- Moving a polynomial across an invariant pairing reverses its coefficients after a
common power of the isometry. The proof uses only nonnegative powers. -/
theorem pair_aeval_reverse (hA : ∀ x y, B (A x) (A y) = B x y)
    (f : K[X]) (x y : V) :
    B ((aeval A f) x) ((A ^ f.natDegree) y) = B x ((aeval A f.reverse) y) := by
  have hrev : f.reverse.natDegree < f.natDegree + 1 :=
    Nat.lt_succ_of_le (reverse_natDegree_le f)
  rw [aeval_eq_sum_range (p := f) A, aeval_eq_sum_range' hrev A]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul]
  rw [← Finset.sum_range_reflect (fun i => f.reverse.coeff i * B x ((A ^ i) y))
    (f.natDegree + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, coeff_reverse,
    revAt_le (Nat.sub_le f.natDegree i), Nat.sub_sub_self hin]
  congr 1
  calc
    B ((A ^ i) x) ((A ^ f.natDegree) y) =
        B ((A ^ i) x) ((A ^ i) ((A ^ (f.natDegree - i)) y)) := by
          rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hin]
    _ = _ := invariant_pow B A hA i _ _

private theorem ker_le_range (f g : K[X]) (hcop : IsCoprime f g) :
    LinearMap.ker (aeval A f) ≤ LinearMap.range (aeval A g) := by
  obtain ⟨u, v, huv⟩ := hcop
  intro y hy
  refine ⟨(aeval A v) y, ?_⟩
  have h := congrArg (fun p : K[X] => aeval A p y) huv
  rw [mul_comm v g] at h
  simpa only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.mem_ker.mp hy, map_zero, zero_add, Module.End.one_apply] using h

private theorem ker_isotropic (hA : ∀ x y, B (A x) (A y) = B x y)
    (f : K[X]) (hcop : IsCoprime f f.reverse) :
    LinearMap.ker (aeval A f) ≤ B.orthogonal (LinearMap.ker (aeval A f)) := by
  intro y hy x hx
  obtain ⟨w, rfl⟩ := ker_le_range A f f.reverse hcop hy
  change B x (aeval A f.reverse w) = 0
  rw [← pair_aeval_reverse B A hA, LinearMap.mem_ker.mp hx]
  simp

private theorem reverse_twice {f : K[X]} (hf0 : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have ht : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  have hd : f.reverse.natDegree = f.natDegree := by simp [reverse_natDegree, ht]
  ext i
  simp only [coeff_reverse, hd, revAt_invol]

/-- Coprime reciprocal factors of the characteristic polynomial of an isometry give
complementary self-orthogonal kernels of equal dimension. In particular, this applies
to a symplectic isometry and distinct monic reciprocal irreducibles over `𝔽₂`. -/
theorem lagrangian_primary_of_charpoly [FiniteDimensional K V]
    (f : K[X]) (hB : B.Nondegenerate)
    (hA : ∀ x y, B (A x) (A y) = B x y)
    (hf0 : f.coeff 0 ≠ 0) (hcop : IsCoprime f f.reverse)
    (hchar : A.charpoly = f * f.reverse) :
    let U := LinearMap.ker (aeval A f)
    let W := LinearMap.ker (aeval A f.reverse)
    IsCompl U W ∧ B.orthogonal U = U ∧ B.orthogonal W = W ∧
      Module.finrank K U = Module.finrank K W := by
  let U := LinearMap.ker (aeval A f)
  let W := LinearMap.ker (aeval A f.reverse)
  change IsCompl U W ∧ B.orthogonal U = U ∧ B.orthogonal W = W ∧
    Module.finrank K U = Module.finrank K W
  have hc : IsCompl U W := by
    refine ⟨disjoint_ker_aeval_of_isCoprime A hcop, codisjoint_iff.mpr ?_⟩
    change LinearMap.ker (aeval A f) ⊔ LinearMap.ker (aeval A f.reverse) = ⊤
    rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hcop, ← hchar, A.aeval_self_charpoly]
    exact LinearMap.ker_zero
  have hu : U ≤ B.orthogonal U := ker_isotropic B A hA f hcop
  have hw : W ≤ B.orthogonal W := ker_isotropic B A hA f.reverse
    (by simpa only [reverse_twice hf0] using hcop.symm)
  have hs := Submodule.finrank_add_eq_of_isCompl hc
  have hu' := Submodule.finrank_mono hu
  have hw' := Submodule.finrank_mono hw
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB U
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB W
  exact ⟨hc, (Submodule.eq_of_le_of_finrank_le hu (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_le hw (by omega)).symm, by omega⟩


/-- Over the binary field, distinct reciprocal irreducible factors suffice. The
isometry forces a nonzero constant term, and every nonzero binary polynomial is monic. -/
theorem lagrangian_primary_of_irreducible_mod_two {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (form : LinearMap.BilinForm (ZMod 2) E) (T : Module.End (ZMod 2) E)
    (p : (ZMod 2)[X]) (hform : form.Nondegenerate)
    (hisom : ∀ x y, form (T x) (T y) = form x y)
    (hirr : Irreducible p) (hdistinct : p ≠ p.reverse)
    (hchar : T.charpoly = p * p.reverse) :
    let U := LinearMap.ker (aeval T p)
    let W := LinearMap.ker (aeval T p.reverse)
    IsCompl U W ∧ form.orthogonal U = U ∧ form.orthogonal W = W ∧
      Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) W := by
  have hker : LinearMap.ker T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hform.1 x (fun y => by rw [← hisom, LinearMap.mem_ker.mp hx]; simp)
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hc
    have hdet : T.det = 0 := by simp [T.det_eq_sign_charpoly_coeff, hchar, mul_coeff_zero, hc]
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker
  have monic_of_ne_zero : ∀ q : (ZMod 2)[X], q ≠ 0 → q.Monic := by
    intro q hq
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (leadingCoeff_ne_zero.mpr hq)
  have hcop : IsCoprime p p.reverse := by
    apply (hirr.isCoprime_or_dvd p.reverse).resolve_right
    intro hdvd
    exact hdistinct (eq_of_monic_of_dvd_of_natDegree_le
      (monic_of_ne_zero _ hirr.ne_zero)
      (monic_of_ne_zero _ (mt reverse_eq_zero.mp hirr.ne_zero))
      hdvd (reverse_natDegree_le p)).symm
  exact lagrangian_primary_of_charpoly form T p hform hisom hp0 hcop hchar

end ReciprocalPrimary
