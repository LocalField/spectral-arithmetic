import SpectralArithmetic.FiniteDim.Umegaki
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Unitary invariance of the Umegaki divergence

`umegaki_conj_unitary`: `S(UρU*‖UσU*) = S(ρ‖σ)`.

The continuous functional calculus commutes with continuous star-algebra homomorphisms (Mathlib's
`StarAlgHomClass.map_cfc`), and conjugation by a unitary is one (`Unitary.conjStarAlgAut`). So
`matLog (u ρ u*) = u (matLog ρ) u*` (`matLog_conj_unitary`), and the rest is trace algebra.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Naturality of the calculus under conjugation -/

/-- **`cfc f (u a u*) = u (cfc f a) u*`** — the matrix instance of `StarAlgHomClass.map_cfc`,
taken along the conjugation automorphism `Unitary.conjStarAlgAut`. Continuity of the
automorphism is `fun_prop` (multiplication by constants on a matrix algebra); the calculus
predicate transports by `IsSelfAdjoint.conjugate`. -/
theorem cfc_conj_unitary (u : unitary (Matrix n n ℂ)) (f : ℝ → ℝ) (a : Matrix n n ℂ)
    (ha : IsSelfAdjoint a) (hf : ContinuousOn f (spectrum ℝ a)) :
    cfc f ((u : Matrix n n ℂ) * a * (star u : Matrix n n ℂ))
      = (u : Matrix n n ℂ) * cfc f a * (star u : Matrix n n ℂ) :=
  (StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) f a hf
    (show Continuous
        (fun x : Matrix n n ℂ => (u : Matrix n n ℂ) * x * (star u : Matrix n n ℂ)) by fun_prop)
    ha (ha.conjugate (u : Matrix n n ℂ))).symm

/-- **`log (uρu*) = u (log ρ) u*`.** The `Real.log` instance of `cfc_conj_unitary`; positivity
supplies the continuity side condition through `continuousOn_log_spectrum`. -/
theorem matLog_conj_unitary (u : unitary (Matrix n n ℂ)) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    matLog ((u : Matrix n n ℂ) * ρ * (star u : Matrix n n ℂ))
      = (u : Matrix n n ℂ) * matLog ρ * (star u : Matrix n n ℂ) :=
  cfc_conj_unitary u Real.log ρ (Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian)
    (continuousOn_log_spectrum hρ)

/-! ## Trace algebra -/

/-- Conjugation by a unitary leaves the trace fixed. -/
theorem trace_conj_unitary (u : unitary (Matrix n n ℂ)) (x : Matrix n n ℂ) :
    ((u : Matrix n n ℂ) * x * (star u : Matrix n n ℂ)).trace = x.trace := by
  rw [Matrix.trace_mul_cycle, (Unitary.mem_iff.mp u.2).1, Matrix.one_mul]

/-- Conjugation is multiplicative — the one algebraic fact the covariance proof needs beyond
naturality. (It is `map_mul` for `Unitary.conjStarAlgAut`, stated in the unbundled form the
rewrite chain below consumes.) -/
theorem conj_unitary_mul (u : unitary (Matrix n n ℂ)) (a b : Matrix n n ℂ) :
    ((u : Matrix n n ℂ) * a * (star u : Matrix n n ℂ)) *
        ((u : Matrix n n ℂ) * b * (star u : Matrix n n ℂ))
      = (u : Matrix n n ℂ) * (a * b) * (star u : Matrix n n ℂ) := by
  have h : (star (u : Matrix n n ℂ)) * (u : Matrix n n ℂ) = 1 := (Unitary.mem_iff.mp u.2).1
  simp only [mul_assoc, ← mul_assoc (star (u : Matrix n n ℂ)) (u : Matrix n n ℂ), h, one_mul]

/-! ## The covariance theorem -/

/-- **`S(UρU*‖UσU*) = S(ρ‖σ)`**: unitary covariance of the Umegaki divergence. Relative entropy
does not see a change of orthonormal frame: the divergence is a property of the *pair* of
states, not of the basis they are written in.

Proof: push `matLog` through the
conjugation (`matLog_conj_unitary`), collapse the middle `u* u = 1` (`conj_unitary_mul`), and
cycle the trace (`trace_conj_unitary`). -/
theorem umegaki_conj_unitary (u : unitary (Matrix n n ℂ)) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    umegaki ((u : Matrix n n ℂ) * ρ * (star u : Matrix n n ℂ))
        ((u : Matrix n n ℂ) * σ * (star u : Matrix n n ℂ)) = umegaki ρ σ := by
  rw [umegaki, umegaki, matLog_conj_unitary u hρ, matLog_conj_unitary u hσ,
    Matrix.mul_sub, conj_unitary_mul, conj_unitary_mul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    trace_conj_unitary, Matrix.mul_sub]

end SpectralArithmetic.FiniteDim
