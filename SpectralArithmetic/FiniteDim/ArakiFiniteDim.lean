import SpectralArithmetic.FiniteDim.KleinInequality
/-! # Araki relative entropy at finite dimension

Araki's relative entropy is defined in general through the relative modular
operator of Tomita–Takesaki, an unbounded operator on a standard-form Hilbert space. At finite dimension it
**evaluates to Umegaki's trace formula**: `araki_eq_umegaki`. So every statement about `umegaki` is also one about
`arakiEntropy`, for example its positivity (`arakiEntropy_nonneg`).

`logRelModular` is *defined* here as `L_{log ρψ} − R_{log ρφ}`. `Pedigree.lean` proves that it is the operator
logarithm of the relative modular operator `relModular : a ↦ ρψ a ρφ⁻¹`.

§3 gives the Frobenius structure: `relModular` is a product of two commuting positive self-adjoint operators for
the inner product `⟨a,b⟩_F = Tr(aᴴb)`.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## §1 Objects

The relative modular operator and its logarithm, both as plain maps on matrices. The hypotheses are on the
theorems. -/

/-- **Relative modular operator**, finite dimension: `Δ_{ψ,φ}(a) = ρψ a ρφ⁻¹`. In general this is
the unbounded operator `S*S` of Tomita's theory; here it is a polynomial map. -/
noncomputable def relModular (ρψ ρφ a : Matrix n n ℂ) : Matrix n n ℂ := ρψ * a * ρφ⁻¹

/-- **Logarithm of the relative modular operator**, *defined* as the difference of left and right
multiplications, `L_{log ρψ} − R_{log ρφ}`. That it is the operator
logarithm of `relModular` is `logRelModular_eq_operator_log` (`Pedigree.lean`). -/
noncomputable def logRelModular (ρψ ρφ a : Matrix n n ℂ) : Matrix n n ℂ :=
  matLog ρψ * a - a * matLog ρφ

/-- **Araki relative entropy**, finite dimension: `−⟨Ω, log Δ_{ψ,φ} Ω⟩_φ` at the GNS vacuum
`Ω = 1` of the state `Tr(ρφ ·)`. -/
noncomputable def arakiEntropy (ρψ ρφ : Matrix n n ℂ) : ℝ :=
  -(gnsInner ρφ 1 (logRelModular ρψ ρφ 1)).re

/-! ## §2 Araki's formula is Umegaki's -/

/-- **`Araki = Umegaki` at finite dimension.**

`−⟨Ω, log Δ_{ψ,φ} Ω⟩_φ = Tr ρφ(log ρφ − log ρψ)`. The whole content is that at the vacuum
`Ω = 1` the operator `logRelModular` loses its operator character — `L_u(1) − R_v(1) = u − v` —
and `gnsInner ρφ 1` collapses to the bare trace `Tr(ρφ ·)`. What is left is Umegaki's formula
with the sign carried through Araki's negation.

Note the **argument flip**: Araki's entropy of `ψ` relative to `φ` is Umegaki's `S(ρφ‖ρψ)`. That
is not a typo — Araki's formula is stated with the modular operator of the pair and the vacuum of
`φ`, so `φ` is the state the trace is taken against.

No hypotheses: this is an identity of defined quantities, true for every pair of matrices. The
hypotheses appear downstream, where positivity is what makes both sides *mean* something. -/
theorem araki_eq_umegaki (ρψ ρφ : Matrix n n ℂ) : arakiEntropy ρψ ρφ = umegaki ρφ ρψ := by
  simp only [arakiEntropy, umegaki, gnsInner, logRelModular, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_mul]
  rw [show matLog ρψ - matLog ρφ = -(matLog ρφ - matLog ρψ) from (neg_sub _ _).symm,
    Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg]

/-- **Positivity of the Araki entropy**: Klein's inequality (`umegaki_nonneg`) through
`araki_eq_umegaki`. -/
theorem arakiEntropy_nonneg {ρψ ρφ : Matrix n n ℂ} (hψ : ρψ.PosDef) (hφ : ρφ.PosDef)
    (hψtr : ρψ.trace = 1) (hφtr : ρφ.trace = 1) : 0 ≤ arakiEntropy ρψ ρφ := by
  rw [araki_eq_umegaki]
  exact umegaki_nonneg hφ hψ hφtr hψtr

/-- Araki entropy of a state relative to itself vanishes. -/
@[simp] theorem arakiEntropy_self (ρ : Matrix n n ℂ) : arakiEntropy ρ ρ = 0 := by
  rw [araki_eq_umegaki, umegaki_self]

/-- The hypotheses of `arakiEntropy_nonneg` hold for Gibbs states. -/
theorem arakiEntropy_gibbs_nonneg [Nonempty n] {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (β γ : ℝ) : 0 ≤ arakiEntropy (gibbs hH β) (gibbs hK γ) :=
  arakiEntropy_nonneg (gibbs_posDef hH β) (gibbs_posDef hK γ) (gibbs_trace_one hH β)
    (gibbs_trace_one hK γ)

/-- The free-energy identity of `Umegaki.lean` for the Araki entropy: the Araki entropy of a state
relative to the Gibbs state *is* its free-energy excess. -/
theorem arakiEntropy_gibbs_eq_free_energy [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {β : ℝ} (hβ : β ≠ 0) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hρtr : ρ.trace = 1) :
    arakiEntropy (gibbs hH β) ρ = β * (energy ρ H - freeEnergy hH β) - vnEntropy ρ := by
  rw [araki_eq_umegaki]
  exact umegaki_gibbs_eq_free_energy hH hβ hρ hρtr

/-! ## §3 The Frobenius structure

Left and right multiplication, the Frobenius inner product, and the identities that make
`relModular` a product of commuting *positive self-adjoint* operators. They are stated as trace identities
rather than through an `InnerProductSpace` instance, which keeps everything in matrix algebra.

In the `ρ`-weighted GNS inner product `⟨a,b⟩_φ = Tr(ρφ aᴴ b)`,
right multiplication is only a *twisted* star map: its adjoint is `R_{ρφ Yᴴ ρφ⁻¹}`, the
finite-dimensional form of the modular automorphism. In the **Frobenius** inner product there is no
twist: `(L_X)† = L_{Xᴴ}` and `(R_Y)† = R_{Yᴴ}`. -/

/-- **Frobenius (Hilbert–Schmidt) inner product** `⟨a,b⟩_F = Tr(aᴴ b)`. -/
noncomputable def frobInner (a b : Matrix n n ℂ) : ℂ := (aᴴ * b).trace

/-- Left multiplication `L_X a = X a`. -/
noncomputable def leftMul (X a : Matrix n n ℂ) : Matrix n n ℂ := X * a

/-- Right multiplication `R_Y a = a Y`. -/
noncomputable def rightMul (Y a : Matrix n n ℂ) : Matrix n n ℂ := a * Y

/-- `Δ = L_{ρψ} ∘ R_{ρφ⁻¹}`, by definition. -/
theorem relModular_eq_leftMul_rightMul (ρψ ρφ a : Matrix n n ℂ) :
    relModular ρψ ρφ a = leftMul ρψ (rightMul ρφ⁻¹ a) :=
  Matrix.mul_assoc _ _ _

/-- `logRelModular = L_{log ρψ} − R_{log ρφ}` in the same vocabulary. -/
theorem logRelModular_eq_sub (ρψ ρφ a : Matrix n n ℂ) :
    logRelModular ρψ ρφ a = leftMul (matLog ρψ) a - rightMul (matLog ρφ) a := rfl

omit [DecidableEq n] in
/-- The Frobenius adjoint of left multiplication: `(L_X)† = L_{Xᴴ}`. -/
theorem frobInner_leftMul (X a b : Matrix n n ℂ) :
    frobInner (leftMul X a) b = frobInner a (leftMul Xᴴ b) := by
  simp [frobInner, leftMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The Frobenius adjoint of right multiplication: `(R_Y)† = R_{Yᴴ}`, with **no twist**. -/
theorem frobInner_rightMul (Y a b : Matrix n n ℂ) :
    frobInner (rightMul Y a) b = frobInner a (rightMul Yᴴ b) := by
  simp only [frobInner, rightMul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `L_X` is Frobenius-self-adjoint when `X` is Hermitian — in particular for `X = ρψ`. -/
theorem frobInner_leftMul_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) (a b : Matrix n n ℂ) :
    frobInner (leftMul X a) b = frobInner a (leftMul X b) := by
  rw [frobInner_leftMul, hX.eq]

omit [DecidableEq n] in
/-- `R_Y` is Frobenius-self-adjoint when `Y` is Hermitian — in particular for `Y = ρφ⁻¹`. -/
theorem frobInner_rightMul_isHermitian {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (a b : Matrix n n ℂ) : frobInner (rightMul Y a) b = frobInner a (rightMul Y b) := by
  rw [frobInner_rightMul, hY.eq]

omit [DecidableEq n] in
/-- `L_X` is a positive operator when `X` is positive semidefinite. -/
theorem frobInner_leftMul_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) (a : Matrix n n ℂ) :
    0 ≤ frobInner a (leftMul X a) := by
  have h : (aᴴ * X * a).PosSemidef := hX.conjTranspose_mul_mul_same a
  simpa [frobInner, leftMul, Matrix.mul_assoc] using h.trace_nonneg

omit [DecidableEq n] in
/-- `R_Y` is a positive operator when `Y` is positive semidefinite. -/
theorem frobInner_rightMul_nonneg {Y : Matrix n n ℂ} (hY : Y.PosSemidef) (a : Matrix n n ℂ) :
    0 ≤ frobInner a (rightMul Y a) := by
  have h : (a * Y * aᴴ).PosSemidef := hY.mul_mul_conjTranspose_same a
  have hcyc : frobInner a (rightMul Y a) = (a * Y * aᴴ).trace := by
    simp only [frobInner, rightMul, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [hcyc]
  exact h.trace_nonneg

omit [DecidableEq n] in
/-- Left and right multiplication always commute, so `Δ` is a product of commuting positive
self-adjoint operators and its logarithm splits. -/
theorem leftMul_rightMul_comm (X Y a : Matrix n n ℂ) :
    leftMul X (rightMul Y a) = rightMul Y (leftMul X a) :=
  (Matrix.mul_assoc X a Y).symm

/-! Positivity of the composite, `⟨a, Δa⟩_F = Tr(aᴴ ρψ a ρφ⁻¹) ≥ 0`, is not stated here. For the real part it is
`trace_mul_re_nonneg` (`GoldenThompson.lean`) at `P = aᴴ ρψ a` and `M = ρφ⁻¹`. -/

end SpectralArithmetic.FiniteDim
