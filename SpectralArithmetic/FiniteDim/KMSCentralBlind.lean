import SpectralArithmetic.KMS.EpsKMS
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Central charges are invisible to a windowed KMS certificate

`IsEpsKMSOn φ σ W ε` sees the twist `σ` only through its values on the window `W`. If the twist is
conjugation `a ↦ U a U⁻¹` and `U` is replaced by `U V`, where `V` commutes with every element of `W`,
then nothing on the window changes. So the certificate is identical for both twists.

**Why this matters.** For a Gibbs twist,
`U = e^{−βH}`. If `K` commutes with `H` then `e^{−β(H+K)} = e^{−βH} e^{−βK}` (Mathlib
`NormedSpace.exp_add_of_commute`), so perturbing the Hamiltonian by `K` multiplies `U` by
`V = e^{−βK}`. If `K` also commutes with the window, the windowed certificate **cannot detect the
perturbation**. A central charge's chemical potential is unobservable by KMS on any window inside
the algebra it is central for. This is the standard non-uniqueness of KMS states on an algebra with
a centre. It does not contradict `kms_unique`, which is stated over the full matrix algebra, where no
nontrivial central charge exists.

The `e^{−β(H+K)}` factorisation is **not** formalised here. `hamPow` is defined
spectrally (`ModularFlow.lean`), and no bridge to `NormedSpace.exp` is proved here. This file proves the
conjugation-level statement.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix SpectralArithmetic.HarmonicMaass

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The conjugation twist `a ↦ U a U⁻¹`. At `U = e^{−βH}` this is `modularConj (gibbs H β)`. -/
noncomputable def conjTwist (U a : Matrix n n ℂ) : Matrix n n ℂ := U * a * U⁻¹

/-- A twist depends on `W` only through its values there. -/
theorem isEpsKMSOn_congr_twist {A : Type*} [Mul A] {φ : A → ℂ} {σ₁ σ₂ : A → A} {W : Finset A}
    {ε : ℝ} (h : ∀ a ∈ W, σ₁ a = σ₂ a) :
    KMSWindow.IsEpsKMSOn φ σ₁ W ε ↔ KMSWindow.IsEpsKMSOn φ σ₂ W ε := by
  constructor <;> intro hk a ha b hb
  · rw [← h a ha]; exact hk a ha b hb
  · rw [h a ha]; exact hk a ha b hb

/-- Multiplying the conjugator by an invertible `V` that commutes with `a` does not change `a`'s twist. -/
theorem conjTwist_mul_of_commute {U V a : Matrix n n ℂ} (hV : IsUnit V.det) (h : Commute V a) :
    conjTwist (U * V) a = conjTwist U a := by
  unfold conjTwist
  calc U * V * a * (U * V)⁻¹ = U * (V * a) * (V⁻¹ * U⁻¹) := by
        rw [Matrix.mul_inv_rev]; simp only [mul_assoc]
    _ = U * (a * V) * (V⁻¹ * U⁻¹) := by rw [h.eq]
    _ = U * a * (V * V⁻¹) * U⁻¹ := by simp only [mul_assoc]
    _ = U * a * U⁻¹ := by rw [Matrix.mul_nonsing_inv V hV, mul_one]

/-- **Central blindness.** If `V` is invertible and commutes with every element of the window, the
windowed KMS certificate for `a ↦ (UV) a (UV)⁻¹` is the same as for `a ↦ U a U⁻¹`, at every `ε`. -/
theorem isEpsKMSOn_conjTwist_mul_iff {φ : Matrix n n ℂ → ℂ} {W : Finset (Matrix n n ℂ)} {ε : ℝ}
    {U V : Matrix n n ℂ} (hV : IsUnit V.det) (hW : ∀ a ∈ W, Commute V a) :
    KMSWindow.IsEpsKMSOn φ (conjTwist (U * V)) W ε ↔ KMSWindow.IsEpsKMSOn φ (conjTwist U) W ε :=
  isEpsKMSOn_congr_twist fun a ha => conjTwist_mul_of_commute hV (hW a ha)

end SpectralArithmetic.FiniteDim
