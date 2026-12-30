import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# E₂* — the completed weight-2 Eisenstein series

`E2Star z = E2 z - 3 / (π * z.im)` is the harmonic Maass completion of the *quasi*-modular `E2`: the
holomorphic part `E2` plus a non-holomorphic term `-3/(π·Im τ)`, which restores genuine weight-2
modularity under `S : τ ↦ -1/τ`.

Main result: `E2Star_S_transform : E2Star (S • z) = (z : ℂ) ^ 2 * E2Star z`.
The non-holomorphic term cancels `E2`'s `-6Iz/π` anomaly exactly, via `z² - ‖z‖² = 2i·z·Im z`.
-/

namespace SpectralArithmetic.HarmonicMaass

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Matrix.SpecialLinearGroup Complex MatrixGroups Real

noncomputable section

/-- The completed weight-2 Eisenstein series `E₂*(τ) = E₂(τ) − 3/(π·Im τ)`. -/
def E2Star (z : ℍ) : ℂ := E2 z - 3 / ((π : ℂ) * (z.im : ℂ))

/-- `E2` as a scalar multiple of `G2`, applied pointwise. -/
lemma E2_apply (z : ℍ) : E2 z = (1 / (2 * riemannZeta 2)) * G2 z := by
  simp [E2, Pi.smul_apply, smul_eq_mul]

/-- E₂'s anomalous S-transform: `E₂(-1/z) = z²·E₂(z) - 6Iz/π`.
Derived from `G2_S_transform` and the normalisation `E2 = (1/2ζ(2))·G2`, with `ζ(2) = π²/6`. -/
lemma E2_S_transform (z : ℍ) :
    E2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2 z - 6 * I * (z : ℂ) / (π : ℂ) := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hζ : (riemannZeta 2 : ℂ) = (π : ℂ) ^ 2 / 6 := by rw [riemannZeta_two]
  -- solve `G2_S_transform` for `G2 (S • z)`
  have hG : G2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * G2 z - 2 * (π : ℂ) * I * (z : ℂ) := by
    have h := G2_S_transform z
    field_simp at h
    linear_combination -h
  rw [E2_apply, E2_apply, hG, hζ]
  field_simp

/-- `Im (S • z) = Im z / ‖z‖²`. -/
lemma S_im (z : ℍ) : (ModularGroup.S • z).im = z.im / Complex.normSq (z : ℂ) := by
  have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by rw [modular_S_smul]
  show ((ModularGroup.S • z : ℍ) : ℂ).im = _
  rw [hcoe, Complex.inv_im, Complex.neg_im, Complex.normSq_neg]
  rw [UpperHalfPlane.coe_im]
  ring

/-- The shadow restores weight-2 modularity under `S`: `E₂*(-1/z) = z² · E₂*(z)`.
The non-holomorphic `-3/(π·Im τ)` exactly cancels the `-6Iz/π` anomaly of `E2`. -/
theorem E2Star_S_transform (z : ℍ) :
    E2Star (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2Star z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hzim : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
  have hns : (Complex.normSq (z : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr z.ne_zero).ne'
  -- the algebraic heart: `z² - ‖z‖² = 2i·z·Im z`
  have hkey : (z : ℂ) ^ 2 - (Complex.normSq (z : ℂ) : ℂ) = 2 * I * (z : ℂ) * (z.im : ℂ) := by
    have hmc : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = (Complex.normSq (z : ℂ) : ℂ) :=
      Complex.mul_conj (z : ℂ)
    have hsc : (z : ℂ) - (starRingEnd ℂ) (z : ℂ) = (2 * (z : ℂ).im : ℝ) * I := Complex.sub_conj _
    have hfac : (z : ℂ) ^ 2 - (z : ℂ) * (starRingEnd ℂ) (z : ℂ)
        = (z : ℂ) * ((z : ℂ) - (starRingEnd ℂ) (z : ℂ)) := by ring
    rw [← hmc, hfac, hsc]
    push_cast [UpperHalfPlane.coe_im]
    ring
  simp only [E2Star]
  rw [E2_S_transform, S_im]
  push_cast
  field_simp
  linear_combination 3 * hkey

end

end SpectralArithmetic.HarmonicMaass
