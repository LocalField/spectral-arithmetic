import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-! # Arakelov Riemann–Roch over `ℚ` is the theta transformation law

**The statement (van der Geer–Schoof, theta version).**
* Over `ℚ`, every Arakelov divisor is equivalent to `a·{∞}`, the canonical divisor is `0`, and
  `|Δ_ℚ| = 1`.
* Effectivity is `h⁰(a{∞}) = log Σ_{n∈ℤ} e^{−π e^{−2a} n²}` (`h0`).
* Riemann–Roch `h⁰(D) − h⁰(−D) = deg D` then reads `log θ(i e^{−2a}) − log θ(i e^{2a}) = a`.
* That is the Jacobi transformation law, which Mathlib has as `jacobiTheta_S_smul`.

**Proved:**
* `riemann_roch : h0 a - h0 (-a) = a`;
* `thetaR_inv : θ(i/t) = √t · θ(it)`;
* `jacobiTheta_I_mul`: Mathlib's `jacobiTheta` on the imaginary axis is the real sum;
* `one_le_thetaR`: so `h⁰` is a real logarithm.

The proof moves between the complex theta function and the real sum.

**What this is not.**
* It is the theta-function form of Tate's thesis: `h⁰` is a real number, not the dimension of a space.
* It is not Connes–Consani's Riemann–Roch over the sphere spectrum (arXiv:2205.01391).
* It gives no intersection pairing on "`Spec ℤ × Spec ℤ`".

**`h⁰` as a partition function.** `h0 a = log Z(β)` for `Z(β) = Σ_{n∈ℤ} e^{−πβn²}` at `β = e^{−2a}`, so
Riemann–Roch is the duality `β ↔ 1/β`. The Hamiltonian is `H = π n²` on `ℓ²(ℤ)`, not the Bost–Connes
`H = log n`. The two are linked only by the Mellin transform (θ-inversion gives the functional equation of
ζ, Riemann's second proof), which this file does not use.
-/

namespace SpectralArithmetic.ArakelovRR

open Complex

/-- The theta sum on the imaginary axis: `θ(it) = Σ_{n ∈ ℤ} e^{−π t n²}`. -/
noncomputable def thetaR (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

/-- van der Geer–Schoof effectivity of the Arakelov divisor `a·{∞}` on `Spec ℤ̄`:
`h⁰(a{∞}) = log Σ_{n ∈ ℤ} e^{−π ‖n‖²}`, with the metric `‖n‖ = e^{−a} |n|`. -/
noncomputable def h0 (a : ℝ) : ℝ := Real.log (thetaR (Real.exp (-2 * a)))

theorem term_eq (t : ℝ) (n : ℤ) :
    cexp ((Real.pi : ℂ) * I * (n : ℂ) ^ 2 * (I * t)) = ((Real.exp (-Real.pi * t * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  push_cast
  linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2 * ↑t) * I_sq

/-- Mathlib's `jacobiTheta` on the imaginary axis is the real theta sum. -/
theorem jacobiTheta_I_mul (t : ℝ) : jacobiTheta (I * t) = (thetaR t : ℂ) := by
  rw [thetaR, Complex.ofReal_tsum, jacobiTheta]
  exact tsum_congr fun n => term_eq t n

theorem summable_thetaR {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
  have h := (hasSum_jacobiTheta₂_term 0 (τ := I * t) (by simpa using ht)).summable
  rw [← Complex.summable_ofReal]
  refine h.congr fun n => ?_
  rw [jacobiTheta₂_term, mul_zero, zero_add, term_eq]

/-- `θ(it) ≥ 1` (the `n = 0` term), so `h⁰` is a genuine logarithm. -/
theorem one_le_thetaR {t : ℝ} (ht : 0 < t) : 1 ≤ thetaR t := by
  have h := (summable_thetaR ht).le_tsum 0 (fun n _ => (Real.exp_pos _).le)
  simpa [thetaR] using h

theorem thetaR_pos {t : ℝ} (ht : 0 < t) : 0 < thetaR t :=
  lt_of_lt_of_le one_pos (one_le_thetaR ht)

/-- **Theta inversion on the imaginary axis**, from `jacobiTheta_S_smul` at `τ = i t`:
`θ(i/t) = √t · θ(it)`. -/
theorem thetaR_inv {t : ℝ} (ht : 0 < t) : thetaR t⁻¹ = Real.sqrt t * thetaR t := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  set τ : UpperHalfPlane := ⟨I * t, by simpa using ht⟩ with hτ
  have hS := jacobiTheta_S_smul τ
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk] at hS
  have h1 : (-(τ : ℂ))⁻¹ = I * ((t⁻¹ : ℝ) : ℂ) := by
    rw [hτ, UpperHalfPlane.coe_mk]
    push_cast
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-((t : ℂ) * (t : ℂ)⁻¹)) * I_sq + mul_inv_cancel₀ ht'
  have h2 : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
    have : -I * (τ : ℂ) = (t : ℂ) := by
      rw [hτ, UpperHalfPlane.coe_mk]
      linear_combination (-(t : ℂ)) * I_sq
    rw [this, Real.sqrt_eq_rpow, ofReal_cpow ht.le]
    norm_num
  rw [h1, h2, jacobiTheta_I_mul, hτ, UpperHalfPlane.coe_mk, jacobiTheta_I_mul] at hS
  exact_mod_cast hS

/-- **Arakelov Riemann–Roch over `ℚ`.** `h⁰(D) − h⁰(K − D) = deg D` for `D = a·{∞}`, where `K = 0` and
`deg D = a` (`|Δ_ℚ| = 1`, so no discriminant term). It is `thetaR_inv` at `t = e^{2a}`, after logs. -/
theorem riemann_roch (a : ℝ) : h0 a - h0 (-a) = a := by
  have ht : 0 < Real.exp (2 * a) := Real.exp_pos _
  have h := thetaR_inv ht
  rw [← Real.exp_neg] at h
  simp only [h0]
  rw [show -2 * a = -(2 * a) by ring, h, show -2 * -a = 2 * a by ring,
    Real.log_mul (Real.sqrt_pos.mpr ht).ne' (thetaR_pos ht).ne', Real.log_sqrt ht.le,
    Real.log_exp]
  ring

end SpectralArithmetic.ArakelovRR
