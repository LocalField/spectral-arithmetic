import SpectralArithmetic.HarmonicMaass.E2Star
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# Completed Eisenstein series of general weight, and the shadow of a monomial

Two objects, both built on `E2Star`:

* `EkStar k` — the weight-`k` completed Eisenstein series. For `k = 2` it is the genuine
  harmonic-Maass completion `E2Star` (holomorphic core + non-holomorphic shadow); for even
  `k ≥ 4` the holomorphic `E_k` is *already* modular (no shadow needed), so `EkStar` is just
  the normalized Eisenstein modular form. **Normalization is carried explicitly**: Mathlib's
  bundled `eisensteinSeriesMF` is the bare lattice sum `G_k` (constant term `2ζ(k)`), so the
  `k ≥ 4` branch multiplies by `1/(2ζ(k))` to land on the normalized `E_k` (constant term 1) —
  the *same* convention `E2Star` uses for `k = 2` (cf. `E2_apply` in `E2Star.lean`). This keeps
  one convention across both branches rather than silently mixing `G_k` and `E_k`.

* `xiShadowOfMonomial` — the closed-form value of the Bruinier–Funke shadow operator `ξ_k` on a single
  non-holomorphic monomial `c·y^{-α}`: `ξ_k(c·y^{-α}) = -α·conj(c)·y^{k-α-1}`. It is *not* `ξ_k`: it
  takes the pair `(α, c)` as input and does not differentiate. On the non-holomorphic term of `E2*`
  (`k=2, α=1, c=-3/π`) it gives `3/π`, the value the differential operator `ξ` gives in
  `Wirtinger.lean`.
-/

namespace SpectralArithmetic.HarmonicMaass

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Complex Real

noncomputable section

/-- The weight-`k` completed Eisenstein series. `k = 2` → the harmonic-Maass `E2Star`;
even `k ≥ 4` → the normalized Eisenstein modular form `E_k = (1/2ζ(k))·G_k` (no shadow needed,
`E_k` already modular). The `1/(2ζ(k))` factor normalizes Mathlib's bare lattice sum to the
same convention as `E2Star`. Hypothesis `2 ≤ k` kills the spurious `k = 0` branch (`E₀ = 1`). -/
def EkStar (k : ℕ) (hk2 : 2 ≤ k) (z : ℍ) : ℂ :=
  if h2 : k = 2 then
    E2Star z
  else
    -- `k` even-context-free here: from `2 ≤ k` and `k ≠ 2` we only need `3 ≤ k`.
    (1 / (2 * riemannZeta (k : ℂ))) *
      (eisensteinSeriesMF (N := 1) (k := (k : ℤ)) (by omega) (0 : Fin 2 → ZMod 1)) z

/-- The `k = 2` branch of `EkStar` is exactly `E2Star`. -/
example (z : ℍ) : EkStar 2 (by norm_num) z = E2Star z := by
  simp [EkStar]

/-- The closed-form value of `ξ_k` on a single
non-holomorphic monomial `c·y^{-α}`, namely `-α·conj(c)·y^{k-α-1}`. This is not `ξ_k`: it
takes the pair `(α, c)` as input. The differential operator `ξ` is in `Wirtinger.lean`. -/
def xiShadowOfMonomial (k α : ℤ) (c : ℂ) (z : ℍ) : ℂ :=
  - (α : ℂ) * (starRingEnd ℂ) c * (z.im : ℂ) ^ (k - α - 1)

/-- The shadow constant of `E2*`: `ξ_2(-3/π · y⁻¹) = 3/π`
(`k = 2, α = 1, c = -3/π`). The output has weight `2 - k = 0`, so it can be a constant. The differential
operator gives the same number (`A3_xi_E2Star`). -/
theorem E2Star_shadow (z : ℍ) :
    xiShadowOfMonomial 2 1 (-3 / (π : ℂ)) z = 3 / (π : ℂ) := by
  have hconj : (starRingEnd ℂ) (-3 / (π : ℂ)) = -3 / (π : ℂ) := by
    have hreal : (-3 / (π : ℂ)) = ((-3 / π : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, Complex.conj_ofReal]
  simp only [xiShadowOfMonomial, Int.cast_one, hconj,
    show (2 : ℤ) - 1 - 1 = 0 by ring, zpow_zero, mul_one]
  ring

/-- The `E2*` shadow is not zero. This is what
distinguishes `E2*` from the `k ≥ 4` Eisenstein forms, whose shadow vanishes. -/
example (z : ℍ) : xiShadowOfMonomial 2 1 (-3 / (π : ℂ)) z ≠ 0 := by
  rw [E2Star_shadow]
  exact div_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

end

end SpectralArithmetic.HarmonicMaass
