import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! # The incomplete Γ at positive integers

The upper incomplete Gamma function `Γ(m, x) = ∫_x^∞ t^{m-1} e^{-t} dt` **at a positive integer `m`** is a
closed finite sum:
```
Γ(m, x)  =  (m-1)! · e^{-x} · ∑_{j=0}^{m-1} x^j / j!.
```
A mock modular form of integer weight `k ≤ 0` has a non-holomorphic `q`-expansion in `Γ(1−k, 4πny)` with `1−k`
a positive integer, so this closed form is all its completion needs. (Half-integer weights need the
general special function.)

**`hasDerivAt_upperGammaNat`**: `d/dx Γ(m,x) = −x^{m-1} e^{-x}`. `ShadowRecovery.lean` rests on this
identity: `∂_z̄` of the incomplete-Γ `q`-series collapses termwise to the holomorphic shadow through this
derivative.

**This is the incomplete Γ.** `Γ(m, ·)` is pinned uniquely
by two facts proved here: the derivative `hasDerivAt_upperGammaNat` and the boundary value
`upperGammaNat_tendsto_atTop_zero` (`Γ(m, x) → 0` as `x → ∞`). By the fundamental theorem of
calculus these force `upperGammaNat m x = ∫_x^∞ t^{m-1} e^{-t} dt`. The integral itself is not formalized
here. -/

namespace SpectralArithmetic.HarmonicMaass

open Finset Filter Topology

noncomputable section

/-- **The elementary upper-incomplete Gamma at integer `m`**: `Γ(m, x) = (m-1)!·e^{-x}·∑_{j<m} xʲ/j!`.
Equals `∫_x^∞ t^{m-1} e^{-t} dt` for `m ≥ 1` (see the module docstring / the derivative + boundary
certification below). -/
def upperGammaNat (m : ℕ) (x : ℝ) : ℝ :=
  (Nat.factorial (m - 1) : ℝ) *
    (Real.exp (-x) * ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ))

/-- `Γ(1, x) = e^{-x}` — the base case (`∫_x^∞ e^{-t} dt`). -/
theorem upperGammaNat_one (x : ℝ) : upperGammaNat 1 x = Real.exp (-x) := by
  simp [upperGammaNat]

/-- **The derivative — `d/dx Γ(m,x) = −x^{m-1}·e^{-x}`** (`m ≥ 1`). Proved from the closed form
by the telescoping `∑_{i<m-1} xⁱ/i! − ∑_{j<m} xʲ/j! = −x^{m-1}/(m-1)!` (the `(m-1)!` then cancels). -/
theorem hasDerivAt_upperGammaNat {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (upperGammaNat m) (-(x ^ (m - 1)) * Real.exp (-x)) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hSder : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (n + 1), y ^ j / (Nat.factorial j : ℝ))
      (∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ)) x := by
    have hpoly := HasDerivAt.sum (u := Finset.range (n + 1))
      (fun (j : ℕ) (_ : j ∈ Finset.range (n + 1)) =>
        ((hasDerivAt_pow j x).div_const (Nat.factorial j : ℝ)))
    have hfe : (∑ j ∈ Finset.range (n + 1), fun y : ℝ => y ^ j / (Nat.factorial j : ℝ))
        = fun y => ∑ j ∈ Finset.range (n + 1), y ^ j / (Nat.factorial j : ℝ) := by
      funext y; exact Finset.sum_apply y _ _
    rw [hfe] at hpoly
    -- reindex the derivative-of-sum: `∑_{j<m} j·x^{j-1}/j! = ∑_{i<m-1} xⁱ/i!`
    rwa [show (∑ j ∈ Finset.range (n + 1), (↑j * x ^ (j - 1)) / (Nat.factorial j : ℝ))
        = ∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ) from ?_] at hpoly
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_sub, pow_zero, Nat.cast_zero, zero_mul, zero_div, add_zero,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.factorial_succ]; push_cast; rw [mul_comm ((i : ℝ) + 1) (Nat.factorial i : ℝ)]; field_simp
  have hexp : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_id x).neg).exp
  have hfull := (hexp.mul hSder).const_mul (Nat.factorial n : ℝ)
  have hval : (Nat.factorial n : ℝ) *
      (-Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / (Nat.factorial j : ℝ)
        + Real.exp (-x) * ∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ))
      = -(x ^ (n + 1 - 1)) * Real.exp (-x) := by
    rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp; ring
  rw [← hval]; exact hfull

/-- `Γ(m, ·)` is differentiable (`m ≥ 1`). -/
theorem differentiableAt_upperGammaNat {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    DifferentiableAt ℝ (upperGammaNat m) x :=
  (hasDerivAt_upperGammaNat hm x).differentiableAt

/-- The `deriv`-form of the derivative identity. -/
theorem deriv_upperGammaNat {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    deriv (upperGammaNat m) x = -(x ^ (m - 1)) * Real.exp (-x) :=
  (hasDerivAt_upperGammaNat hm x).deriv

/-- `Γ(m, x) > 0` for `x ≥ 0` (`m ≥ 1`) — the incomplete Γ is positive on the ray where its integrand
`t^{m-1} e^{-t}` is. (It genuinely changes sign for `x < 0`, matching `∫_x^∞ t^{m-1}e^{-t}dt`; in the
mock application `x = 4πny > 0` always.) -/
theorem upperGammaNat_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) : 0 < upperGammaNat m x := by
  refine mul_pos (by positivity) (mul_pos (Real.exp_pos _) ?_)
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨0, Finset.mem_range.mpr hm, by simp⟩

/-- **Boundary value `Γ(m, x) → 0` as `x → ∞`.** With `hasDerivAt_upperGammaNat`, this is the second
FTC datum that pins `upperGammaNat m` as `∫_x^∞ t^{m-1} e^{-t} dt` exactly (no free constant) — the
certificate that this closed form *is* the incomplete Γ. -/
theorem upperGammaNat_tendsto_atTop_zero {m : ℕ} : Tendsto (upperGammaNat m) atTop (𝓝 0) := by
  have hprod : Tendsto
      (fun x : ℝ => Real.exp (-x) * ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ))
      atTop (𝓝 0) := by
    have hrw : (fun x : ℝ => Real.exp (-x) * ∑ j ∈ Finset.range m, x ^ j / (Nat.factorial j : ℝ))
        = fun x => ∑ j ∈ Finset.range m, x ^ j * Real.exp (-x) / (Nat.factorial j : ℝ) := by
      funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrw, show (0 : ℝ) = ∑ _j ∈ Finset.range m, (0 : ℝ) by simp]
    exact tendsto_finset_sum _ fun i _ => by
      simpa using Tendsto.div_const (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i)
        (Nat.factorial i : ℝ)
  unfold upperGammaNat
  simpa using hprod.const_mul (Nat.factorial (m - 1) : ℝ)

end

end SpectralArithmetic.HarmonicMaass
