/-
# Well-posedness is the resolvent at 1, not the spectral radius

For a fixed-point equation `z = Jz + b`:

* **The normal case.** In any complex Banach algebra `1/dist(1, σ J) ≤ ‖(1 − J)⁻¹‖`
  (`inv_infDist_le_norm_inverse`), with **equality when `J` is normal** in a C⋆-algebra
  (`norm_inverse_one_sub_eq_of_normal`). For normal `J` the spectrum does control the conditioning, through the
  distance from `1` to `σ J`, not through `ρ(J)`.
* **Without normality**, no function of `σ J` bounds the resolvent, `ρ(J)` included: `J_t = [[½, t], [0, ½]]` has
  `σ(J_t) = {½}` and `ρ(J_t) = ½` for every `t`, while `(1 − J_t)⁻¹ = [[2, 4t], [0, 2]]` has an entry `4t`
  (`exists_spectralRadius_half_resolvent_large`).
* **Invertibility.** `ρ(J) < 1 → 1 − J` invertible (`isUnit_one_sub_of_spectralRadius_lt_one`, from Mathlib), but
  **not conversely** (`exists_isUnit_one_sub_not_spectralRadius_lt_one`, `J = −1`). For a matrix `J`,
  well-posedness of `z = Jz + b` is invertibility of `1 − J`, i.e. `σ_min(1 − J) > 0`, not `ρ < 1`.
* **The drift bound.** With `R = (1 − J)⁻¹` and `κ = ‖R‖‖ΔJ‖ < 1`, the perturbed fixed point obeys
  `‖z' − z‖ ≤ ‖R‖(‖ΔJ‖‖z‖ + ‖Δb‖)/(1 − κ)` (`drift_bound`). For `κ ≪ 1` the denominator is close to `1` and the
  bound is linear in the perturbation.
-/
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SpectralArithmetic.ResolventConditioning

open scoped ENNReal NNReal

/-! ## 6. Sufficient, not necessary -/

section Six

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

omit [CompleteSpace 𝒜] in
/-- `ρ(J) < 1 ⇒ 1 − J` is invertible (Mathlib's resolvent-set lemma at `k = 1`). -/
theorem isUnit_one_sub_of_spectralRadius_lt_one (J : 𝒜) (h : spectralRadius ℂ J < 1) : IsUnit (1 - J) := by
  have hmem := spectrum.mem_resolventSet_of_spectralRadius_lt (a := J) (k := (1 : ℂ)) (by simpa using h)
  simpa [spectrum.mem_resolventSet_iff] using hmem

end Six

/-- **The converse fails**: in `ℂ`, `J = −1` has `1 − J = 2` invertible but `ρ(J) = 1`. -/
theorem exists_isUnit_one_sub_not_spectralRadius_lt_one :
    ∃ J : ℂ, IsUnit (1 - J) ∧ ¬ spectralRadius ℂ J < 1 := by
  refine ⟨-1, by norm_num, ?_⟩
  have hσ : spectrum ℂ (-1 : ℂ) = {-1} := by simpa using spectrum.scalar_eq (𝕜 := ℂ) (A := ℂ) (-1)
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hσ]
  simp only [iSup_union, iSup_singleton]
  simp

/-! ## 4. The normal case: `‖(1 − J)⁻¹‖ = 1/dist(1, σ J)` -/

section Four

open Metric

/-- If `1 − J` is invertible, `1` sits at positive distance from `σ J`. -/
theorem infDist_pos_of_isUnit {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]
    [Nontrivial 𝒜] {J : 𝒜} (hu : IsUnit (1 - J)) : 0 < infDist 1 (spectrum ℂ J) := by
  refine ((spectrum.isClosed J).notMem_iff_infDist_pos (spectrum.nonempty J)).mp ?_
  rw [spectrum.mem_iff, map_one, not_not]
  exact hu

/-- `1 − l ∈ σ(1 − J)` for `l ∈ σ J`, so `(1 − l)⁻¹ ∈ σ((1 − J)⁻¹)`. -/
theorem inv_one_sub_mem_spectrum_inv {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] {J : 𝒜} (u : 𝒜ˣ)
    (hu : (u : 𝒜) = 1 - J) {l : ℂ} (hl : l ∈ spectrum ℂ J) : (1 - l)⁻¹ ∈ spectrum ℂ (↑u⁻¹ : 𝒜) := by
  rw [← spectrum.map_inv, Set.mem_inv, inv_inv, hu, ← map_one (algebraMap ℂ 𝒜), ← spectrum.singleton_sub_eq]
  exact Set.sub_mem_sub (Set.mem_singleton 1) hl

/-- **The spectral lower bound**, in any complex Banach algebra: `1/dist(1, σ J) ≤ ‖(1 − J)⁻¹‖`. -/
theorem inv_infDist_le_norm_inverse {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]
    [NormOneClass 𝒜] [Nontrivial 𝒜] {J : 𝒜} (hu : IsUnit (1 - J)) :
    1 / infDist 1 (spectrum ℂ J) ≤ ‖Ring.inverse (1 - J)‖ := by
  obtain ⟨l, hl, hd⟩ := (spectrum.isCompact J).exists_infDist_eq_dist (spectrum.nonempty J) 1
  obtain ⟨u, hu'⟩ := hu
  rw [← hu', Ring.inverse_unit, hd, dist_eq_norm, one_div, ← norm_inv]
  exact spectrum.norm_le_norm_of_mem (inv_one_sub_mem_spectrum_inv u hu' hl)

/-- **The normal case**: for normal `J` in a C⋆-algebra, `‖(1 − J)⁻¹‖ = 1/dist(1, σ J)` exactly. -/
theorem norm_inverse_one_sub_eq_of_normal {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] {J : 𝒜}
    [IsStarNormal J] (hu : IsUnit (1 - J)) :
    ‖Ring.inverse (1 - J)‖ = 1 / infDist 1 (spectrum ℂ J) := by
  refine le_antisymm ?_ (inv_infDist_le_norm_inverse hu)
  have hpos := infDist_pos_of_isUnit hu
  obtain ⟨u, hu'⟩ := hu
  haveI : IsStarNormal (u : 𝒜) := hu' ▸ inferInstance
  rw [← hu', Ring.inverse_unit]
  -- for a normal element the norm is attained on the spectrum
  obtain ⟨μ, hμ, hμn⟩ :=
    spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum.nonempty (↑u⁻¹ : 𝒜))
  rw [IsStarNormal.spectralRadius_eq_nnnorm, ENNReal.coe_inj] at hμn
  have hμn' : ‖μ‖ = ‖(↑u⁻¹ : 𝒜)‖ := congrArg NNReal.toReal hμn
  rw [← hμn']
  -- `μ⁻¹ = 1 − l` for some `l ∈ σ J`
  rw [← spectrum.map_inv, Set.mem_inv, hu', ← map_one (algebraMap ℂ 𝒜), ← spectrum.singleton_sub_eq] at hμ
  obtain ⟨_, rfl, l, hl, hμl⟩ := hμ
  simp only at hμl
  have hle : infDist 1 (spectrum ℂ J) ≤ ‖1 - l‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hl
  rw [show μ = (1 - l)⁻¹ by rw [hμl, inv_inv], norm_inv, one_div]
  exact inv_anti₀ hpos hle

end Four

/-! ## 5. `ρ` does not control the resolvent -/

/-- The non-normal family `J_t = [[½, t], [0, ½]]`. -/
noncomputable def jt (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, t; 0, 1 / 2]

/-- `(1 − J_t)⁻¹ = [[2, 4t], [0, 2]]`. -/
theorem inv_one_sub_jt (t : ℂ) : (1 - jt t)⁻¹ = !![2, 4 * t; 0, 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [jt, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The spectrum of `J_t` is `{½}` for every `t`: `det(λ − J_t) = (λ − ½)²`. -/
theorem spectrum_jt (t : ℂ) : spectrum ℂ (jt t) = {2⁻¹} := by
  ext l
  rw [spectrum.mem_iff, Set.mem_singleton_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp [jt]
  exact sub_eq_zero

/-- `ρ(J_t) = ½` for every `t`. -/
theorem spectralRadius_jt (t : ℂ) : spectralRadius ℂ (jt t) = 2⁻¹ := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_jt]
  simp only [iSup_union, iSup_singleton]
  simp

/-- **`ρ` does not control the resolvent**: for every `c` there is a `J` with `ρ(J) = ½` (so `1/(1 − ρ) = 2`)
whose resolvent at `1` has an entry larger than `c`. -/
theorem exists_spectralRadius_half_resolvent_large (c : ℝ) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℂ, spectralRadius ℂ J = 2⁻¹ ∧ c < ‖(1 - J)⁻¹ 0 1‖ := by
  refine ⟨jt ((max c 0 + 1 : ℝ) : ℂ), spectralRadius_jt _, ?_⟩
  rw [inv_one_sub_jt]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [le_max_left c 0, le_max_right c 0]

/-! ## 7. The κ drift bound -/

section Seven

variable {𝒜 : Type*} [NormedRing 𝒜] [CompleteSpace 𝒜] [NormOneClass 𝒜]

/-- **The drift bound.** If `(1 − J)z = b`, `(1 − J − ΔJ)z' = b + Δb`, `R = (1 − J)⁻¹` and `κ = ‖R‖‖ΔJ‖ < 1`, then
`‖z' − z‖ ≤ ‖R‖(‖ΔJ‖‖z‖ + ‖Δb‖)/(1 − κ)`. -/
theorem drift_bound {J ΔJ z z' b Δb : 𝒜} (hu : IsUnit (1 - J)) (hz : (1 - J) * z = b)
    (hz' : (1 - J - ΔJ) * z' = b + Δb) (hκ : ‖Ring.inverse (1 - J)‖ * ‖ΔJ‖ < 1) :
    ‖z' - z‖ ≤ ‖Ring.inverse (1 - J)‖ * (‖ΔJ‖ * ‖z‖ + ‖Δb‖) / (1 - ‖Ring.inverse (1 - J)‖ * ‖ΔJ‖) := by
  set R := Ring.inverse (1 - J) with hR
  set κ := ‖R‖ * ‖ΔJ‖ with hκdef
  have hRl : R * (1 - J) = 1 := Ring.inverse_mul_cancel _ hu
  have hRr : (1 - J) * R = 1 := Ring.mul_inverse_cancel _ hu
  set x := R * ΔJ with hx
  have hxn : ‖x‖ ≤ κ := norm_mul_le _ _
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hxn hκ
  set w := ∑' n : ℕ, x ^ n with hw
  have hwx : w * (1 - x) = 1 := geom_series_mul_neg x hx1
  have hwn : ‖w‖ ≤ (1 - ‖x‖)⁻¹ := by
    have := tsum_geometric_le_of_norm_lt_one x hx1
    rwa [norm_one, sub_self, zero_add] at this
  -- the error equation: (1 − J)(1 − x)(z' − z) = Δb + ΔJ z
  have hfac : 1 - J - ΔJ = (1 - J) * (1 - x) := by
    rw [hx, mul_sub, mul_one, ← mul_assoc, hRr, one_mul]
  have herr : (1 - J) * ((1 - x) * (z' - z)) = Δb + ΔJ * z := by
    rw [← mul_assoc, ← hfac, mul_sub, hz', sub_mul, hz]
    abel
  have hdiff : z' - z = w * (R * (Δb + ΔJ * z)) := by
    have h1 : (1 - x) * (z' - z) = R * (Δb + ΔJ * z) := by
      rw [← herr, ← mul_assoc, hRl, one_mul]
    rw [← h1, ← mul_assoc, hwx, one_mul]
  have hpos : 0 < 1 - κ := by linarith
  have hinv : (1 - ‖x‖)⁻¹ ≤ (1 - κ)⁻¹ := inv_anti₀ hpos (by linarith)
  calc ‖z' - z‖ = ‖w * (R * (Δb + ΔJ * z))‖ := by rw [hdiff]
    _ ≤ ‖w‖ * (‖R‖ * (‖Δb‖ + ‖ΔJ‖ * ‖z‖)) := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ (1 - κ)⁻¹ * (‖R‖ * (‖Δb‖ + ‖ΔJ‖ * ‖z‖)) :=
        mul_le_mul_of_nonneg_right (hwn.trans hinv) (by positivity)
    _ = ‖R‖ * (‖ΔJ‖ * ‖z‖ + ‖Δb‖) / (1 - κ) := by rw [add_comm (‖Δb‖)]; field_simp

end Seven

end SpectralArithmetic.ResolventConditioning
