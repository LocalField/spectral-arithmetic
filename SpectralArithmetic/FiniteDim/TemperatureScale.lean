/-
# A temperature needs a Hamiltonian, and KMS for the Hamiltonian flow is the Gibbs state

**A flow alone carries no β.** For `c > 0`, the pairs `(H, β)` and `(H/c, cβ)` give the **same** Gibbs state
and the **same** KMS condition (`gibbs_inv_smul`, `kms_hamFlow_inv_smul_iff`). Only the product `βH` is
invariant; it is the state's modular Hamiltonian up to a constant, `−log ρ_β = βH + (log Z)·1` (`matLog_gibbs`,
`MatrixLog.lean`). So `β` has a value only once `H` is fixed, units included.

**KMS ⟺ Gibbs.** On a full matrix block, a trace-one functional is KMS at inverse
temperature β for the Hamiltonian flow `σ^H` iff it is `gibbs H β` (`kms_hamFlow_iff_eq_gibbs`). The proof combines
`gibbs_unique` and `gibbs_kms_hamFlow` through
`modularFlow_gibbs_eq_hamFlow`. So the KMS set is a single point at every β, and there is no phase transition at
finite size.
-/
import SpectralArithmetic.FiniteDim.ModularFlow
namespace SpectralArithmetic.FiniteDim

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A real rescaling of a Hermitian matrix is Hermitian. -/
theorem isHermitian_real_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (r : ℝ) : (r • H).IsHermitian :=
  hH.smul (IsSelfAdjoint.all r)

/-- **The unnormalised Gibbs operator depends on `(H, β)` only through `βH`**:
`e^{−(cβ)(H/c)} = e^{−βH}`. -/
theorem cfc_exp_inv_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    cfc (fun x : ℝ => Real.exp (-(c * β) * x)) (c⁻¹ • H) = cfc (fun x : ℝ => Real.exp (-β * x)) H := by
  rw [← cfc_comp_const_mul c⁻¹ _ H (ha := (Matrix.isHermitian_iff_isSelfAdjoint.mp hH))]
  congr 1
  funext x
  congr 1
  field_simp

/-- **Same Gibbs state**: `gibbs (H/c) (cβ) = gibbs H β` for `c > 0`. -/
theorem gibbs_inv_smul [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c) (β : ℝ) :
    gibbs (isHermitian_real_smul hH c⁻¹) (c * β) = gibbs hH β := by
  have hcfc := cfc_exp_inv_smul hH hc.ne' β
  have hZ : Z (isHermitian_real_smul hH c⁻¹) (c * β) = Z hH β := by
    have h1 := trace_cfc (isHermitian_real_smul hH c⁻¹) (fun x : ℝ => Real.exp (-(c * β) * x))
    have h2 := trace_cfc hH (fun x : ℝ => Real.exp (-β * x))
    rw [hcfc, h2] at h1
    have h3 : ((Z (isHermitian_real_smul hH c⁻¹) (c * β) : ℝ) : ℂ) = ((Z hH β : ℝ) : ℂ) := by
      simp only [Z]
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      exact h1.symm
    exact_mod_cast h3
  rw [gibbs, gibbs, hcfc, hZ]

/-- **Same Hamiltonian flow at the matching imaginary time**: `σ^{H/c}_{−icβ} = σ^{H}_{−iβ}`. -/
theorem hamFlow_inv_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : c ≠ 0) (β : ℝ)
    (a : Matrix n n ℂ) :
    hamFlow (isHermitian_real_smul hH c⁻¹) (-Complex.I * ((c * β : ℝ) : ℂ)) a
      = hamFlow hH (-Complex.I * (β : ℂ)) a := by
  have hneg : ∀ (K : Matrix n n ℂ) (hK : K.IsHermitian) (t : ℝ),
      hamPow hK (-(-Complex.I * (t : ℂ))) = hamPow hK (-Complex.I * ((-t : ℝ) : ℂ)) := by
    intro K hK t; congr 1; push_cast; ring
  rw [hamFlow, hamFlow, hneg, hneg, hamPow_neg_I_mul, hamPow_neg_I_mul, hamPow_neg_I_mul, hamPow_neg_I_mul,
    cfc_exp_inv_smul hH hc β, show c * β = -(c * -β) by ring, ← cfc_exp_inv_smul hH hc (-β)]
  congr 3; funext x; congr 1; ring

/-- **The KMS condition does not see the split of `βH` into β and H.** -/
theorem kms_hamFlow_inv_smul_iff {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : c ≠ 0) (β : ℝ)
    (F : Matrix n n ℂ) :
    (∀ a b : Matrix n n ℂ, stateOf F (a * b)
        = stateOf F (b * hamFlow (isHermitian_real_smul hH c⁻¹) (-Complex.I * ((c * β : ℝ) : ℂ)) a)) ↔
      (∀ a b : Matrix n n ℂ, stateOf F (a * b) = stateOf F (b * hamFlow hH (-Complex.I * (β : ℂ)) a)) := by
  simp only [hamFlow_inv_smul hH hc β]

/-- **KMS for the Hamiltonian flow at β ⟺ the Gibbs state** (on a full block, trace one). -/
theorem kms_hamFlow_iff_eq_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    {F : Matrix n n ℂ} (hFtr : F.trace = 1) :
    (∀ a b : Matrix n n ℂ, stateOf F (a * b) = stateOf F (b * hamFlow hH (-Complex.I * (β : ℂ)) a)) ↔
      F = gibbs hH β := by
  constructor
  · intro hF
    refine gibbs_unique hH β hFtr fun a b => ?_
    rw [hF a b, ← modularFlow_gibbs_eq_hamFlow hH β a, modularFlow_neg_I]
  · rintro rfl
    exact gibbs_kms_hamFlow hH β

end SpectralArithmetic.FiniteDim
