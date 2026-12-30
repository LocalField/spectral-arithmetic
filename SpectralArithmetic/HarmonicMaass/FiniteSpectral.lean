import SpectralArithmetic.HarmonicMaass.EffectiveMock

/-! # FiniteSpectral — certified truncations as data, and chains of them

A `Witness` bundles what `EffectiveMock.local_computability` needs: the decay constants, the point, the
tolerance, the number of terms, and the proof that this number suffices. `certify` gives its error bound.

A `RefinementChain` is a sequence of witnesses with decreasing tolerances. `RefinementChain.converges`: if the
tolerances tend to `0`, the truncations converge to the infinite series.

`truncationBound` is noncomputable, so the proof that `N` suffices comes from the construction (`mkWitness`),
from a smaller `N` (`deepen`), or from the rational checks in `EffectiveMock`.
-/

open Filter Topology Complex Real
open SpectralArithmetic.HarmonicMaass.EffectiveMock

namespace SpectralArithmetic.HarmonicMaass.FiniteSpectral

/-! ## The witness -/

/-- **A certified truncation** of the non-holomorphic part of a mock modular form.
    Carries the full decay envelope `(C, p)`, weight parameter `m`, evaluation
    point `τ`, error tolerance `ε`, truncation depth `N`, and the certificate that
    `N` suffices — exactly what `local_computability` consumes.

    `hN` comes from the construction (`mkWitness`), from monotone weakening (`deepen`), or from the
    rational checks in `EffectiveMock`. -/
structure Witness where
  /-- Shadow coefficients (polynomial-growth envelope). -/
  b : ℕ+ → ℂ
  /-- Weight parameter: `m = 1 − k`, so `m = 11` for `k = −10`. -/
  m : ℕ
  hm : 1 ≤ m
  /-- Evaluation point on ℍ. -/
  τ : UpperHalfPlane
  /-- Polynomial growth constant: `‖b n‖ ≤ C · n^p`. -/
  C : ℝ
  p : ℕ
  hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p
  /-- Error tolerance. -/
  ε : ℝ
  hε : 0 < ε
  /-- Truncation depth (the certified index). -/
  N : ℕ
  /-- Certificate: `N ≥ truncationBound` — so `local_computability` applies. -/
  hN : truncationBound C p m τ.im ε ≤ N

/-- **Any witness certifies its own truncation error.** -/
theorem Witness.certify (w : Witness) :
    ‖mockNonholo w.b w.m w.τ - mockTruncate w.b w.m w.τ (truncWindow w.N)‖ ≤ w.ε :=
  local_computability w.b w.m w.hm w.τ w.hb w.hε w.hN

/-! ## Derived access and weakening -/

/-- The KMS temperature β = Im τ (the archimedean continuous-spectrum parameter). -/
def Witness.beta (w : Witness) : ℝ := w.τ.im

/-- The certified tail constant `K₀·k!/(πy)^k` (from `mockTailConst`). -/
noncomputable def Witness.tailConst (w : Witness) : ℝ :=
  mockTailConst w.C w.p w.m w.τ.im

/-- The decay rate `ρ = e^(−πy)` (half-rate geometric base). -/
noncomputable def Witness.rho (w : Witness) : ℝ :=
  Real.exp (-(π * w.τ.im))

/-- The truncation window `{1, …, N}` this witness uses. -/
def Witness.window (w : Witness) : Finset ℕ+ := truncWindow w.N

/-- The partial sum the witness refers to. -/
noncomputable def Witness.truncation (w : Witness) : ℂ :=
  mockTruncate w.b w.m w.τ w.window

/-- **Monotone weakening**: any witness deepens to a larger truncation index. -/
def Witness.deepen (w : Witness) {N' : ℕ} (h : w.N ≤ N') : Witness :=
  { w with N := N', hN := le_trans w.hN h }

/-! ## The refinement order -/

/-- **Refinement relation**: witness `a` refines witness `b` if it has at least as much
    truncation depth AND at least as tight a tolerance, *within the same spectral problem*
    (`eq_b/eq_m/eq_τ` — refinement never compares unrelated series). -/
structure Refines (a b : Witness) : Prop where
  eq_b : a.b = b.b
  eq_m : a.m = b.m
  eq_τ : a.τ = b.τ
  /-- Deeper truncation. -/
  depth_le : b.N ≤ a.N
  /-- Tighter tolerance. -/
  tol_le : a.ε ≤ b.ε

/-- A **refinement chain** is a sequence of witnesses, each refining its predecessor. -/
structure RefinementChain where
  /-- The witness at stage `r`. -/
  stage : ℕ → Witness
  /-- Each stage refines the previous. -/
  refines : ∀ r, Refines (stage (r + 1)) (stage r)

/-- Every stage of a chain works on the same series data as stage `0`. -/
theorem RefinementChain.stage_eq_zero (chain : RefinementChain) (r : ℕ) :
    (chain.stage r).b = (chain.stage 0).b ∧ (chain.stage r).m = (chain.stage 0).m ∧
      (chain.stage r).τ = (chain.stage 0).τ := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨hb, hm, hτ⟩ := ih
    exact ⟨(chain.refines r).eq_b.trans hb, (chain.refines r).eq_m.trans hm,
      (chain.refines r).eq_τ.trans hτ⟩

/-- **Convergence**: a refinement chain whose tolerances tend to `0`
    recovers the infinite series exactly. `stage_eq_zero` puts every stage's `certify` on the series of
    stage 0; then squeeze `‖F⁻ − truncation_r‖ ≤ ε_r → 0`. -/
theorem RefinementChain.converges (chain : RefinementChain)
    (htol : Tendsto (fun r => (chain.stage r).ε) atTop (𝓝 0)) :
    Tendsto (fun r => (chain.stage r).truncation) atTop
      (𝓝 (mockNonholo (chain.stage 0).b (chain.stage 0).m (chain.stage 0).τ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ r, ‖(chain.stage r).truncation
      - mockNonholo (chain.stage 0).b (chain.stage 0).m (chain.stage 0).τ‖
        ≤ (chain.stage r).ε := by
    intro r
    obtain ⟨hb, hm, hτ⟩ := chain.stage_eq_zero r
    rw [← hb, ← hm, ← hτ]
    simp only [Witness.truncation, Witness.window]
    rw [norm_sub_rev]
    exact (chain.stage r).certify
  exact squeeze_zero (fun r => norm_nonneg _) hbound htol

/-! ## Antitone bound and constructors -/

/-- **`truncationBound` is antitone in the tolerance**: a smaller `ε` can only deepen the
    required truncation. `Nat.ceil` is monotone, `πy > 0`, and `Real.log` is monotone on the positive
    arguments. In the degenerate case `K ≤ 0` (e.g. `C = 0`) both log arguments are nonpositive; the same
    case split as in `truncationBound_spec`. -/
theorem truncationBound_antitone (C : ℝ) (p m : ℕ) {y : ℝ} (hy : 0 < y)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    truncationBound C p m y ε₂ ≤ truncationBound C p m y ε₁ := by
  have hπy : 0 < π * y := by positivity
  have hρ1 : Real.exp (-(π*y)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hd : 0 < 1 - Real.exp (-(π*y)) := by linarith
  set d := 1 - Real.exp (-(π*y)) with hddef
  set K := mockTailConst C p m y with hKdef
  have hlog : Real.log (K / (ε₂ * d)) ≤ Real.log (K / (ε₁ * d)) := by
    rcases eq_or_ne K 0 with h0 | h0
    · simp [h0]
    · -- `Real.log x = Real.log |x|`, so both sign cases of `K` ride the same chain
      have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
      rw [← Real.log_abs (K / (ε₂ * d)), ← Real.log_abs (K / (ε₁ * d)),
        abs_div, abs_div, abs_of_pos (mul_pos hε₂ hd), abs_of_pos (mul_pos hε₁ hd)]
      have hKpos : 0 < |K| := abs_pos.mpr h0
      gcongr
  unfold truncationBound
  rw [← hKdef, ← hddef]
  exact Nat.ceil_le_ceil (div_le_div_of_nonneg_right hlog hπy.le)

/-- **Construct a witness at tolerance `ε`** by taking `N = truncationBound` itself. -/
noncomputable def mkWitness (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) : Witness where
  b := b
  m := m
  hm := hm
  τ := τ
  C := C
  p := p
  hb := hb
  ε := ε
  hε := hε
  N := truncationBound C p m τ.im ε
  hN := le_refl _

/-- Spec lemma: the constructor's depth is exactly the computable bound. -/
@[simp] theorem mkWitness_N (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) :
    (mkWitness b m hm τ hb ε hε).N = truncationBound C p m τ.im ε :=
  rfl

/-- Build a refinement chain from a decreasing positive tolerance sequence.
    `depth_le` is `truncationBound_antitone`. -/
noncomputable def mkChain (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (tol : ℕ → ℝ) (htol_pos : ∀ r, 0 < tol r)
    (htol_anti : Antitone tol) : RefinementChain where
  stage r := mkWitness b m hm τ hb (tol r) (htol_pos r)
  refines r :=
    { eq_b := rfl
      eq_m := rfl
      eq_τ := rfl
      depth_le := truncationBound_antitone C p m τ.im_pos
        (htol_pos (r + 1)) (htol_anti (Nat.le_succ r))
      tol_le := htol_anti (Nat.le_succ r) }

/-! ## Weight −10 -/

/-- **Weight `k = −10`**: `m = 11`, the case with shadow `Δ`. -/
noncomputable def mkWitness_neg10 (b : ℕ+ → ℂ) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) : Witness :=
  mkWitness b 11 (by norm_num) τ hb ε hε

/-! ## The shadow series

  The same data certifies the truncation of `ξ(F⁻)` at the witness's own point, and `mkJointWitness`
  picks one `N` that works for both series. -/

/-- **Shadow-side certification**: the same witness also certifies the shadow series at
    `↑τ`, given the shadow bound for its `N` (by construction via `mkJointWitness`, or by
    `deepen` past `shadowTruncationBound`). -/
theorem Witness.certifyShadow (w : Witness)
    (hNs : shadowTruncationBound w.C w.p w.m w.τ.im w.ε ≤ w.N) :
    ‖xi (1 - (w.m : ℤ)) (mockNonholoℂ w.b w.m) (w.τ : ℂ)
      - shadowTruncate w.b w.m (w.τ : ℂ) (truncWindow w.N)‖ ≤ w.ε := by
  have hz : 0 < (w.τ : ℂ).im := by simpa using w.τ.im_pos
  exact shadow_local_computability w.b w.m w.hm hz w.hb w.hε (by simpa using hNs)

/-- **Joint constructor**: one witness whose single `N` certifies BOTH places — the mock
    series at `τ` (via `certify`) and the shadow at `↑τ` (via `certifyShadow`). -/
noncomputable def mkJointWitness (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) : Witness where
  b := b
  m := m
  hm := hm
  τ := τ
  C := C
  p := p
  hb := hb
  ε := ε
  hε := hε
  N := max (truncationBound C p m τ.im ε) (shadowTruncationBound C p m τ.im ε)
  hN := le_max_left _ _

/-- Spec lemma: the joint constructor's depth is the max of the two computable bounds. -/
@[simp] theorem mkJointWitness_N (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) :
    (mkJointWitness b m hm τ hb ε hε).N
      = max (truncationBound C p m τ.im ε) (shadowTruncationBound C p m τ.im ε) :=
  rfl

/-- The joint witness discharges the shadow side with no extra hypothesis. -/
theorem mkJointWitness_certifyShadow (b : ℕ+ → ℂ) (m : ℕ) (hm : 1 ≤ m) (τ : UpperHalfPlane)
    {C : ℝ} {p : ℕ} (hb : ∀ n : ℕ+, ‖b n‖ ≤ C * (n : ℝ) ^ p)
    (ε : ℝ) (hε : 0 < ε) :
    ‖xi (1 - (m : ℤ)) (mockNonholoℂ b m) (τ : ℂ)
      - shadowTruncate b m (τ : ℂ) (truncWindow (mkJointWitness b m hm τ hb ε hε).N)‖ ≤ ε :=
  (mkJointWitness b m hm τ hb ε hε).certifyShadow (le_max_right _ _)


end SpectralArithmetic.HarmonicMaass.FiniteSpectral
