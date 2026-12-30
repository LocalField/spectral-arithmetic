import SpectralArithmetic.Transcendence.ExpAlgClosedRabinovich

/-!
# Zilber's strong exponential-algebraic closedness (SEAC): the statement, and two cases where it fails

This file states Zilber's SEAC / SEC for the complex exponential.

**Source.** V. Aslanyan, *The existential closedness and
Zilber–Pink conjectures*, survey, Model Theory 3(2) (2024), arXiv:2403.09304v1.
* Def 2.5: `V ⊆ ℂⁿ × (ℂ^×)ⁿ` irreducible is additively (multiplicatively) free if its projection to `ℂⁿ`
  (`(ℂ^×)ⁿ`) is not contained in a translate of a `ℚ`-linear subspace (an algebraic subgroup). Free = both.
* Def 2.6: rotund if for any `1 ≤ k ≤ n` and any `k × n` integer matrix `M`, `dim [M](V) ≥ rk M`.
* Conj 2.7 (SEC): "Let `V ⊆ ℂⁿ × (ℂ^×)ⁿ` be a free and rotund variety. Then for every finitely generated field
  `K ⊆ ℂ` over which `V` is defined, there is a point `(z, e^z) ∈ V` which is generic in V over K, that is,
  `td_K K(z, e^z) = dim V`." There is **no condition on the dimension of `V`**.
* After Conj 2.7: SEC ⇒ EC is obvious; the converse holds assuming Schanuel and CIT (Eterović; Kirby–Zilber).

**Two forms.** Bays–Kirby require `dim V = n` (Def 10.3, and Thm 8.2, axiom 4), and Conj 2.7 does not. So:
* `StrongExpAlgClosed` is Conj 2.7: every free rotund `V`, genericity `td_{K₀} K₀(z, E z) = dim V`.
* `StrongExpAlgClosedDimN` is its restriction to `dim V = n`, the B–K convention that Thm 1.4 uses (in the
  genericity form, equivalent to axiom 4 under Schanuel, B–K §11.1). `StrongExpAlgClosed.dimN` proves the
  restriction.
* Rotundity: `Rotund` (B–K, square matrices) equals Def 2.6 (`k × n`, `k ≤ n`): `rotund_iff_rect`.

**Encoding of "defined over `K₀`".** `I(V)` is spanned by its elements with coefficients in `K₀`. That this agrees
with the geometric notion is not proved here.

**Status.** `SEAC` is an open problem; here it is a `Prop`, not an axiom. The predicate can fail:
`E(z) = e^{Re z}` fails it (at the diagonal `y = x`, defined over `ℚ`), and without "finitely generated" it is false
for every `E` (at `K₀ = ℂ`).
-/

open Set

namespace SpectralArithmetic.ExpAlgClosedness

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]

/-- **Aslanyan Def 2.6 = B–K Def 7.1.** Rotundity on square matrices equals rotundity on all `k × n` integer
matrices with `k ≤ n` (`k = 0` is trivial). -/
theorem rotund_iff_rect {a b : Fin n → K} :
    Rotund a b ↔ ∀ k, k ≤ n → ∀ M : Matrix (Fin k) (Fin n) ℤ,
      ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤ locusDim (Sum.elim (addActR M a) (mulActR M b)) :=
  ⟨fun h _ _ M => h.rect M, fun h M => h n le_rfl M⟩

/-- `V = Loc_ℂ(a, b)` is defined over the subfield `K₀ ⊆ ℂ`: `I(V)` is spanned by its elements with coefficients
in `K₀`. -/
def DefinedOver (K₀ : IntermediateField ℚ ℂ) (a b : Fin n → K) : Prop :=
  Ideal.span {f : MvPolynomial (Coord n) ℂ |
      (∃ f₀ : MvPolynomial (Coord n) K₀, f = MvPolynomial.map (algebraMap K₀ ℂ) f₀) ∧
        MvPolynomial.aeval (Sum.elim a b) f = 0} =
    RingHom.ker (MvPolynomial.aeval (Sum.elim a b) : MvPolynomial (Coord n) ℂ →ₐ[ℂ] K)

/-- The hypotheses of Aslanyan's Conj 2.7 on `V = Loc_ℂ(a, b)`: `V ⊆ Gⁿ`, free (Def 2.5), rotund (Def 2.6). No
condition on the dimension; rotundity at `M = 1` gives `dim V ≥ n`. -/
structure FreeRotund (a b : Fin n → K) : Prop where
  mem_G : ∀ i, b i ≠ 0
  addFree : AddFree a
  mulFree : MulFree b
  rotund : Rotund a b

theorem Admissible.freeRotund {a b : Fin n → K} (h : Admissible a b) : FreeRotund a b :=
  ⟨h.mem_G, h.addFree, h.mulFree, h.rotund⟩

/-- **Aslanyan's Conj 2.7 (SEC):** for every free rotund `V` and every finitely generated `K₀ ⊆ ℂ` over which
`V` is defined, some point `(z, E z)` of `V` is generic over `K₀`: `td_{K₀} K₀(z, E z) = dim V`. -/
def StrongExpAlgClosed (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] (a b : Fin n → K), FreeRotund a b →
    ∀ K₀ : IntermediateField ℚ ℂ, K₀.FG → DefinedOver K₀ a b →
      ∃ z : Fin n → ℂ, (∀ i, E (z i) ≠ 0) ∧ OnLocus a b z (E ∘ z) ∧
        Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (range z ∪ range (E ∘ z))) = locusDim (Sum.elim a b)

/-- **Zilber's SEAC** for the complex exponential, in Aslanyan's Conj 2.7 form. Open; a `Prop`, not an axiom. -/
def SEAC : Prop := StrongExpAlgClosed Complex.exp

/-- The restriction to `dim V = n` (B–K's convention for Γ-closedness and Thm 8.2 axiom 4). -/
def StrongExpAlgClosedDimN (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] (a b : Fin n → K), Admissible a b →
    ∀ K₀ : IntermediateField ℚ ℂ, K₀.FG → DefinedOver K₀ a b →
      ∃ z : Fin n → ℂ, (∀ i, E (z i) ≠ 0) ∧ OnLocus a b z (E ∘ z) ∧
        Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (range z ∪ range (E ∘ z))) = n

/-- Conj 2.7 implies its `dim V = n` restriction. -/
theorem StrongExpAlgClosed.dimN {E : ℂ → ℂ} (h : StrongExpAlgClosed E) : StrongExpAlgClosedDimN E := by
  intro n K _ _ a b ha K₀ hfg hdef
  obtain ⟨z, hz, hV, hgen⟩ := h n K a b ha.freeRotund K₀ hfg hdef
  exact ⟨z, hz, hV, hgen.trans ha.dim_eq⟩

/-- The same predicate with "finitely generated" deleted. -/
def StrongExpAlgClosedNoFG (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] (a b : Fin n → K), FreeRotund a b →
    ∀ K₀ : IntermediateField ℚ ℂ, DefinedOver K₀ a b →
      ∃ z : Fin n → ℂ, (∀ i, E (z i) ≠ 0) ∧ OnLocus a b z (E ∘ z) ∧
        Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (range z ∪ range (E ∘ z))) = locusDim (Sum.elim a b)

/-! ### The diagonal `V = {y = x} ⊆ G¹` -/

/-- `I(V) = (y − x)` for the diagonal: every `f` vanishing at `(X, X)` lies in the ideal of `y₀ − x₀`. -/
theorem mem_span_of_aeval_diag_eq_zero {f : MvPolynomial (Coord 1) ℂ}
    (hf : MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))
      (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))) f = 0) :
    f ∈ Ideal.span {(MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0) : MvPolynomial (Coord 1) ℂ)} := by
  set I := Ideal.span {(MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0) : MvPolynomial (Coord 1) ℂ)}
  set σ : Coord 1 → Coord 1 := fun _ => Sum.inl 0
  -- modulo `I`, `f ≡ f(x, x)`
  have h1 : Ideal.Quotient.mkₐ ℂ I = (Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · rw [Subsingleton.elim i 0]; simp [σ]
    · rw [Subsingleton.elim i 0]
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, σ, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  -- `f(x, x) = 0`, by transcendence of `X`
  have hX : AlgebraicIndependent ℂ (fun _ : Unit => (RatFunc.X : RatFunc ℂ)) := by
    rw [algebraicIndependent_unique_type_iff]; exact transcendental_ratFuncX
  have hcomp : (fun _ : Unit => (RatFunc.X : RatFunc ℂ)) ∘ (fun _ : Coord 1 => ()) =
      Sum.elim (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ)) (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ)) := by
    funext k; rcases k with i | i <;> rfl
  have h2 : MvPolynomial.rename (fun _ : Coord 1 => ()) f = 0 := by
    apply algebraicIndependent_iff_injective_aeval.1 hX
    rw [MvPolynomial.aeval_rename, hcomp, hf, map_zero]
  have h3 : MvPolynomial.rename σ f = 0 := by
    have : σ = (fun _ : Unit => (Sum.inl 0 : Coord 1)) ∘ (fun _ : Coord 1 => ()) := rfl
    rw [this, ← MvPolynomial.rename_rename, h2, map_zero]
  have h4 := congrArg (fun φ : MvPolynomial (Coord 1) ℂ →ₐ[ℂ] _ => φ f) h1
  simp only [AlgHom.comp_apply, h3, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h4
  simpa using Ideal.Quotient.eq_zero_iff_mem.1 h4

/-- The diagonal is defined over `ℚ` (`K₀ = ⊥`). -/
theorem definedOver_bot_diag :
    DefinedOver (n := 1) (K := RatFunc ℂ) ⊥ (fun _ => RatFunc.X) (fun _ => RatFunc.X) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    exact fun f hf => hf.2
  · intro f hf
    have hgen : (MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0) : MvPolynomial (Coord 1) ℂ) ∈
        {f : MvPolynomial (Coord 1) ℂ |
          (∃ f₀ : MvPolynomial (Coord 1) (⊥ : IntermediateField ℚ ℂ),
            f = MvPolynomial.map (algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ) f₀) ∧
          MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))
            (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))) f = 0} :=
      ⟨⟨MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0), by simp⟩, by simp⟩
    exact Ideal.span_mono (Set.singleton_subset_iff.2 hgen) (mem_span_of_aeval_diag_eq_zero hf)

/-- The diagonal is defined over `ℂ` itself (`K₀ = ⊤`). -/
theorem definedOver_top_diag :
    DefinedOver (n := 1) (K := RatFunc ℂ) ⊤ (fun _ => RatFunc.X) (fun _ => RatFunc.X) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    exact fun f hf => hf.2
  · intro f hf
    apply Ideal.subset_span
    refine ⟨⟨MvPolynomial.map (IntermediateField.topEquiv (F := ℚ) (E := ℂ)).symm.toRingHom f, ?_⟩, hf⟩
    rw [MvPolynomial.map_map]
    have : (algebraMap (⊤ : IntermediateField ℚ ℂ) ℂ).comp
        (IntermediateField.topEquiv (F := ℚ) (E := ℂ)).symm.toRingHom = RingHom.id ℂ := by
      ext x; exact (IntermediateField.topEquiv (F := ℚ) (E := ℂ)).apply_symm_apply x
    rw [this, MvPolynomial.map_id]

/-- `(z, e^{Re z})` never lies on the diagonal. -/
theorem not_onLocus_diag_realPartExp (z : Fin 1 → ℂ) :
    ¬ OnLocus (K := RatFunc ℂ) (fun _ => RatFunc.X) (fun _ => RatFunc.X) z (realPartExp ∘ z) := by
  intro hz
  have hf := hz (MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0)) (by simp)
  simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, Function.comp_apply] at hf
  have h1 : z 0 = (Real.exp (z 0).re : ℂ) := (sub_eq_zero.1 hf).symm
  have h2 : (z 0).re = Real.exp (z 0).re := by
    conv_lhs => rw [h1]
    exact Complex.ofReal_re _
  have h3 := Real.add_one_le_exp (z 0).re
  linarith

/-! ### Two cases where the predicate fails -/

/-- `E(z) = e^{Re z}` fails SEAC already at `dim V = n`: the diagonal is admissible and
defined over `ℚ`, and it has no point `(z, e^{Re z})` at all. -/
theorem not_strongExpAlgClosedDimN_realPartExp : ¬ StrongExpAlgClosedDimN realPartExp := by
  intro h
  obtain ⟨z, -, hz, -⟩ := h 1 (RatFunc ℂ) (fun _ => RatFunc.X) (fun _ => RatFunc.X) admissible_diag ⊥
    IntermediateField.fg_bot definedOver_bot_diag
  exact not_onLocus_diag_realPartExp z hz

/-- `E(z) = e^{Re z}` fails the predicate of Conj 2.7. -/
theorem not_strongExpAlgClosed_realPartExp : ¬ StrongExpAlgClosed realPartExp :=
  fun h => not_strongExpAlgClosedDimN_realPartExp h.dimN

/-- Over `K₀ = ℂ` nothing is transcendental: `trdeg_ℂ` of any intermediate field is `0`. -/
theorem trdeg_top_adjoin_eq_zero (S : Set ℂ) :
    Algebra.trdeg (⊤ : IntermediateField ℚ ℂ) (IntermediateField.adjoin (⊤ : IntermediateField ℚ ℂ) S) = 0 := by
  haveI : Algebra.IsAlgebraic (⊤ : IntermediateField ℚ ℂ)
      (IntermediateField.adjoin (⊤ : IntermediateField ℚ ℂ) S) := by
    refine ⟨fun y => IntermediateField.isAlgebraic_iff.2 ?_⟩
    have : ((y : ℂ)) = algebraMap (⊤ : IntermediateField ℚ ℂ) ℂ ⟨y, trivial⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  exact trdeg_eq_zero

/-- "Finitely generated" is needed: without it the predicate is false for **every** `E`. At
`K₀ = ℂ` the diagonal is defined over `K₀` and has dimension `1`, but `td_ℂ ℂ(z, E z) = 0`. -/
theorem not_strongExpAlgClosedNoFG (E : ℂ → ℂ) : ¬ StrongExpAlgClosedNoFG E := by
  intro h
  obtain ⟨z, -, -, hgen⟩ := h 1 (RatFunc ℂ) (fun _ => RatFunc.X) (fun _ => RatFunc.X)
    admissible_diag.freeRotund ⊤ definedOver_top_diag
  rw [trdeg_top_adjoin_eq_zero, admissible_diag.dim_eq] at hgen
  exact absurd hgen (by norm_num)

end SpectralArithmetic.ExpAlgClosedness
