import Mathlib

/-!
# Zilber's exponential-algebraic closedness (EAC) for the complex exponential

This file states Zilber's EAC for `exp`, as defined by Bays–Kirby, and gives an exponential for which it fails.
(It is neither the modular existential closedness studied by Aslanyan nor existential closedness in the sense of
model theory.)

**Source.** M. Bays, J. Kirby, *Pseudo-exponential maps, variants, and quasiminimality*,
Algebra & Number Theory 12(3) (2018) 493–549, arXiv:1512.04262.
* §9.1, the exponential case: `K₀ = ℚ`, `G₁ = G_a`, `G₂ = G_m`, `O = ℤ`; so `d = dim G₁ = 1`, `G = G_a × G_m`, and
  `Γ` is the graph of `exp`.
* Def 7.1: an irreducible `V ⊆ Gⁿ` is `G₁`-free if it lies in no subvariety `∑ⱼ rⱼxⱼ = c` with `rⱼ ∈ O` not all
  zero and `c ∈ G₁`; `G₂`-free "the same way"; free = both. `V` is rotund if `dim(M·V) ≥ d·rk M` for every
  `M ∈ Matₙ(O)`, `M·V` the image under the `O`-module map `Gⁿ → Gⁿ`.
* Def 10.3: `F` is Γ-closed if for every irreducible `V ⊆ Gⁿ` defined over `F`, of dimension `dn`, free and
  rotund, `V(F) ∩ Γ(F)ⁿ` is Zariski-dense in `V`. "For the usual exponentiation, Γ-closedness is known as
  exponential-algebraic closedness."
* Thm 1.5: if `ℂ_exp` is exponentially-algebraically closed then it is quasiminimal. (Thm 1.4, `ℂ_exp ≅ B`, needs
  Schanuel and the STRONG form, SEAC; not stated here.)

**Encoding.** A variety `V ⊆ Gⁿ` over `ℂ` is given by a generic point `(a, b)` in a field `K ⊇ ℂ`: `V = Loc_ℂ(a, b)`,
whose ideal is `ker (aeval (a, b))`. Coordinates `Sum.inl i` are `xᵢ ∈ G_a`, `Sum.inr i` are `yᵢ ∈ G_m`. The identity
of this encoding with Def 7.1 / 10.3 is by reading; it is not proved here.

**Status.** `EAC` is an open problem (Aslanyan, arXiv:2610.35409v3, §1.4). This file states it and proves that the
predicate is not true of every exponential: `E(z) = e^{Re z}` fails it at `y = x`.
-/

open Set

namespace SpectralArithmetic.ExpAlgClosedness

/-- Coordinates on `Gⁿ = (G_a × G_m)ⁿ`: `Sum.inl i` is `xᵢ` (in `G_a`), `Sum.inr i` is `yᵢ` (in `G_m`). -/
abbrev Coord (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]

/-- `M · x` on `G_aⁿ`: the `ℤ`-module action, `(M x)ⱼ = ∑ᵢ M j i • xᵢ`. -/
def addAct (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → K) : Fin n → K :=
  fun j => ∑ i, (M j i : K) * a i

/-- `M · y` on `G_mⁿ`: the `ℤ`-module action, `(y^M)ⱼ = ∏ᵢ yᵢ ^ M j i`. -/
def mulAct (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → K) : Fin n → K :=
  fun j => ∏ i, b i ^ (M j i)

/-- The dimension over `ℂ` of the locus of a tuple `v`: `trdeg_ℂ ℂ(v)`. For `v` a generic point of `V` this is
`dim V`; for `v = M·(a, b)` it is `dim (M·V)`, the closure of `M·V` being `Loc_ℂ(M·(a, b))`. -/
noncomputable def locusDim {ι : Type} (v : ι → K) : Cardinal :=
  Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range v))

/-- B–K Def 7.1, `G₁`-free, read at the generic point: no relation `∑ⱼ rⱼ aⱼ = c` with `r ≠ 0`, `c ∈ ℂ`. -/
def AddFree (a : Fin n → K) : Prop :=
  ∀ r : Fin n → ℤ, r ≠ 0 → ∀ c : ℂ, ∑ i, (r i : K) * a i ≠ algebraMap ℂ K c

/-- B–K Def 7.1, `G₂`-free, read at the generic point: no relation `∏ⱼ bⱼ ^ rⱼ = c` with `r ≠ 0`, `c ∈ ℂ`.
(`c = 0` is excluded automatically, the `bⱼ` being nonzero.) -/
def MulFree (b : Fin n → K) : Prop :=
  ∀ r : Fin n → ℤ, r ≠ 0 → ∀ c : ℂ, ∏ i, b i ^ (r i) ≠ algebraMap ℂ K c

/-- B–K Def 7.1, rotund, with `d = 1`: `dim (M·V) ≥ rk M` for every square `M ∈ Matₙ(ℤ)` (rank taken over `ℚ`). -/
def Rotund (a b : Fin n → K) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℤ,
    ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤ locusDim (Sum.elim (addAct M a) (mulAct M b))

/-- `(z, w) ∈ V = Loc_ℂ(a, b)`: every polynomial over `ℂ` vanishing at the generic point vanishes at `(z, w)`. -/
def OnLocus (a b : Fin n → K) (z w : Fin n → ℂ) : Prop :=
  ∀ f : MvPolynomial (Coord n) ℂ,
    MvPolynomial.aeval (Sum.elim a b) f = 0 → MvPolynomial.eval (Sum.elim z w) f = 0

/-- The hypotheses of B–K Def 10.3 on `V = Loc_ℂ(a, b)`: `V ⊆ Gⁿ`, `dim V = dn = n`, free, rotund. -/
structure Admissible (a b : Fin n → K) : Prop where
  mem_G : ∀ i, b i ≠ 0
  dim_eq : locusDim (Sum.elim a b) = n
  addFree : AddFree a
  mulFree : MulFree b
  rotund : Rotund a b

/-- B–K Def 10.3 for `G = G_a × G_m`, `Γ = graph E`, over `F = ℂ`, in its own (Zariski-dense) form: for every
admissible `V` and every `g` not vanishing on `V`, some point `(z, E z)` lies in `V ∩ Gⁿ` off `{g = 0}`. -/
def ExpAlgClosed (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] (a b : Fin n → K), Admissible a b →
    ∀ g : MvPolynomial (Coord n) ℂ, MvPolynomial.aeval (Sum.elim a b) g ≠ 0 →
      ∃ z : Fin n → ℂ, (∀ i, E (z i) ≠ 0) ∧ OnLocus a b z (E ∘ z) ∧
        MvPolynomial.eval (Sum.elim z (E ∘ z)) g ≠ 0

/-- The single-point form. `ExpAlgClosed.pt` proves that the Zariski-dense form implies it, and
`ExpAlgClosedRabinovich.lean` proves the converse (B–K, remark after Def 10.3). -/
def ExpAlgClosedPt (E : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] (a b : Fin n → K), Admissible a b →
    ∃ z : Fin n → ℂ, (∀ i, E (z i) ≠ 0) ∧ OnLocus a b z (E ∘ z)

/-- **Zilber's exponential-algebraic closedness** for the complex exponential. Open; a `Prop`, not an axiom. -/
def EAC : Prop := ExpAlgClosed Complex.exp

/-- Schanuel's conjecture, in the form of `OAI.NumberTheory.Transcendence.schanuel`
(`ComparatorChallenges/Schanuel.lean` in the `openai/math` repository). A `Prop`, not an axiom. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)))

/-- Zariski-dense ⇒ single point (take `g = 1`). -/
theorem ExpAlgClosed.pt {E : ℂ → ℂ} (h : ExpAlgClosed E) : ExpAlgClosedPt E := by
  intro n K _ _ a b ha
  obtain ⟨z, hz, hV, -⟩ := h n K a b ha 1 (by simp)
  exact ⟨z, hz, hV⟩

/-! ### Transcendence-degree helpers -/

/-- A transcendental element of `S` gives `1 ≤ trdeg_ℂ ℂ(S)`. -/
theorem one_le_trdeg_adjoin {S : Set K} {t : K} (ht : t ∈ S) (htr : Transcendental ℂ t) :
    1 ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ S) := by
  let x : Unit → IntermediateField.adjoin ℂ S := fun _ => ⟨t, IntermediateField.subset_adjoin ℂ S ht⟩
  have hx : AlgebraicIndependent ℂ x := by
    rw [algebraicIndependent_unique_type_iff]
    have hinj : Function.Injective (algebraMap (IntermediateField.adjoin ℂ S) K) :=
      (algebraMap (IntermediateField.adjoin ℂ S) K).injective
    exact (transcendental_algebraMap_iff hinj).1 htr
  simpa using hx.cardinalMk_le_trdeg

/-- `X` is transcendental over `ℂ` in `ℂ(X)`. -/
theorem transcendental_ratFuncX : Transcendental ℂ (RatFunc.X : RatFunc ℂ) := by
  have h := (transcendental_algebraMap_iff (R := ℂ) (A := RatFunc ℂ)
    (RatFunc.algebraMap_injective ℂ)).2 (Polynomial.transcendental_X ℂ)
  simpa [RatFunc.algebraMap_X] using h

/-- `trdeg_ℂ ℂ(X) = 1`: `ℂ(X)` is algebraic over `ℂ[X]`, which has transcendence degree `1`. -/
theorem trdeg_ratFunc : Algebra.trdeg ℂ (RatFunc ℂ) = 1 := by
  haveI : Algebra.IsAlgebraic (Polynomial ℂ) (RatFunc ℂ) :=
    IsLocalization.isAlgebraic (RatFunc ℂ) (nonZeroDivisors (Polynomial ℂ))
  rw [← trdeg_add_eq ℂ (Polynomial ℂ) (A := RatFunc ℂ), Polynomial.trdeg_of_isDomain,
    trdeg_eq_zero, add_zero]

/-- An integer multiple `m • t`, `m ≠ 0`, of a transcendental `t` is transcendental. -/
theorem transcendental_intCast_mul {t : K} (ht : Transcendental ℂ t) {m : ℤ} (hm : m ≠ 0) :
    Transcendental ℂ ((m : K) * t) := by
  intro halg
  apply ht
  have hm' : (m : K) = algebraMap ℂ K (m : ℂ) := by simp
  have hmne : (m : K) ≠ 0 := by
    rw [hm']; exact (map_ne_zero _).2 (Int.cast_ne_zero.2 hm)
  have : t = algebraMap ℂ K ((m : ℂ))⁻¹ * ((m : K) * t) := by
    rw [map_inv₀, ← hm', ← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
  rw [this]
  exact (isAlgebraic_algebraMap _).mul halg

/-- A nonzero integer power of a transcendental `t` is not in `ℂ`. -/
theorem zpow_ne_algebraMap {t : K} (ht : Transcendental ℂ t) {m : ℤ} (hm : m ≠ 0) (c : ℂ) :
    t ^ m ≠ algebraMap ℂ K c := by
  intro h
  apply ht
  have hpos : 0 < m.natAbs := Int.natAbs_pos.2 hm
  refine IsAlgebraic.of_pow hpos ?_
  rcases Int.natAbs_eq m with h' | h'
  · rw [← zpow_natCast, ← h', h]
    exact isAlgebraic_algebraMap c
  · have hinv : (t ^ m.natAbs)⁻¹ = algebraMap ℂ K c := by
      rw [← zpow_natCast, ← zpow_neg, ← h', h]
    rw [← inv_inv (t ^ m.natAbs), hinv, ← map_inv₀]
    exact isAlgebraic_algebraMap _

/-! ### An exponential for which the statement fails -/

/-- The exponential `E(z) = e^{Re z}`. -/
noncomputable def realPartExp (z : ℂ) : ℂ := (Real.exp z.re : ℂ)

/-- `E(z) = e^{Re z}` is a homomorphism `(ℂ, +) → (ℂ^×, ·)`. -/
theorem realPartExp_add (z w : ℂ) : realPartExp (z + w) = realPartExp z * realPartExp w := by
  simp [realPartExp, Real.exp_add]

theorem realPartExp_ne_zero (z : ℂ) : realPartExp z ≠ 0 := by
  simp [realPartExp]

/-- The variety `V = {y = x} ⊆ G¹`, generic point `(X, X)` in `ℂ(X)`, is admissible: in `G¹`, of
dimension `1`, free, rotund. -/
theorem admissible_diag :
    Admissible (n := 1) (K := RatFunc ℂ) (fun _ => RatFunc.X) (fun _ => RatFunc.X) := by
  have hX := transcendental_ratFuncX
  have hr0 : ∀ r : Fin 1 → ℤ, r ≠ 0 → r 0 ≠ 0 := fun r hr h0 =>
    hr (funext fun i => by fin_cases i; exact h0)
  refine ⟨fun _ => RatFunc.X_ne_zero, ?_, ?_, ?_, ?_⟩
  · -- `dim V = 1`
    have hrange : range (Sum.elim (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))
        (fun _ : Fin 1 => (RatFunc.X : RatFunc ℂ))) = {RatFunc.X} := by
      ext t; simp
    unfold locusDim
    rw [hrange]
    apply le_antisymm
    · calc Algebra.trdeg ℂ (IntermediateField.adjoin ℂ {(RatFunc.X : RatFunc ℂ)})
          ≤ Algebra.trdeg ℂ (RatFunc ℂ) :=
            trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective
        _ = ((1 : ℕ) : Cardinal) := by rw [trdeg_ratFunc]; simp
    · simpa using one_le_trdeg_adjoin (mem_singleton _) hX
  · -- `G₁`-free
    intro r hr c h
    simp only [Fin.sum_univ_one] at h
    exact transcendental_intCast_mul hX (hr0 r hr) (h ▸ isAlgebraic_algebraMap c)
  · -- `G₂`-free
    intro r hr c h
    simp only [Fin.prod_univ_one] at h
    exact zpow_ne_algebraMap hX (hr0 r hr) c h
  · -- rotund
    intro M
    by_cases hM : M 0 0 = 0
    · have h0 : M.map (Int.cast : ℤ → ℚ) = 0 := by
        ext i j; fin_cases i; fin_cases j; simp [hM]
      rw [h0, Matrix.rank_zero]
      simp
    · calc ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤ 1 := by
            exact_mod_cast Matrix.rank_le_height (M.map (Int.cast : ℤ → ℚ))
        _ ≤ _ := by
            refine one_le_trdeg_adjoin (t := ((M 0 0 : ℤ) : RatFunc ℂ) * RatFunc.X) ?_
              (transcendental_intCast_mul hX hM)
            exact ⟨Sum.inl 0, by simp [addAct]⟩

/-- `E(z) = e^{Re z}` has no point on `V = {y = x}`: `e^{Re z} = z` forces `z = t` real with `eᵗ = t`,
impossible since `t + 1 ≤ eᵗ`. -/
theorem not_expAlgClosedPt_realPartExp : ¬ ExpAlgClosedPt realPartExp := by
  intro h
  obtain ⟨z, -, hz⟩ := h 1 (RatFunc ℂ) (fun _ => RatFunc.X) (fun _ => RatFunc.X) admissible_diag
  have hf := hz (MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0)) (by simp)
  simp only [map_sub, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, Function.comp_apply] at hf
  have h1 : z 0 = (Real.exp (z 0).re : ℂ) := (sub_eq_zero.1 hf).symm
  have h2 : (z 0).re = Real.exp (z 0).re := by
    conv_lhs => rw [h1]
    exact Complex.ofReal_re _
  have h3 := Real.add_one_le_exp (z 0).re
  linarith

/-- **The predicate separates.** EAC fails for the continuous homomorphism `E(z) = e^{Re z}`. -/
theorem not_expAlgClosed_realPartExp : ¬ ExpAlgClosed realPartExp :=
  fun h => not_expAlgClosedPt_realPartExp h.pt

end SpectralArithmetic.ExpAlgClosedness
