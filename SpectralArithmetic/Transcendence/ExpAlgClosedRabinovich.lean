import SpectralArithmetic.Transcendence.ExpAlgClosedness

/-!
# Zilber's exponential-algebraic closedness: one point is enough

`ExpAlgClosedness.lean` states Zilber's exponential-algebraic closedness in the Zariski-dense form of
Bays–Kirby. They remark (after Def 10.3): "Using the classical Rabinovich trick, one can easily show this axiom
scheme is equivalent to the existence of a single point." This file proves that equivalence,
`expAlgClosed_iff_pt`, for every `E : ℂ → ℂ`.

**Construction.** Given admissible `V = Loc_ℂ(a, b)` and `g ∉ I(V)`, take `K' = K(X)` and
`a' = (a, X)`, `b' = (b, X · g(a, b))`: geometrically `V₁ = {(x, x', y, y') : (x, y) ∈ V, y' = x' · g(x, y)}`. A point
`(z', E z')` on `V₁` has `E(z'ₙ) = z'ₙ · g(z, E z)`, and `E(z'ₙ) ≠ 0` forces `g(z, E z) ≠ 0`.

**Why not `y' = g`.** The construction of Aslanyan–Gallinaro (arXiv:2409.12860, Rem 3.5) puts `y' = F(x, y)`. When
`g` is a unit on `V` (allowed here: `g` ranges over all `g ∉ I(V)`), that `V₁` can fail to be multiplicatively free:
`not_mulFree_naive`, at `a = b = X`, `g = y₀`.
-/

open Set

namespace SpectralArithmetic.ExpAlgClosedness

/-! ### Transcendence degree: adjoining one transcendental -/

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- `trdeg_F F(t) = 1` for `t` transcendental over `F`. -/
theorem trdeg_adjoin_simple_of_transcendental {F A : Type} [Field F] [Field A] [Algebra F A] {t : A}
    (ht : Transcendental F t) : Algebra.trdeg F (IntermediateField.adjoin F ({t} : Set A)) = 1 := by
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := by
    rw [algebraicIndependent_unique_type_iff]; exact ht
  have e := hx.aevalEquiv
  have h1 : Algebra.trdeg F (Algebra.adjoin F ({t} : Set A)) = 1 := by
    have hr : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    rw [hr] at e
    rw [← e.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
    simp
  rw [← trdeg_add_eq F (Algebra.adjoin F ({t} : Set A)) (A := IntermediateField.adjoin F ({t} : Set A)),
    h1, trdeg_eq_zero, add_zero]

/-- Over a `ℂ`-subfield `F'`, adjoining an element transcendental over `F'` raises `trdeg_ℂ` by one. -/
theorem trdeg_restrictScalars_adjoin_simple {A : Type} [Field A] [Algebra ℂ A]
    {F' : IntermediateField ℂ A} {t : A} (ht : Transcendental F' t) :
    Algebra.trdeg ℂ ((IntermediateField.adjoin F' ({t} : Set A)).restrictScalars ℂ) =
      Algebra.trdeg ℂ F' + 1 := by
  haveI : FaithfulSMul F' (IntermediateField.adjoin F' ({t} : Set A)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (RingHom.injective (algebraMap F' (IntermediateField.adjoin F' ({t} : Set A))))
  haveI : FaithfulSMul ℂ F' :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ℂ F').injective
  rw [← trdeg_adjoin_simple_of_transcendental ht, trdeg_add_eq ℂ F']
  rfl

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]

/-- The inclusion `K → K(X)`, as a `ℂ`-algebra map. -/
noncomputable abbrev ιK (K : Type) [Field K] [Algebra ℂ K] : K →ₐ[ℂ] RatFunc K :=
  IsScalarTower.toAlgHom ℂ K (RatFunc K)

/-- Transcendence over `K` gives transcendence over any `ℂ`-subfield of `K(X)` that comes from `K`. -/
theorem transcendental_map {F : IntermediateField ℂ K} {t : RatFunc K} (ht : Transcendental K t) :
    Transcendental (F.map (ιK K)) t := by
  set F' := F.map (ιK K)
  intro ⟨p, hp0, hp⟩
  apply ht
  let e := IntermediateField.equivMap F (ιK K)
  let φ : F' →+* K := F.val.toRingHom.comp e.symm.toRingHom
  have hφ : (algebraMap K (RatFunc K)).comp φ = algebraMap F' (RatFunc K) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change algebraMap K (RatFunc K) (F.val (e.symm (e x))) = algebraMap F' (RatFunc K) (e x)
    rw [AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, hp]

/-- Adjoining to `ι(T)` an element transcendental over `K` raises `trdeg_ℂ` by one. -/
theorem trdeg_adjoin_insert {T : Set K} {t : RatFunc K} (ht : Transcendental K t) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (insert t (ιK K '' T))) =
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ T) + 1 := by
  have hF' : (IntermediateField.adjoin ℂ T).map (ιK K) = IntermediateField.adjoin ℂ (ιK K '' T) :=
    IntermediateField.adjoin_map ℂ T (ιK K)
  have htF' : Transcendental (IntermediateField.adjoin ℂ (ιK K '' T)) t :=
    hF' ▸ transcendental_map (F := IntermediateField.adjoin ℂ T) ht
  have h0 : Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (ιK K '' T)) =
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ T) := by
    rw [← hF']; exact ((IntermediateField.equivMap _ (ιK K)).trdeg_eq).symm
  have hadj : (IntermediateField.adjoin (IntermediateField.adjoin ℂ (ιK K '' T))
      ({t} : Set (RatFunc K))).restrictScalars ℂ = IntermediateField.adjoin ℂ (insert t (ιK K '' T)) := by
    rw [IntermediateField.adjoin_adjoin_left, Set.union_singleton]
  rw [← hadj, trdeg_restrictScalars_adjoin_simple htF', h0]

/-- `locusDim` is unchanged along `K → K(X)`. -/
theorem locusDim_map {ι : Type} (v : ι → K) : locusDim (ιK K ∘ v) = locusDim v := by
  unfold locusDim
  rw [Set.range_comp, ← IntermediateField.adjoin_map]
  exact ((IntermediateField.equivMap _ (ιK K)).trdeg_eq).symm

/-- `locusDim` is monotone in the field generated. -/
theorem locusDim_mono {ι κ : Type} {v : ι → K} {w : κ → K}
    (h : range v ⊆ (IntermediateField.adjoin ℂ (range w) : Set K)) : locusDim v ≤ locusDim w :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2 h))
    (IntermediateField.inclusion_injective _)

/-! ### Transcendence in `K(X)` -/

theorem transcendental_X (K : Type) [Field K] : Transcendental K (RatFunc.X : RatFunc K) := by
  have h := (transcendental_algebraMap_iff (R := K) (A := RatFunc K)
    (RatFunc.algebraMap_injective K)).2 (Polynomial.transcendental_X K)
  simpa [RatFunc.algebraMap_X] using h

/-- `ι(k) + m·X` is transcendental over `K` for an integer `m ≠ 0`. -/
theorem transcendental_affine (k : K) {m : ℤ} (hm : m ≠ 0) :
    Transcendental K (algebraMap K (RatFunc K) k + (m : RatFunc K) * RatFunc.X) := by
  intro halg
  apply transcendental_X K
  have hm' : (m : RatFunc K) = algebraMap K (RatFunc K) (m : K) := by simp
  have hmK : (m : K) ≠ 0 := by
    rw [← map_intCast (algebraMap ℂ K)]; exact (map_ne_zero _).2 (Int.cast_ne_zero.2 hm)
  have hX : (RatFunc.X : RatFunc K) = algebraMap K (RatFunc K) ((m : K))⁻¹ *
      ((algebraMap K (RatFunc K) k + (m : RatFunc K) * RatFunc.X) - algebraMap K (RatFunc K) k) := by
    rw [add_sub_cancel_left, hm', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hmK, map_one, one_mul]
  rw [hX]
  exact (isAlgebraic_algebraMap _).mul (halg.sub (isAlgebraic_algebraMap _))

/-- A nonzero integer power of an element transcendental over `F` is not in `F`. -/
theorem zpow_ne_algebraMap' {F A : Type} [Field F] [Field A] [Algebra F A] {t : A} (ht : Transcendental F t)
    {m : ℤ} (hm : m ≠ 0) (c : F) : t ^ m ≠ algebraMap F A c := by
  intro h
  apply ht
  have hpos : 0 < m.natAbs := Int.natAbs_pos.2 hm
  refine IsAlgebraic.of_pow hpos ?_
  rcases Int.natAbs_eq m with h' | h'
  · rw [← zpow_natCast, ← h', h]
    exact isAlgebraic_algebraMap c
  · have hinv : (t ^ m.natAbs)⁻¹ = algebraMap F A c := by
      rw [← zpow_natCast, ← zpow_neg, ← h', h]
    rw [← inv_inv (t ^ m.natAbs), hinv, ← map_inv₀]
    exact isAlgebraic_algebraMap _

/-! ### Rotundity for rectangular matrices -/

/-- `M · x` for a rectangular `M ∈ Mat_{m×n}(ℤ)`. -/
def addActR {m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (a : Fin n → K) : Fin m → K :=
  fun j => ∑ i, (M j i : K) * a i

/-- `M · y` for a rectangular `M ∈ Mat_{m×n}(ℤ)`. -/
def mulActR {m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (b : Fin n → K) : Fin m → K :=
  fun j => ∏ i, b i ^ (M j i)

/-- Row selection: some `n × n` matrix whose rows are rows of `A` or zero has rank at least `rk A`. -/
theorem exists_rowSelect {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ ρ : Fin n → Option (Fin m), A.rank ≤ (Matrix.of fun i => Option.elim (ρ i) 0 A).rank := by
  obtain ⟨κ, s, hs, hspan, hli⟩ := exists_linearIndependent' ℚ (fun j => A j)
  haveI : Finite κ := Finite.of_injective s hs
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ ≤ n := by
    simpa using hli.fintype_card_le_finrank
  let e : κ ↪ Fin n := (Fintype.equivFin κ).toEmbedding.trans (Fin.castLEEmb hcard)
  classical
  let ρ : Fin n → Option (Fin m) := fun i => if h : ∃ k, e k = i then some (s h.choose) else none
  have hρ : ∀ k, ρ (e k) = some (s k) := by
    intro k
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [ρ, dif_pos h]
    rw [e.injective h.choose_spec]
  refine ⟨ρ, ?_⟩
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change Module.finrank ℚ (Submodule.span ℚ (range fun j => A j)) ≤
    Module.finrank ℚ (Submodule.span ℚ (range fun i => (Matrix.of fun i => Option.elim (ρ i) 0 A) i))
  rw [← hspan]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  refine ⟨e k, ?_⟩
  show Option.elim (ρ (e k)) 0 A = A (s k)
  rw [hρ (k := k)]; rfl

/-- Rotundity on square matrices gives it on rectangular ones. -/
theorem Rotund.rect {a b : Fin n → K} (h : Rotund a b) {m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤ locusDim (Sum.elim (addActR M a) (mulActR M b)) := by
  obtain ⟨ρ, hρ⟩ := exists_rowSelect (M.map (Int.cast : ℤ → ℚ))
  let M₀ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => Option.elim (ρ i) 0 M
  have hmap : M₀.map (Int.cast : ℤ → ℚ) = Matrix.of fun i => Option.elim (ρ i) 0 (M.map (Int.cast : ℤ → ℚ)) := by
    ext i j
    show ((Option.elim (ρ i) 0 M j : ℤ) : ℚ) = Option.elim (ρ i) 0 (M.map (Int.cast : ℤ → ℚ)) j
    cases ρ i with
    | none => exact Int.cast_zero
    | some k => rfl
  calc ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤ (M₀.map (Int.cast : ℤ → ℚ)).rank := by
        rw [hmap]; exact Nat.cast_le.2 hρ
    _ ≤ locusDim (Sum.elim (addAct M₀ a) (mulAct M₀ b)) := h M₀
    _ ≤ _ := by
        apply locusDim_mono
        rintro _ ⟨i | i, rfl⟩
        · cases hi : ρ i with
          | none =>
            have e : addAct M₀ a i = 0 := Finset.sum_eq_zero fun x _ => by
              show ((Option.elim (ρ i) 0 M x : ℤ) : K) * a x = 0
              rw [hi]; show ((0 : ℤ) : K) * a x = 0; rw [Int.cast_zero, zero_mul]
            show addAct M₀ a i ∈ _; rw [e]; exact zero_mem _
          | some j =>
            exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, by
              show ∑ x, (M j x : K) * a x = ∑ x, ((Option.elim (ρ i) 0 M x : ℤ) : K) * a x
              rw [hi]; rfl⟩
        · cases hi : ρ i with
          | none =>
            have e : mulAct M₀ b i = 1 := Finset.prod_eq_one fun x _ => by
              show b x ^ (Option.elim (ρ i) 0 M x : ℤ) = 1
              rw [hi]; exact zpow_zero _
            show mulAct M₀ b i ∈ _; rw [e]; exact one_mem _
          | some j =>
            exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, by
              show ∏ x, b x ^ (M j x) = ∏ x, b x ^ (Option.elim (ρ i) 0 M x : ℤ)
              rw [hi]; rfl⟩

/-! ### Rank bookkeeping over `ℚ` -/

theorem rank_add_le {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The inclusion `ℚⁿ → ℚⁿ⁺¹` as an `n × (n+1)` matrix: right-multiplying appends a zero column. -/
def padCol (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℚ := Matrix.of fun i k => if k = Fin.castSucc i then 1 else 0

theorem mul_padCol_castSucc {p : ℕ} (A : Matrix (Fin p) (Fin n) ℚ) (j : Fin p) (k : Fin n) :
    (A * padCol n) j (Fin.castSucc k) = A j k := by
  simp [Matrix.mul_apply, padCol, Fin.castSucc_inj]

theorem mul_padCol_last {p : ℕ} (A : Matrix (Fin p) (Fin n) ℚ) (j : Fin p) :
    (A * padCol n) j (Fin.last n) = 0 := by
  simp [Matrix.mul_apply, padCol, (Fin.castSucc_lt_last _).ne']

/-! ### The construction -/

/-- `x' = X`, appended to `a` in `K(X)`. -/
noncomputable def extA (a : Fin n → K) : Fin (n + 1) → RatFunc K :=
  Fin.snoc (fun i => ιK K (a i)) RatFunc.X

/-- `y' = X · g(a, b)`, appended to `b` in `K(X)`. -/
noncomputable def extB (a b : Fin n → K) (g : MvPolynomial (Coord n) ℂ) : Fin (n + 1) → RatFunc K :=
  Fin.snoc (fun i => ιK K (b i)) (RatFunc.X * ιK K (MvPolynomial.aeval (Sum.elim a b) g))

theorem extA_castSucc (a : Fin n → K) (i : Fin n) : extA a (Fin.castSucc i) = ιK K (a i) := by
  simp [extA]

theorem extA_last (a : Fin n → K) : extA a (Fin.last n) = RatFunc.X := by simp [extA]

theorem extB_castSucc (a b : Fin n → K) (g : MvPolynomial (Coord n) ℂ) (i : Fin n) :
    extB a b g (Fin.castSucc i) = ιK K (b i) := by simp [extB]

theorem extB_last (a b : Fin n → K) (g : MvPolynomial (Coord n) ℂ) :
    extB a b g (Fin.last n) = RatFunc.X * ιK K (MvPolynomial.aeval (Sum.elim a b) g) := by simp [extB]

theorem algebraMap_ratFunc (c : ℂ) : algebraMap ℂ (RatFunc K) c = ιK K (algebraMap ℂ K c) :=
  IsScalarTower.algebraMap_apply ℂ K (RatFunc K) c

/-- `aeval` commutes with `K → K(X)`: Mathlib's `MvPolynomial.comp_aeval_apply`, read right to left. -/
theorem aeval_ιK {σ : Type} (x : σ → K) (f : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (ιK K ∘ x) f = ιK K (MvPolynomial.aeval x f) :=
  (MvPolynomial.comp_aeval_apply x (ιK K) f).symm

/-- The additive generators of `M · (a', b')`. -/
theorem addAct_ext (a : Fin n → K) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (j : Fin (n + 1)) :
    addAct M (extA a) j =
      ιK K (addActR (M.submatrix id Fin.castSucc) a j) + (M j (Fin.last n) : RatFunc K) * RatFunc.X := by
  simp [addAct, addActR, Fin.sum_univ_castSucc, extA_castSucc, extA_last, map_sum]

/-- The multiplicative generators of `M · (a', b')`. -/
theorem mulAct_ext (a b : Fin n → K) (g : MvPolynomial (Coord n) ℂ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (j : Fin (n + 1)) :
    mulAct M (extB a b g) j = ιK K (mulActR (M.submatrix id Fin.castSucc) b j) *
      (RatFunc.X * ιK K (MvPolynomial.aeval (Sum.elim a b) g)) ^ (M j (Fin.last n)) := by
  simp [mulAct, mulActR, Fin.prod_univ_castSucc, extB_castSucc, extB_last, map_prod, map_zpow₀]

/-! ### Admissibility of the extension -/

theorem ext_mem_G {a b : Fin n → K} (hb : ∀ i, b i ≠ 0) {g : MvPolynomial (Coord n) ℂ}
    (hg : MvPolynomial.aeval (Sum.elim a b) g ≠ 0) : ∀ k, extB a b g k ≠ 0 := by
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [extB_last]; exact mul_ne_zero RatFunc.X_ne_zero ((map_ne_zero _).2 hg)
  · rw [extB_castSucc]; exact (map_ne_zero _).2 (hb i)

theorem ext_dim {a b : Fin n → K} (hdim : locusDim (Sum.elim a b) = n) (g : MvPolynomial (Coord n) ℂ) :
    locusDim (Sum.elim (extA a) (extB a b g)) = ((n + 1 : ℕ) : Cardinal) := by
  have hadj : IntermediateField.adjoin ℂ (range (Sum.elim (extA a) (extB a b g))) =
      IntermediateField.adjoin ℂ (insert RatFunc.X (ιK K '' range (Sum.elim a b))) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k | k, rfl⟩
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [Sum.elim_inl, extA_last]
          exact IntermediateField.subset_adjoin _ _ (mem_insert _ _)
        · simp only [Sum.elim_inl, extA_castSucc]
          exact IntermediateField.subset_adjoin _ _ (mem_insert_of_mem _ ⟨a i, ⟨Sum.inl i, rfl⟩, rfl⟩)
      · refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [Sum.elim_inr, extB_last]
          refine mul_mem (IntermediateField.subset_adjoin _ _ (mem_insert _ _)) ?_
          rw [← aeval_ιK]
          have hmem : MvPolynomial.aeval (ιK K ∘ Sum.elim a b) g ∈
              Algebra.adjoin ℂ (range (ιK K ∘ Sum.elim a b)) := by
            rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g, rfl⟩
          have hsub : range (ιK K ∘ Sum.elim a b) ⊆
              insert RatFunc.X (ιK K '' range (Sum.elim a b)) := by
            rw [Set.range_comp]; exact subset_insert _ _
          exact IntermediateField.algebra_adjoin_le_adjoin ℂ _ (Algebra.adjoin_mono hsub hmem)
        · simp only [Sum.elim_inr, extB_castSucc]
          exact IntermediateField.subset_adjoin _ _ (mem_insert_of_mem _ ⟨b i, ⟨Sum.inr i, rfl⟩, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | ⟨_, ⟨k | k, rfl⟩, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (Fin.last n), by simp [extA_last]⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (Fin.castSucc k), by simp [extA_castSucc]⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr (Fin.castSucc k), by simp [extB_castSucc]⟩
  unfold locusDim
  rw [hadj, trdeg_adjoin_insert (transcendental_X K)]
  unfold locusDim at hdim
  rw [hdim]
  push_cast
  rfl

theorem ext_addFree {a : Fin n → K} (ha : AddFree a) : AddFree (extA a) := by
  intro r hr c h
  simp only [Fin.sum_univ_castSucc, extA_castSucc, extA_last] at h
  by_cases hl : r (Fin.last n) = 0
  · have hr' : (fun i => r (Fin.castSucc i)) ≠ 0 := by
      intro h0; apply hr; funext k
      refine Fin.lastCases hl (fun i => ?_) k
      exact congrFun h0 i
    apply ha _ hr' c
    rw [hl, Int.cast_zero, zero_mul, add_zero, algebraMap_ratFunc] at h
    have h2 : ιK K (∑ i, (r (Fin.castSucc i) : K) * a i) = ιK K (algebraMap ℂ K c) := by
      rw [← h, map_sum]; simp
    exact (ιK K).injective h2
  · apply transcendental_affine (∑ i, (r (Fin.castSucc i) : K) * a i) hl
    have : algebraMap K (RatFunc K) (∑ i, (r (Fin.castSucc i) : K) * a i) +
        (r (Fin.last n) : RatFunc K) * RatFunc.X = algebraMap ℂ (RatFunc K) c := by
      rw [← h, map_sum]; simp
    rw [this, IsScalarTower.algebraMap_apply ℂ K (RatFunc K)]
    exact isAlgebraic_algebraMap _

theorem ext_mulFree {a b : Fin n → K} (hb : ∀ i, b i ≠ 0) (hmf : MulFree b) {g : MvPolynomial (Coord n) ℂ}
    (hg : MvPolynomial.aeval (Sum.elim a b) g ≠ 0) : MulFree (extB a b g) := by
  intro r hr c h
  simp only [Fin.prod_univ_castSucc, extB_castSucc, extB_last] at h
  set G := MvPolynomial.aeval (Sum.elim a b) g
  have hB : ∏ i, (ιK K (b i)) ^ (r (Fin.castSucc i)) = ιK K (∏ i, b i ^ (r (Fin.castSucc i))) := by
    simp [map_prod, map_zpow₀]
  have hBne : ∏ i, b i ^ (r (Fin.castSucc i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hb i)
  by_cases hl : r (Fin.last n) = 0
  · have hr' : (fun i => r (Fin.castSucc i)) ≠ 0 := by
      intro h0; apply hr; funext k
      refine Fin.lastCases hl (fun i => ?_) k
      exact congrFun h0 i
    apply hmf _ hr' c
    rw [hl, zpow_zero, mul_one, hB, algebraMap_ratFunc] at h
    exact (ιK K).injective h
  · apply zpow_ne_algebraMap' (transcendental_X K) hl
      (algebraMap ℂ K c / ((∏ i, b i ^ (r (Fin.castSucc i))) * G ^ (r (Fin.last n))))
    rw [hB, mul_zpow, algebraMap_ratFunc] at h
    have hGne : ιK K G ^ (r (Fin.last n)) ≠ 0 := zpow_ne_zero _ ((map_ne_zero _).2 hg)
    have hBne' : ιK K (∏ i, b i ^ (r (Fin.castSucc i))) ≠ 0 := (map_ne_zero _).2 hBne
    change _ = ιK K _
    rw [map_div₀, map_mul, map_zpow₀, ← h]
    field_simp

/-- `((∏ uᵢ^Aᵢ) wᵠ)ᵖ / ((∏ uᵢ^Bᵢ) wᵖ)ᵠ = ∏ uᵢ^(p Aᵢ − q Bᵢ)`: the powers of `w` cancel. -/
theorem zpow_cancel_aux {F : Type*} [Field F] {ι : Type*} [Fintype ι] (u : ι → F) (hu : ∀ i, u i ≠ 0)
    {w : F} (hw : w ≠ 0) (A B : ι → ℤ) (p q : ℤ) :
    ((∏ i, u i ^ A i) * w ^ q) ^ p / ((∏ i, u i ^ B i) * w ^ p) ^ q = ∏ i, u i ^ (p * A i - q * B i) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm q p,
    mul_div_mul_right _ _ (zpow_ne_zero _ hw), ← Finset.prod_zpow, ← Finset.prod_zpow,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_mul, ← zpow_mul, ← zpow_sub₀ (hu i)]
  congr 1; ring

/-- Rotundity of the extension, case `M`'s last column is `0`. -/
theorem ext_rotund_zero {a b : Fin n → K} (hrot : Rotund a b) (g : MvPolynomial (Coord n) ℂ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hm : ∀ j, M j (Fin.last n) = 0) :
    ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤
      locusDim (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g))) := by
  have hgen : Sum.elim (addAct M (extA a)) (mulAct M (extB a b g)) =
      ιK K ∘ Sum.elim (addActR (M.submatrix id Fin.castSucc) a) (mulActR (M.submatrix id Fin.castSucc) b) := by
    funext k
    rcases k with j | j
    · simp only [Sum.elim_inl, Function.comp_apply, addAct_ext, hm j]; simp
    · simp only [Sum.elim_inr, Function.comp_apply, mulAct_ext, hm j]; simp
  rw [hgen, locusDim_map]
  refine le_trans ?_ (hrot.rect (M.submatrix id Fin.castSucc))
  have hfac : M.map (Int.cast : ℤ → ℚ) =
      (M.submatrix id Fin.castSucc).map (Int.cast : ℤ → ℚ) * padCol n := by
    ext j k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [mul_padCol_last]; simp [hm j]
    · rw [mul_padCol_castSucc]; simp
  rw [hfac]
  exact Nat.cast_le.2 (Matrix.rank_mul_le_left _ _)

/-- `rk M ≤ rk N + 1` for `N_j = m_{j₀} M'_j − m_j M'_{j₀}`, `m_{j₀} ≠ 0`. -/
theorem rank_le_rank_elim_add_one (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) {j₀ : Fin (n + 1)}
    (hj₀ : M j₀ (Fin.last n) ≠ 0) :
    (M.map (Int.cast : ℤ → ℚ)).rank ≤
      ((Matrix.of fun j i => M j₀ (Fin.last n) * M j (Fin.castSucc i) -
        M j (Fin.last n) * M j₀ (Fin.castSucc i) : Matrix (Fin (n + 1)) (Fin n) ℤ).map
          (Int.cast : ℤ → ℚ)).rank + 1 := by
  set N : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of fun j i => M j₀ (Fin.last n) * M j (Fin.castSucc i) -
    M j (Fin.last n) * M j₀ (Fin.castSucc i)
  have hq : (M j₀ (Fin.last n) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hj₀
  have hdec : M.map (Int.cast : ℤ → ℚ) =
      ((M j₀ (Fin.last n) : ℚ))⁻¹ • ((N.map (Int.cast : ℤ → ℚ)) * padCol n) +
        Matrix.vecMulVec (fun j => (M j (Fin.last n) : ℚ) / M j₀ (Fin.last n))
          ((M.map (Int.cast : ℤ → ℚ)) j₀) := by
    ext j k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Matrix.add_apply, Matrix.smul_apply, mul_padCol_last, smul_zero, zero_add,
        Matrix.vecMulVec_apply]
      simp only [Matrix.map_apply]
      field_simp
    · rw [Matrix.add_apply, Matrix.smul_apply, mul_padCol_castSucc, Matrix.vecMulVec_apply]
      simp only [Matrix.map_apply, N, Matrix.of_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
      field_simp
      ring
  rw [hdec]
  refine (rank_add_le _ _).trans (add_le_add ?_ (Matrix.rank_vecMulVec_le _ _))
  rw [Matrix.smul_eq_diagonal_mul]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Rotundity of the extension, case `m_{j₀} ≠ 0`. -/
theorem ext_rotund_ne {a b : Fin n → K} (hb : ∀ i, b i ≠ 0) (hrot : Rotund a b) {g : MvPolynomial (Coord n) ℂ}
    (hg : MvPolynomial.aeval (Sum.elim a b) g ≠ 0) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    {j₀ : Fin (n + 1)} (hj₀ : M j₀ (Fin.last n) ≠ 0) :
    ((M.map (Int.cast : ℤ → ℚ)).rank : Cardinal) ≤
      locusDim (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g))) := by
  set N : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of fun j i => M j₀ (Fin.last n) * M j (Fin.castSucc i) -
    M j (Fin.last n) * M j₀ (Fin.castSucc i) with hN
  have hW : RatFunc.X * ιK K (MvPolynomial.aeval (Sum.elim a b) g) ≠ 0 :=
    mul_ne_zero RatFunc.X_ne_zero ((map_ne_zero _).2 hg)
  have hAmem : ∀ j, addAct M (extA a) j ∈
      IntermediateField.adjoin ℂ (range (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g)))) := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
  have hBmem : ∀ j, mulAct M (extB a b g) j ∈
      IntermediateField.adjoin ℂ (range (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g)))) := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
  have hNa : ∀ j, ιK K (addActR N a j) = (M j₀ (Fin.last n) : RatFunc K) * addAct M (extA a) j -
      (M j (Fin.last n) : RatFunc K) * addAct M (extA a) j₀ := by
    intro j
    rw [addAct_ext, addAct_ext]
    simp only [addActR, hN, Matrix.of_apply, Matrix.submatrix_apply, id, map_sum, map_sub, map_mul,
      map_intCast, Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    ring_nf
  have hNb : ∀ j, ιK K (mulActR N b j) =
      (mulAct M (extB a b g) j) ^ (M j₀ (Fin.last n)) / (mulAct M (extB a b g) j₀) ^ (M j (Fin.last n)) := by
    intro j
    rw [mulAct_ext, mulAct_ext]
    have hbne : ∀ i, ιK K (b i) ≠ 0 := fun i => (map_ne_zero _).2 (hb i)
    have e1 : ∀ j', ιK K (mulActR (M.submatrix id Fin.castSucc) b j') =
        ∏ i, (ιK K (b i)) ^ (M j' (Fin.castSucc i)) := by
      intro j'; simp [mulActR, map_prod, map_zpow₀]
    rw [e1, e1, zpow_cancel_aux _ hbne hW]
    simp [mulActR, hN, map_prod, map_zpow₀]
  have hx : Transcendental K (addAct M (extA a) j₀) := by
    rw [addAct_ext]; exact transcendental_affine _ hj₀
  have hsub : insert (addAct M (extA a) j₀) (ιK K '' range (Sum.elim (addActR N a) (mulActR N b))) ⊆
      IntermediateField.adjoin ℂ (range (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g)))) := by
    rintro _ (rfl | ⟨_, ⟨k | k, rfl⟩, rfl⟩)
    · exact hAmem j₀
    · simp only [Sum.elim_inl]; rw [hNa]
      exact sub_mem (mul_mem (intCast_mem _ _) (hAmem k)) (mul_mem (intCast_mem _ _) (hAmem j₀))
    · simp only [Sum.elim_inr]; rw [hNb]
      exact div_mem (zpow_mem (hBmem k) _) (zpow_mem (hBmem j₀) _)
  have hlow : locusDim (Sum.elim (addActR N a) (mulActR N b)) + 1 ≤
      locusDim (Sum.elim (addAct M (extA a)) (mulAct M (extB a b g))) := by
    unfold locusDim
    rw [← trdeg_adjoin_insert hx]
    exact trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2 hsub))
      (IntermediateField.inclusion_injective _)
  refine le_trans ?_ hlow
  calc (((M.map (Int.cast : ℤ → ℚ)).rank : ℕ) : Cardinal)
      ≤ (((N.map (Int.cast : ℤ → ℚ)).rank + 1 : ℕ) : Cardinal) :=
        Nat.cast_le.2 (rank_le_rank_elim_add_one M hj₀)
    _ = ((N.map (Int.cast : ℤ → ℚ)).rank : Cardinal) + 1 := Nat.cast_succ _
    _ ≤ _ := add_le_add (hrot.rect N) le_rfl

/-- Rotundity of the extension. -/
theorem ext_rotund {a b : Fin n → K} (hb : ∀ i, b i ≠ 0) (hrot : Rotund a b) {g : MvPolynomial (Coord n) ℂ}
    (hg : MvPolynomial.aeval (Sum.elim a b) g ≠ 0) : Rotund (extA a) (extB a b g) := by
  intro M
  by_cases hm : ∀ j, M j (Fin.last n) = 0
  · exact ext_rotund_zero hrot g M hm
  · obtain ⟨j₀, hj₀⟩ := not_forall.1 hm
    exact ext_rotund_ne hb hrot hg M hj₀

/-- **The extension is admissible** for every `g` not vanishing on `V`. -/
theorem admissible_ext {a b : Fin n → K} (h : Admissible a b) {g : MvPolynomial (Coord n) ℂ}
    (hg : MvPolynomial.aeval (Sum.elim a b) g ≠ 0) : Admissible (extA a) (extB a b g) where
  mem_G := ext_mem_G h.mem_G hg
  dim_eq := ext_dim h.dim_eq g
  addFree := ext_addFree h.addFree
  mulFree := ext_mulFree h.mem_G h.mulFree hg
  rotund := ext_rotund h.mem_G h.rotund hg

/-! ### Transfer back, and the converse -/

/-- `Coord n ↪ Coord (n+1)` on both summands. -/
def castCoord (n : ℕ) : Coord n → Coord (n + 1) := Sum.map Fin.castSucc Fin.castSucc

/-- **Rabinovich.** The single-point form implies the Zariski-dense form, for every `E`. -/
theorem ExpAlgClosedPt.dense {E : ℂ → ℂ} (h : ExpAlgClosedPt E) : ExpAlgClosed E := by
  intro n K _ _ a b ha g hg
  obtain ⟨z', hz', hV⟩ := h (n + 1) (RatFunc K) (extA a) (extB a b g) (admissible_ext ha hg)
  have hcomp : Sum.elim (extA a) (extB a b g) ∘ castCoord n = ιK K ∘ Sum.elim a b := by
    funext k; rcases k with i | i <;> simp [castCoord, extA_castSucc, extB_castSucc]
  have hz : Sum.elim (fun i => z' (Fin.castSucc i)) (E ∘ fun i => z' (Fin.castSucc i)) =
      Sum.elim z' (E ∘ z') ∘ castCoord n := by
    funext k; rcases k with i | i <;> rfl
  refine ⟨fun i => z' (Fin.castSucc i), fun i => hz' _, ?_, ?_⟩
  · -- `(z, E z) ∈ V`
    intro f hf
    have h1 := hV (MvPolynomial.rename (castCoord n) f) (by
      rw [MvPolynomial.aeval_rename, hcomp, aeval_ιK, hf, map_zero])
    rw [MvPolynomial.eval_rename] at h1
    rw [hz]; exact h1
  · -- `g(z, E z) ≠ 0`, from `E(z'ₙ) = z'ₙ · g(z, E z)` and `E(z'ₙ) ≠ 0`
    intro hg0
    rw [hz] at hg0
    have h1 := hV (MvPolynomial.X (Sum.inr (Fin.last n)) -
        MvPolynomial.X (Sum.inl (Fin.last n)) * MvPolynomial.rename (castCoord n) g) (by
      rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, hcomp,
        aeval_ιK]
      simp [extA_last, extB_last])
    rw [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, hg0, mul_zero,
      sub_zero] at h1
    exact hz' (Fin.last n) (by simpa using h1)

/-- **B–K's remark after Def 10.3, as a theorem:** the Zariski-dense and single-point forms agree, for every `E`. -/
theorem expAlgClosed_iff_pt (E : ℂ → ℂ) : ExpAlgClosed E ↔ ExpAlgClosedPt E :=
  ⟨ExpAlgClosed.pt, ExpAlgClosedPt.dense⟩

/-- The simpler extension `y' = g` with `g = y₀` at the diagonal point `a = b = X` gives `b' = (X, X)`, which is
not multiplicatively free: `b'₀ · b'₁⁻¹ = 1`. -/
theorem not_mulFree_naive : ¬ MulFree (n := 2) (K := RatFunc ℂ) ![RatFunc.X, RatFunc.X] := by
  intro h
  apply h ![1, -1] (by decide) 1
  simp [Fin.prod_univ_two, RatFunc.X_ne_zero]

end SpectralArithmetic.ExpAlgClosedness
