import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Data.Nat.ChineseRemainder

/-! # AdelicLattice — `ℚ` is dense in the finite adeles

**The statement.** `ℚ` is dense in the finite adeles `𝔸_f`, and discrete in `𝔸 = ℝ × 𝔸_f`: dense in each
factor, discrete in the product. This file proves the density in `𝔸_f`. The archimedean density is
Mathlib's `NumberField.InfiniteAdeleRing.denseRange_algebraMap`. The discreteness in the product is
`NumberField.AdeleRing.discrete` in the FLT project; it is cited here, not used.

**Scaling instead of partial fractions.** The classical route to `𝔸ᶠ = ℚ + Ẑ` extracts a
principal part at each bad place. That is avoidable: `Ẑ` is an open subring and every finite adele
has *bounded denominator*, because the restricted product makes it integral at all but finitely
many places. So it suffices to scale into the integral part by a single nonzero integer, and
multiplication by `1/n` is a topological automorphism carrying the approximation back. Scaling
replaces principal parts, and the input is pure finiteness.

**A technical point.** The file works through the field-level equivalence `adicCompletion.padicEquiv`,
not the integer-level `adicCompletionIntegers.padicIntEquiv`: the latter carries two different algebra
instances (`instAlgebraSubtypeAdicCompletion…` and `Ring.toIntAlgebra`), which blocks `.continuous`,
`.bijective` and `.surjective`. Integrality is stated as `Valued.v … ≤ 1`, a norm bound, and never as
subtype membership. `Mathlib.NumberTheory.Padics.RingHoms` has to be imported explicitly.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum

namespace SpectralArithmetic.AdelicLattice

/-! ## 1. One place: scaling into the valuation ring -/

/-- **Every `p`-adic number is a bounded power of `p` away from `ℤ_[p]`.** The archimedean-free
half of "bounded denominator", at a single place. -/
theorem exists_pow_mul_norm_le_one {p : ℕ} [hp : Fact (Nat.Prime p)] (x : ℚ_[p]) :
    ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ hp1
  refine ⟨k, ?_⟩
  have hppos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (lt_trans one_pos hp1) k
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hppos, mul_one]
  exact le_of_lt hk

/-- The primality `Fact` the `ℚ_[p]` API needs, at the prime `v` corresponds to. Local: it is keyed
on `primesEquiv`, so it never fires outside this file. -/
local instance factPrime (v : HeightOneSpectrum ℤ) : Fact (Nat.Prime (primesEquiv v : ℕ)) :=
  Fact.mk (primesEquiv v).2

/-! ## 2. Transport: integrality as a norm bound

This is the field-level equivalence (`adicCompletion.padicEquiv`), on purpose; see the header. -/

/-- **Integrality at `v` is a norm bound after transport.** Both directions, from
`adicCompletion.padicEquiv_bijOn`: `MapsTo` gives `→`, and `SurjOn` + injectivity gives `←`. -/
theorem mem_adicCompletionIntegers_iff_norm_le_one (v : HeightOneSpectrum ℤ)
    (x : v.adicCompletion ℚ) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖adicCompletion.padicEquiv v x‖ ≤ 1 := by
  -- `PadicInt.mem_subring_iff` is `Iff.rfl`, so membership and the norm bound are defeq.
  have hbij := adicCompletion.padicEquiv_bijOn (R := ℤ) v
  constructor
  · intro hx
    exact hbij.mapsTo hx
  · intro hx
    obtain ⟨z, hz, hzx⟩ := hbij.surjOn hx
    rwa [(adicCompletion.padicEquiv v).injective hzx] at hz

/-- **Step A′ at one place.** Some power of the residue characteristic scales `x` into the
valuation ring. -/
theorem exists_pow_mul_mem_adicCompletionIntegers (v : HeightOneSpectrum ℤ)
    (x : v.adicCompletion ℚ) :
    ∃ k : ℕ, (algebraMap ℚ (v.adicCompletion ℚ)) ((primesEquiv v : ℕ) ^ k : ℚ) * x
      ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨k, hk⟩ := exists_pow_mul_norm_le_one (adicCompletion.padicEquiv v x)
  refine ⟨k, ?_⟩
  rw [mem_adicCompletionIntegers_iff_norm_le_one, map_mul]
  simp only [map_pow, AlgHomClass.commutes, map_natCast]
  simpa using hk

/-- A natural number is integral at every place. `coe_mem_adicCompletionIntegers` takes its
argument in `ℤ`; this is the `ℚ`-shaped restatement the assembly consumes. -/
theorem natCast_mem_adicCompletionIntegers (v : HeightOneSpectrum ℤ) (n : ℕ) :
    (algebraMap ℚ (v.adicCompletion ℚ)) (n : ℚ) ∈ v.adicCompletionIntegers ℚ :=
  coe_mem_adicCompletionIntegers v (n : ℤ)

/-! ## 3. Step A′ globally — bounded denominator

The input is *pure finiteness*: `a.2` says a finite adele is integral at all but finitely many
places, so a single integer clears all of them at once. No principal parts. -/

/-- **Step A′.** Every finite adele has bounded denominator: one nonzero natural number scales it
into the valuation ring at **every** place simultaneously.

This is the replacement for the classical partial-fractions route to `𝔸ᶠ = ℚ + Ẑ`. The bad set is
finite by the restricted-product condition, each bad place is cleared by
`exists_pow_mul_mem_adicCompletionIntegers`, and the product of those prime powers works everywhere
at once — at a good place because a natural number is integral there, at a bad place because the
other factors are. -/
theorem exists_natCast_mul_mem_adicCompletionIntegers (a : FiniteAdeleRing ℤ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ v : HeightOneSpectrum ℤ,
      (algebraMap ℚ (v.adicCompletion ℚ)) (n : ℚ) * a v ∈ v.adicCompletionIntegers ℚ := by
  classical
  have hfin : {v : HeightOneSpectrum ℤ | a v ∉ v.adicCompletionIntegers ℚ}.Finite :=
    Filter.eventually_cofinite.mp a.2
  choose k hk using fun w => exists_pow_mul_mem_adicCompletionIntegers w (a w)
  refine ⟨∏ w ∈ hfin.toFinset, (primesEquiv w : ℕ) ^ k w, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (primesEquiv w).2.ne_zero
  · intro v
    by_cases hv : v ∈ hfin.toFinset
    · -- Bad place: split off the `v`-factor; it clears `a v`, the rest is an integer.
      rw [← Finset.mul_prod_erase _ _ hv]
      have hsplit : ((((primesEquiv v : ℕ) ^ k v *
            ∏ w ∈ hfin.toFinset.erase v, (primesEquiv w : ℕ) ^ k w : ℕ)) : ℚ)
          = (((primesEquiv v : ℕ) ^ k v : ℚ))
            * ((∏ w ∈ hfin.toFinset.erase v, (primesEquiv w : ℕ) ^ k w : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hsplit, map_mul]
      have hrest := natCast_mem_adicCompletionIntegers v
        (∏ w ∈ hfin.toFinset.erase v, (primesEquiv w : ℕ) ^ k w)
      have hmain := hk v
      have : (algebraMap ℚ (v.adicCompletion ℚ)) (((primesEquiv v : ℕ) ^ k v : ℚ))
            * (algebraMap ℚ (v.adicCompletion ℚ))
              (((∏ w ∈ hfin.toFinset.erase v, (primesEquiv w : ℕ) ^ k w : ℕ) : ℚ)) * a v
          = ((algebraMap ℚ (v.adicCompletion ℚ)) (((primesEquiv v : ℕ) ^ k v : ℚ)) * a v)
            * (algebraMap ℚ (v.adicCompletion ℚ))
              (((∏ w ∈ hfin.toFinset.erase v, (primesEquiv w : ℕ) ^ k w : ℕ) : ℚ)) := by
        ring
      rw [this]
      exact mul_mem hmain hrest
    · -- Good place: `a v` is already integral and the scalar is a natural number.
      have hav : a v ∈ v.adicCompletionIntegers ℚ := by
        by_contra hcon
        exact hv (hfin.mem_toFinset.mpr hcon)
      exact mul_mem (natCast_mem_adicCompletionIntegers v _) hav

/-! ## 4. Step B — simultaneous integer approximation (CRT)

Per-place density of `ℤ` is upstream (`PadicInt.denseRange_natCast`) but does **not** give what is
needed: density in a *product* is strictly stronger than density in each factor, and the gap is
exactly the Chinese remainder theorem. `Nat.chineseRemainderOfFinset` supplies it over an arbitrary
`Finset`, so no induction is hand-rolled here. -/

/-- **One place.** `appr` is already the approximant; this is it packaged as a norm bound. -/
theorem exists_natCast_norm_sub_le {p : ℕ} [Fact (Nat.Prime p)] (y : ℤ_[p]) (n : ℕ) :
    ∃ m : ℕ, ‖y - (m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) :=
  ⟨y.appr n, (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n y)⟩

/-- A congruence mod `p ^ n` is a `p`-adic norm bound. This is the bridge that lets CRT — a
statement about `ℕ` — land in `ℤ_[p]`. -/
theorem norm_sub_le_of_modEq {p : ℕ} [Fact (Nat.Prime p)] {a m n : ℕ}
    (h : m ≡ a [MOD p ^ n]) : ‖(a : ℤ_[p]) - (m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  have hz : ((p ^ n : ℕ) : ℤ) ∣ (a : ℤ) - (m : ℤ) := Nat.modEq_iff_dvd.mp h
  have := map_dvd (Int.castRingHom ℤ_[p]) hz
  simpa using this

/-- **Step B.** A single natural number approximates a whole finite family of `p`-adic integers,
one prime at a time, to any prescribed precision.

This is the statement that fails factor-by-factor and needs CRT: the moduli `p_v ^ n` are pairwise
coprime because distinct places have distinct residue characteristics, which is exactly what
`primesEquiv`'s injectivity supplies. -/
theorem exists_natCast_norm_sub_le_finset (T : Finset (HeightOneSpectrum ℤ))
    (y : ∀ v : HeightOneSpectrum ℤ, ℤ_[(primesEquiv v : ℕ)]) (n : ℕ) :
    ∃ m : ℕ, ∀ v ∈ T, ‖y v - (m : ℤ_[(primesEquiv v : ℕ)])‖
      ≤ ((primesEquiv v : ℕ) : ℝ) ^ (-n : ℤ) := by
  classical
  have hs : ∀ v ∈ T, (fun w => ((primesEquiv w : ℕ)) ^ n) v ≠ 0 :=
    fun v _ => pow_ne_zero _ (primesEquiv v).2.ne_zero
  have pp : Set.Pairwise (T : Set (HeightOneSpectrum ℤ))
      (Function.onFun Nat.Coprime fun w => ((primesEquiv w : ℕ)) ^ n) := by
    intro v _ w _ hvw
    refine Nat.Coprime.pow _ _ ?_
    refine (Nat.coprime_primes (primesEquiv v).2 (primesEquiv w).2).mpr ?_
    intro hcon
    exact hvw (primesEquiv.injective (Subtype.ext hcon))
  obtain ⟨m, hm⟩ :=
    Nat.chineseRemainderOfFinset (fun w => (y w).appr n)
      (fun w => ((primesEquiv w : ℕ)) ^ n) T hs pp
  refine ⟨m, fun v hv => ?_⟩
  have hsplit : y v - (m : ℤ_[(primesEquiv v : ℕ)])
      = (y v - ((y v).appr n : ℤ_[(primesEquiv v : ℕ)]))
        + (((y v).appr n : ℤ_[(primesEquiv v : ℕ)]) - (m : ℤ_[(primesEquiv v : ℕ)])) := by
    ring
  rw [hsplit]
  refine le_trans (PadicInt.nonarchimedean _ _) (max_le ?_ ?_)
  · exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (PadicInt.appr_spec n (y v))
  · exact norm_sub_le_of_modEq (hm v hv)

/-- **Step B, on the completion side.** The same approximant, with the `ℤ_[p]` ↔ `ℚ_[p]` norm
bookkeeping done once here so the combine never has to unfold a subtype norm. -/
theorem exists_natCast_norm_sub_le_finset' (T : Finset (HeightOneSpectrum ℤ))
    (x : ∀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ)
    (hx : ∀ v, x v ∈ v.adicCompletionIntegers ℚ) (N : ℕ) :
    ∃ m : ℕ, ∀ v ∈ T,
      ‖(adicCompletion.padicEquiv v) ((m : ℕ) : v.adicCompletion ℚ)
        - (adicCompletion.padicEquiv v) (x v)‖ ≤ ((primesEquiv v : ℕ) : ℝ) ^ (-N : ℤ) := by
  obtain ⟨m, hm⟩ := exists_natCast_norm_sub_le_finset T
    (fun v => ⟨adicCompletion.padicEquiv v (x v), by
      rw [← mem_adicCompletionIntegers_iff_norm_le_one]; exact hx v⟩) N
  refine ⟨m, fun v hv => ?_⟩
  have hb := hm v hv
  rw [norm_sub_rev]
  rw [map_natCast]
  exact hb

/-! ## 5. Toward the combine — transported balls are a neighbourhood basis -/

/-- The valuation ring is open at every place. This is the `hAopen` hypothesis the
`RestrictedProduct` neighbourhood API asks for. -/
theorem isOpen_adicCompletionIntegers (v : HeightOneSpectrum ℤ) :
    IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) :=
  Valued.isOpen_valuationSubring _

/-- **Balls pulled back through `padicEquiv` are a neighbourhood basis at each place.** This is
what lets Step B's norm bounds discharge an arbitrary neighbourhood in the combine. -/
theorem exists_pow_ball_subset (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ)
    {W : Set (v.adicCompletion ℚ)} (hW : W ∈ nhds x) :
    ∃ n : ℕ, {y : v.adicCompletion ℚ |
      ‖adicCompletion.padicEquiv v y - adicCompletion.padicEquiv v x‖
        ≤ ((primesEquiv v : ℕ) : ℝ) ^ (-n : ℤ)} ⊆ W := by
  set e := (adicCompletion.padicEquiv v).toHomeomorph with he
  have himg : e '' W ∈ nhds (e x) := e.isOpenMap.image_mem_nhds hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt ((primesEquiv v : ℕ)) hε
  refine ⟨n, fun y hy => ?_⟩
  have hlt : dist (e y) (e x) < ε := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hy hn
  have : e y ∈ e '' W := hball (Metric.mem_ball.mpr hlt)
  obtain ⟨w, hw, hwy⟩ := this
  rwa [← e.injective hwy]

/-! ## 6. The combine

Integral adeles first (`structureMap` drops us into the product topology, where CRT is exactly
what is needed), then general adeles by scaling. -/

/-- **Density at integral adeles.** An adele that is integral everywhere is a limit of rationals.

`nhds_eq_map_structureMap` turns a neighbourhood in the restricted product into one in the
*product*, `Filter.mem_pi` gives a finite box, `exists_pow_ball_subset` turns each coordinate's
open set into a precision, and Step B produces the single integer that meets them all. -/
theorem mem_closure_of_forall_mem_integers (a : FiniteAdeleRing ℤ ℚ)
    (ha : ∀ v, a v ∈ v.adicCompletionIntegers ℚ) :
    a ∈ closure (Set.range (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))) := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  -- The witness for `structureMap` is `a` itself, definitionally — so no `obtain`, which would
  -- try to `subst a` and break the motive.
  set z : ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ := fun v => ⟨a v, ha v⟩ with hzdef
  have hUz : U ∈ nhds (RestrictedProduct.structureMap _ _ _ z) := hU
  rw [RestrictedProduct.nhds_eq_map_structureMap isOpen_adicCompletionIntegers z] at hUz
  -- `Filter.mem_map` is `Iff.rfl`, so take it by defeq: `rw` cannot see through
  -- `FiniteAdeleRing ℤ ℚ` vs its `RestrictedProduct` unfolding.
  have hUz' : (RestrictedProduct.structureMap _ _ _) ⁻¹' U ∈ nhds z := hUz
  rw [nhds_pi, Filter.mem_pi] at hUz'
  obtain ⟨I, hI, t, ht, htsub⟩ := hUz'
  -- pull each `t v` back to an ambient neighbourhood, then to a precision
  have hstep : ∀ v : HeightOneSpectrum ℤ, ∃ n : ℕ, ∀ w : v.adicCompletionIntegers ℚ,
      ‖adicCompletion.padicEquiv v (w : v.adicCompletion ℚ)
        - adicCompletion.padicEquiv v (z v : v.adicCompletion ℚ)‖
          ≤ ((primesEquiv v : ℕ) : ℝ) ^ (-n : ℤ) → w ∈ t v := by
    intro v
    have hsub : t v ∈ nhds (z v) := ht v
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hsub
    obtain ⟨W, hWnhds, hWsub⟩ := hsub
    obtain ⟨n, hn⟩ := exists_pow_ball_subset v (z v : v.adicCompletion ℚ) hWnhds
    exact ⟨n, fun w hw => hWsub (hn hw)⟩
  choose n hn using hstep
  -- Step B at the uniform precision `hI.toFinset.sup n`
  obtain ⟨m, hm⟩ := exists_natCast_norm_sub_le_finset' hI.toFinset
    (fun v => (z v : v.adicCompletion ℚ)) (fun v => (z v).2) (hI.toFinset.sup n)
  refine ⟨algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ), ?_, ⟨(m : ℚ), rfl⟩⟩
  -- the rational `m` lands in `U`
  have hbox : (fun v : HeightOneSpectrum ℤ =>
      ((m : ℕ) : v.adicCompletionIntegers ℚ)) ∈ Set.pi I t := by
    intro v hv
    refine hn v _ ?_
    have hvT : v ∈ hI.toFinset := hI.mem_toFinset.mpr hv
    have hle : ((primesEquiv v : ℕ) : ℝ) ^ (-(hI.toFinset.sup n) : ℤ)
        ≤ ((primesEquiv v : ℕ) : ℝ) ^ (-(n v) : ℤ) := by
      apply zpow_le_zpow_right₀
      · exact_mod_cast (primesEquiv v).2.one_lt.le
      · exact neg_le_neg (by exact_mod_cast Finset.le_sup hvT)
    exact le_trans (hm v hvT) hle
  have hmem := htsub hbox
  have heq : RestrictedProduct.structureMap _ _ _
      (fun v : HeightOneSpectrum ℤ => ((m : ℕ) : v.adicCompletionIntegers ℚ))
      = algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (m : ℚ) := by
    apply RestrictedProduct.ext
    intro v
    exact (map_natCast (algebraMap ℚ (v.adicCompletion ℚ)) m).symm
  have hmem' : RestrictedProduct.structureMap _ _ _
      (fun v : HeightOneSpectrum ℤ => ((m : ℕ) : v.adicCompletionIntegers ℚ)) ∈ U := hmem
  rwa [heq] at hmem'

/-- **`ℚ` is dense in the finite adeles.**

The name matches `NumberField.InfiniteAdeleRing.denseRange_algebraMap`. Together with the discreteness of
`ℚ` in `𝔸 = ℝ × 𝔸ᶠ`: `ℚ` is dense in each factor and discrete in the product.

Proof: scaling moves `a` into the integral part by a nonzero `n`; §6 gives density there; and
multiplication by `algebraMap (n : ℚ)⁻¹` is continuous and maps rationals to rationals, so the
approximation transports back. -/
theorem denseRange_algebraMap : DenseRange (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) := by
  intro a
  obtain ⟨n, hn0, hn⟩ := exists_natCast_mul_mem_adicCompletionIntegers a
  have hq : ((n : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hca : ∀ v, (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (n : ℚ) * a) v
      ∈ v.adicCompletionIntegers ℚ := fun v => hn v
  have hcl := mem_closure_of_forall_mem_integers _ hca
  have hcont : Continuous fun x : FiniteAdeleRing ℤ ℚ =>
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((n : ℚ)⁻¹) * x := continuous_const.mul continuous_id
  have ha' : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((n : ℚ)⁻¹)
      * (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (n : ℚ) * a) = a := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
  have hsub : (fun x : FiniteAdeleRing ℤ ℚ =>
        algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((n : ℚ)⁻¹) * x) ''
        Set.range (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      ⊆ Set.range (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨(n : ℚ)⁻¹ * q, by rw [map_mul]⟩
  have hmem : a ∈ closure ((fun x : FiniteAdeleRing ℤ ℚ =>
      algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((n : ℚ)⁻¹) * x) ''
      Set.range (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))) := by
    rw [← ha']
    exact image_closure_subset_closure_image hcont ⟨_, hcl, rfl⟩
  exact closure_mono hsub hmem

end SpectralArithmetic.AdelicLattice
