/-
# Names for condensed sets

A thin layer over Mathlib's `Condensed` namespace.

1. `discreteSet`, `discreteAb`: the discrete functors into `CondensedSet` and `CondensedAb`.
2. `continuousShadow`, `continuousShadow_map`: the condensed set of a topological space, from
   `topCatToCondensedSet` after a `ULift` that carries the topology into the right universe.
-/

import Mathlib.Condensed.Basic
import Mathlib.Condensed.Module
import Mathlib.Condensed.Discrete.Basic
import Mathlib.Condensed.TopComparison
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

namespace SpectralArithmetic.Pyknotic

universe u

open CategoryTheory

/-! ## 1. Discrete functors

`CondensedSet` and `CondensedAb` are not re-exported here, to avoid ambiguity with Mathlib's names. -/

/-- The discrete functor `Type (u+1) ⥤ CondensedSet` from
`Mathlib.Condensed.Discrete.Basic`. -/
noncomputable abbrev discreteSet : Type (u + 1) ⥤ CondensedSet.{u} :=
  Condensed.discrete (Type (u + 1))

/-- The discrete (constant-sheaf) functor on the abelian side. Since
`CondensedAb = Condensed (ModuleCat (ULift ℤ))`, `Condensed.discrete` at `ModuleCat (ULift ℤ)` lands
directly in `CondensedAb`. -/
noncomputable def discreteAb : ModuleCat.{1} (ULift.{1} ℤ) ⥤ CondensedAb.{0} :=
  Condensed.discrete _

/-! ## 2. The condensed set of a topological space

`topCatToCondensedSet : TopCat.{u+1} ⥤ CondensedSet.{u}` is Mathlib's functor from topological spaces to
condensed sets. A bare
`T : Type u` with a topology lives one universe too low, so we lift it with
`ULift.{u+1}` (which carries the topology via `ULift.topologicalSpace`) before
applying the functor. -/

/-- The condensed set of a topological type:
`ULift` into `Type (u+1)`, then `topCatToCondensedSet`. -/
noncomputable def continuousShadow
    (T : Type u) [TopologicalSpace T] : CondensedSet.{u} :=
  topCatToCondensedSet.obj (TopCat.of (ULift.{u + 1, u} T))

/-- Functoriality of `continuousShadow` on continuous maps: lift `f` to the
`ULift`ed spaces (continuous via `continuous_uLift_up/down`) and apply
`topCatToCondensedSet.map`. -/
noncomputable def continuousShadow_map
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) :
    continuousShadow A ⟶ continuousShadow B :=
  topCatToCondensedSet.map
    (TopCat.ofHom (X := ULift.{u + 1, u} A) (Y := ULift.{u + 1, u} B)
      (ContinuousMap.mk (fun x => ULift.up (f x.down))
        (continuous_uliftUp.comp (hf.comp continuous_uliftDown))))

end SpectralArithmetic.Pyknotic
