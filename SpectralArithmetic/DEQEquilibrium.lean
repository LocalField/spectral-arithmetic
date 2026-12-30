/-
# The time average of an orthogonal recurrence is a fixed point

> For an orthogonal evolution `z_{t+1} = U z_t` with `U ∈ O(d)`, the time-averaged limit
> `z* = lim_{T→∞} (1/T) ∑_{t<T} Uᵗ z₀` exists, lies in `ker(I − U)`, and is the element of that
> subspace closest to `z₀`.

This is the **von Neumann mean ergodic theorem**, which Mathlib has as
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`, with the single hypothesis `‖f‖ ≤ 1`.
It gives all three clauses at once:

* *exists*: the `Tendsto`;
* *lies in `ker(I − U)`*: the limit is valued in `LinearMap.eqLocus f 1`, which is `ker(I − U)`
  (`eqLocus_eq_ker_sub_one` below);
* *closest element*: the limit is `orthogonalProjection`.

So this file contains **no new analysis**. It applies that theorem to `DEQBlock.composedRotation`; the
content is the isometry bridge of §1, from `Uᵀ U = 1` for matrices to `‖U‖ ≤ 1` for operators.

The consequence (§4): the time average of *any* initial state is a root of the deep-equilibrium (DEQ)
equation `f z = z`, so `CayleyTransform.IsDEQRoot` is inhabited **without a contraction hypothesis**.
Iteration does not converge for a general orthogonal `U`, which rotates forever; the *average* does.

## Scope

* The same route works for any positive definite metric `η`: `Uᵀ η U = η` makes `U` an isometry of the
  inner product `⟪x, y⟫_η = xᴴ η y` (Mathlib's `Matrix.toInnerProductSpace`), and the projection is then
  taken in that inner product. It fails for an **indefinite** `η` (the case `O(p,q)`), where `⟪·,·⟫_η` is
  not an inner product and `‖U‖ ≤ 1` can fail. This file does the case `η = 1`.
* This is about the *existence* of an equilibrium, not its geometry.
-/

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import SpectralArithmetic.CayleyTransform

namespace SpectralArithmetic.Cayley

open Matrix Filter Topology WithLp
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## 1. The isometry bridge: `Uᵀ U = 1` ⟹ `‖U‖ ≤ 1`

The Stiefel condition is a `Matrix` equation; the mean ergodic theorem wants an operator
norm bound on `EuclideanSpace`. `Matrix.toEuclideanLin` is the transport, and the inner
product is preserved on the nose, so the induced map is a `LinearIsometry` and the norm
bound is free rather than estimated. -/

/-- An orthogonal matrix preserves the Euclidean inner product.

`⟪Ux, Uy⟫ = ⟪x, y⟫`, by `(U *ᵥ y) ⬝ᵥ (U *ᵥ x) = y ᵥ* (Uᵀ * U) ⬝ᵥ x = y ⬝ᵥ x`. -/
theorem inner_toEuclideanLin_of_mem_Stiefel
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin U y⟫ = ⟪x, y⟫ := by
  have hU' : Uᵀ * U = 1 := hU
  show (U *ᵥ ofLp y) ⬝ᵥ star (U *ᵥ ofLp x) = (ofLp y) ⬝ᵥ star (ofLp x)
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU', Matrix.vecMul_one]

/-- The linear isometry of `EuclideanSpace ℝ (Fin n)` induced by an orthogonal matrix. -/
noncomputable def toIsometry
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin U).isometryOfInner (inner_toEuclideanLin_of_mem_Stiefel hU)

/-- The continuous linear operator of `EuclideanSpace ℝ (Fin n)` induced by an orthogonal
matrix. This is the object the mean ergodic theorem consumes. -/
noncomputable def toCLM
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (toIsometry hU).toContinuousLinearMap

@[simp]
theorem toCLM_apply
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n)
    (x : EuclideanSpace ℝ (Fin n)) :
    toCLM hU x = Matrix.toEuclideanLin U x := rfl

/-- **The norm bound.** An orthogonal matrix acts with operator norm `≤ 1`. This is the
single hypothesis the mean ergodic theorem needs, and the whole content of §1. -/
theorem norm_toCLM_le_one
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n) :
    ‖toCLM hU‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-! ## 2. `eqLocus f 1` is `ker(I − f)`

Mathlib's mean ergodic theorem names the invariant subspace `LinearMap.eqLocus f 1`. It is the same
submodule as `ker(I − f)`. -/

theorem mem_eqLocus_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] E) (z : E) :
    z ∈ f.eqLocus (1 : E →L[ℝ] E) ↔ f z = z :=
  Iff.rfl

/-- The invariant subspace `ker(I − f)`, in Mathlib's spelling. -/
theorem eqLocus_eq_ker_sub_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] E) :
    f.eqLocus (1 : E →L[ℝ] E) = LinearMap.ker ((1 : E →ₗ[ℝ] E) - (f : E →ₗ[ℝ] E)) := by
  ext z
  simp only [LinearMap.mem_eqLocus, LinearMap.mem_ker, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, sub_eq_zero]
  exact eq_comm

/-! ## 3. The equilibrium theorem

Note what is *not* assumed: no contraction, no Lipschitz constant `< 1`, no compact set of initial
states. Orthogonality is enough. -/

/-- **Compatibility-not-contraction, operator form.** For an orthogonal `U`, the time
averages `(1/T) ∑_{t<T} Uᵗ z₀` converge to the orthogonal projection of `z₀` onto the
invariant subspace `ker(I − U)`.

Existence, invariance and the closest-point property are all read off the statement:
the limit exists (`Tendsto`), it lies in `eqLocus U 1 = ker(I − U)` (it is a value of
`orthogonalProjection` onto that submodule), and orthogonal projection onto a complete
subspace *is* the closest-point map. -/
theorem tendsto_birkhoffAverage_orthogonalProjection
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ SpectralArithmetic.Stiefel.Stiefel n n)
    (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (birkhoffAverage ℝ (toCLM hU) id · z) atTop
      (𝓝 <| ((toCLM hU).eqLocus (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).orthogonalProjectionOnto z) :=
  ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (toCLM hU)
    (norm_toCLM_le_one hU) z

/-! ## 4. The DEQ block instance — `IsDEQRoot` is inhabited

`DEQBlock.composedRotation` is orthogonal (`composedRotation_mem_orthogonal`, `CayleyTransform.lean`), so
§3 applies to every block. The time average of any initial state is a root, so `IsDEQRoot` is not a
vacuous predicate; it is reached by *averaging*, not by iterating. -/

/-- The forward map of a DEQ block as a continuous linear operator. -/
noncomputable def DEQBlock.toCLM (B : DEQBlock n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  SpectralArithmetic.Cayley.toCLM (composedRotation_mem_orthogonal B)

theorem DEQBlock.norm_toCLM_le_one (B : DEQBlock n) : ‖B.toCLM‖ ≤ 1 :=
  SpectralArithmetic.Cayley.norm_toCLM_le_one _

/-- **The DEQ equilibrium exists.** For every DEQ block and every initial state, the time
averages of the orthogonal forward map converge. -/
theorem DEQBlock.tendsto_timeAverage (B : DEQBlock n) (z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (birkhoffAverage ℝ B.toCLM id · z) atTop
      (𝓝 <| (B.toCLM.eqLocus (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).orthogonalProjectionOnto z) :=
  tendsto_birkhoffAverage_orthogonalProjection _ z

/-- `IsDEQRoot` is exactly membership in the invariant subspace, transported along
`ofLp`. This is the bridge between `CayleyTransform`'s `Fin n → ℝ` phrasing and the
`EuclideanSpace` phrasing the ergodic theorem works in. -/
theorem isDEQRoot_iff_mem_eqLocus (B : DEQBlock n) (z : EuclideanSpace ℝ (Fin n)) :
    IsDEQRoot B (ofLp z) ↔ z ∈ B.toCLM.eqLocus (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro h
    exact ofLp_injective 2 h
  · intro h
    exact congrArg ofLp h

/-- The time-averaged limit of any initial state is a DEQ root.

`IsDEQRoot` is therefore inhabited for every block, with no contraction hypothesis
anywhere — the equilibrium is *projected onto*, not *converged to*. -/
theorem DEQBlock.isDEQRoot_orthogonalProjection
    (B : DEQBlock n) (z : EuclideanSpace ℝ (Fin n)) :
    IsDEQRoot B (ofLp ((B.toCLM.eqLocus (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).orthogonalProjectionOnto z :
      EuclideanSpace ℝ (Fin n))) :=
  (isDEQRoot_iff_mem_eqLocus B _).mpr
    ((B.toCLM.eqLocus (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).orthogonalProjectionOnto z).2

end SpectralArithmetic.Cayley
