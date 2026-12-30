/-
# The Cayley transform and a deep-equilibrium recurrence

1. The scaled Cayley map `(αI − A)(αI + A)⁻¹`.
2. For skew `A` it is orthogonal (`cayley_mem_orthogonal`).
3. `DEQBlock`: a recurrence block with one scale `α`, shared by the whole fixed-point solve.
4. The fixed-point relation `f z = z`, stated as a `Prop`. It makes no claim about stability or attraction.
-/

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import SpectralArithmetic.Stiefel

namespace SpectralArithmetic.Cayley

open Matrix

variable {n : ℕ}

/-! ## 1. Skew-symmetric matrices -/

/-- `IsSkew A ↔ Aᵀ = -A`; equivalently `A ∈ 𝔬(n)`. -/
def IsSkew (A : Matrix (Fin n) (Fin n) ℝ) : Prop := Aᵀ = -A

theorem isSkew_neg {A : Matrix (Fin n) (Fin n) ℝ} (h : IsSkew A) :
    IsSkew (-A) := by
  unfold IsSkew at h ⊢
  rw [Matrix.transpose_neg, h]

/-! ## 2. The scaled Cayley map -/

/-- The scaled Cayley transform `(αI − A)(αI + A)⁻¹`. -/
noncomputable def cayley (α : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (α • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *
    (α • (1 : Matrix (Fin n) (Fin n) ℝ) + A)⁻¹

/-- **Cayley lemma.** If `A` is skew and `αI + A` is invertible, then
`cayley α A` lies on the Stiefel/orthogonal manifold. -/
theorem cayley_mem_orthogonal
    (α : ℝ) (_hα : α ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsSkew A)
    (hinv : IsUnit (α • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det) :
    cayley α A ∈ SpectralArithmetic.Stiefel.Stiefel n n := by
  -- Goal: (cayley α A)ᵀ * cayley α A = 1.
  -- Let M = αI − A, N = αI + A, so cayley = M * N⁻¹.
  -- Skew: Aᵀ = -A ⇒ Mᵀ = N and Nᵀ = M.
  -- Polynomial commute: N * M = M * N = α²·1 − A² (scalar α·1 is central).
  -- Therefore Mᵀ * M = N * M = M * N = Nᵀ * N, and
  --   (M * N⁻¹)ᵀ * (M * N⁻¹) = (N⁻¹)ᵀ * (Nᵀ * N) * N⁻¹
  --                          = ((N⁻¹)ᵀ * Nᵀ) * (N * N⁻¹)
  --                          = (N * N⁻¹)ᵀ * 1  = 1ᵀ * 1 = 1.
  unfold IsSkew at hA
  show (cayley α A)ᵀ * cayley α A = 1
  unfold cayley
  set M := α • (1 : Matrix (Fin n) (Fin n) ℝ) - A with hMdef
  set N := α • (1 : Matrix (Fin n) (Fin n) ℝ) + A with hNdef
  -- Skew (Aᵀ = -A) gives Mᵀ = N and Nᵀ = M.
  have hMt : Mᵀ = N := by
    rw [hMdef, hNdef, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, hA]; abel
  have hNt : Nᵀ = M := by
    rw [hMdef, hNdef, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hA]; abel
  -- Polynomial commutativity: M * N = N * M.
  -- Both products expand to α²·1 − A² because the α·A cross terms cancel
  -- (using `hscalar_comm` that α·1 commutes with A).
  have hcomm : M * N = N * M := by
    rw [hMdef, hNdef]
    simp only [sub_mul, mul_add, mul_sub, add_mul,
               Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
               smul_smul]
    abel
  -- N invertible (hypothesis); derive M invertible via M = Nᵀ.
  have hNinv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hinv
  have hMdet : IsUnit M.det := by
    rw [← hNt, Matrix.det_transpose]; exact hinv
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  -- Now assemble the orthogonality identity.
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hMt, hNt]
  -- Goal: M⁻¹ * N * (M * N⁻¹) = 1
  calc M⁻¹ * N * (M * N⁻¹)
      = M⁻¹ * (N * M) * N⁻¹ := by noncomm_ring
    _ = M⁻¹ * (M * N) * N⁻¹ := by rw [hcomm]
    _ = M⁻¹ * M * (N * N⁻¹) := by noncomm_ring
    _ = 1 * 1 := by rw [hMinv, hNinv]
    _ = 1 := Matrix.one_mul 1

/-! ## 3. The DEQ recurrence block — single shared scale -/

/-- A DEQ recurrence block. Carries one shared Cayley scale `α` plus a
*finite* sequence of skew generators that the internal sublayer
composition uses. The fixed-point equation is taken on the resulting
single map `forward`, not per sublayer. -/
structure DEQBlock (n : ℕ) where
  /-- Shared Cayley scale across the entire DEQ solve. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- Internal sublayer generators (skew-symmetric). -/
  generators : List (Matrix (Fin n) (Fin n) ℝ)
  skew : ∀ A ∈ generators, IsSkew A
  invertible :
    ∀ A ∈ generators,
      IsUnit (scale • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det

/-- The blocked composition `U_L ∘ ⋯ ∘ U_1` realized as a single
matrix. This is the map whose DEQ root we care about. -/
noncomputable def DEQBlock.composedRotation (B : DEQBlock n) :
    Matrix (Fin n) (Fin n) ℝ :=
  B.generators.foldr (fun A acc => cayley B.scale A * acc)
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The forward map `f : ℝⁿ → ℝⁿ` of the block, viewed as a function
on column vectors. -/
noncomputable def DEQBlock.forward
    (B : DEQBlock n) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, B.composedRotation i j * z j

/-! ## 4. The DEQ fixed-point relation — purely `f z = z`. -/

/-- The DEQ root: `f z = z`. No stability, no limit, no attractor. -/
def IsDEQRoot (B : DEQBlock n) (z : Fin n → ℝ) : Prop :=
  B.forward z = z

/-- `Stiefel n n` is closed under matrix product.
`(X*Y)ᵀ * (X*Y) = Yᵀ * Xᵀ * X * Y = Yᵀ * 1 * Y = Yᵀ * Y = 1`. -/
private theorem Stiefel_mul {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ SpectralArithmetic.Stiefel.Stiefel n n)
    (hY : Y ∈ SpectralArithmetic.Stiefel.Stiefel n n) :
    X * Y ∈ SpectralArithmetic.Stiefel.Stiefel n n := by
  simp only [SpectralArithmetic.Stiefel.mem_Stiefel_iff] at *
  rw [Matrix.transpose_mul]
  calc Yᵀ * Xᵀ * (X * Y)
      = Yᵀ * (Xᵀ * X) * Y := by noncomm_ring
    _ = Yᵀ * 1 * Y := by rw [hX]
    _ = Yᵀ * Y := by rw [Matrix.mul_one]
    _ = 1 := hY

/-- Helper: `foldr` of Cayley generators starting from `1` lies in `Stiefel n n`,
given pointwise skew + invertibility on the list. Generalizes the per-block
statement so we can induct on the list while keeping `α`, `h_skew`, `h_inv`
parameterized. -/
private theorem foldr_cayley_mem_Stiefel
    (α : ℝ) (hα : α ≠ 0)
    (l : List (Matrix (Fin n) (Fin n) ℝ))
    (h_skew : ∀ A ∈ l, IsSkew A)
    (h_inv : ∀ A ∈ l,
      IsUnit (α • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det) :
    l.foldr (fun A acc => cayley α A * acc) (1 : Matrix (Fin n) (Fin n) ℝ)
      ∈ SpectralArithmetic.Stiefel.Stiefel n n := by
  induction l with
  | nil =>
    simp only [List.foldr]
    exact SpectralArithmetic.Stiefel.one_mem_Stiefel n
  | cons a rest IH =>
    simp only [List.foldr]
    apply Stiefel_mul
    · exact cayley_mem_orthogonal α hα a
        (h_skew a List.mem_cons_self)
        (h_inv a List.mem_cons_self)
    · exact IH
        (fun A hA => h_skew A (List.mem_cons_of_mem _ hA))
        (fun A hA => h_inv A (List.mem_cons_of_mem _ hA))

/-- The composed rotation of a block sits in `O(n)`.
Induction on `B.generators` using `cayley_mem_orthogonal` plus closure of
`Stiefel n n` under product. -/
theorem composedRotation_mem_orthogonal (B : DEQBlock n) :
    B.composedRotation ∈ SpectralArithmetic.Stiefel.Stiefel n n :=
  foldr_cayley_mem_Stiefel B.scale B.scale_pos.ne'
    B.generators B.skew B.invertible

end SpectralArithmetic.Cayley
