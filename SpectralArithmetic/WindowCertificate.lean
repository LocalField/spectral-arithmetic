import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Rational interval arithmetic for certificates

`QInterval` is a closed interval with rational endpoints. A certificate holds `QInterval`s and no real numbers;
`contains` is the only link to `ℝ`, used in the soundness lemma of each check.

- Every operation comes with a proof that it respects `contains` (soundness of interval arithmetic).
- Every condition on the data is a comparison of rationals, hence decidable.
- An enclosure may be coarse (four-corner `mul`), but never wrong.
-/

namespace SpectralArithmetic.Window

/-- Closed rational interval — the only number type certificates carry. -/
structure QInterval where
  lo : ℚ
  hi : ℚ
  hle : lo ≤ hi

namespace QInterval

/-- Real-side semantics: `x` is enclosed by `I`. The single ℚ → ℝ bridge. -/
def contains (I : QInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Point interval. -/
def pure (q : ℚ) : QInterval := ⟨q, q, le_refl q⟩

theorem pure_contains (q : ℚ) : (pure q).contains (q : ℝ) := by
  simp only [contains, pure]
  exact ⟨le_refl _, le_refl _⟩

/-- Widen an interval on both sides by a nonnegative slack (tail budgets, defects). -/
def pad (I : QInterval) (s : ℚ) (hs : 0 ≤ s) : QInterval :=
  ⟨I.lo - s, I.hi + s, by linarith [I.hle]⟩

theorem pad_contains {I : QInterval} {x : ℝ} (h : I.contains x) (s : ℚ) (hs : 0 ≤ s) :
    (I.pad s hs).contains x := by
  have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  simp only [contains, pad] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- Anything within `s` of an enclosed point is enclosed by the padded interval. -/
theorem pad_contains_of_dist {I : QInterval} {x y : ℝ} (h : I.contains x)
    {s : ℚ} (hs : 0 ≤ s) (hd : |y - x| ≤ (s : ℝ)) :
    (I.pad s hs).contains y := by
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  simp only [contains, pad] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- Interval addition. -/
def add (I J : QInterval) : QInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.hle J.hle⟩

theorem add_contains {I J : QInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) : (I.add J).contains (x + y) := by
  simp only [contains, add] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- Interval negation. -/
def neg (I : QInterval) : QInterval :=
  ⟨-I.hi, -I.lo, neg_le_neg I.hle⟩

theorem neg_contains {I : QInterval} {x : ℝ} (hx : I.contains x) :
    I.neg.contains (-x) := by
  simp only [contains, neg] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

/-- Interval subtraction. -/
def sub (I J : QInterval) : QInterval := I.add J.neg

theorem sub_contains {I J : QInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) : (I.sub J).contains (x - y) := by
  have := add_contains hx (neg_contains hy)
  simpa [sub, sub_eq_add_neg] using this

/-! ### Multiplication — four-corner enclosure

The two directional lemmas are proven over ℝ once (sign case bash); the interval operation
then inherits soundness through the casts. -/

private theorem corners_le_mul {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x * y := by
  rcases le_total 0 x with hx0 | hx0
  · rcases le_total 0 c with hc0 | hc0
    · calc min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*c :=
            (min_le_left _ _).trans (min_le_left _ _)
        _ ≤ x*c := mul_le_mul_of_nonneg_right hx1 hc0
        _ ≤ x*y := mul_le_mul_of_nonneg_left hy1 hx0
    · calc min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*c :=
            (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ x*c := mul_le_mul_of_nonpos_right hx2 hc0
        _ ≤ x*y := mul_le_mul_of_nonneg_left hy1 hx0
  · rcases le_total 0 d with hd0 | hd0
    · calc min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ a*d :=
            (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ x*d := mul_le_mul_of_nonneg_right hx1 hd0
        _ ≤ x*y := mul_le_mul_of_nonpos_left hy2 hx0
    · calc min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ b*d :=
            (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ x*d := mul_le_mul_of_nonpos_right hx2 hd0
        _ ≤ x*y := mul_le_mul_of_nonpos_left hy2 hx0

private theorem mul_le_corners {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  rcases le_total 0 x with hx0 | hx0
  · rcases le_total 0 d with hd0 | hd0
    · calc x*y ≤ x*d := mul_le_mul_of_nonneg_left hy2 hx0
        _ ≤ b*d := mul_le_mul_of_nonneg_right hx2 hd0
        _ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
            (le_max_right _ _).trans (le_max_right _ _)
    · calc x*y ≤ x*d := mul_le_mul_of_nonneg_left hy2 hx0
        _ ≤ a*d := mul_le_mul_of_nonpos_right hx1 hd0
        _ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
            (le_max_right _ _).trans (le_max_left _ _)
  · rcases le_total 0 c with hc0 | hc0
    · calc x*y ≤ x*c := mul_le_mul_of_nonpos_left hy1 hx0
        _ ≤ b*c := mul_le_mul_of_nonneg_right hx2 hc0
        _ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
            (le_max_left _ _).trans (le_max_right _ _)
    · calc x*y ≤ x*c := mul_le_mul_of_nonpos_left hy1 hx0
        _ ≤ a*c := mul_le_mul_of_nonpos_right hx1 hc0
        _ ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) :=
            (le_max_left _ _).trans (le_max_left _ _)

/-- Interval multiplication (four corners; coarse but sound). -/
def mul (I J : QInterval) : QInterval where
  lo := min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
  hi := max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))
  hle := le_trans ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _))

theorem mul_contains {I J : QInterval} {x y : ℝ}
    (hx : I.contains x) (hy : J.contains y) : (I.mul J).contains (x * y) := by
  simp only [contains, mul] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨?_, ?_⟩
  · push_cast
    exact corners_le_mul hx1 hx2 hy1 hy2
  · push_cast
    exact mul_le_corners hx1 hx2 hy1 hy2

/-- Interval natural power (iterated `mul`). -/
def pow (I : QInterval) : ℕ → QInterval
  | 0 => pure 1
  | n + 1 => (I.pow n).mul I

theorem pow_contains {I : QInterval} {x : ℝ} (hx : I.contains x) :
    ∀ n : ℕ, (I.pow n).contains (x ^ n)
  | 0 => by
      have h := pure_contains 1
      simpa [pow, _root_.pow_zero] using h
  | n + 1 => by
      have h := mul_contains (pow_contains hx n) hx
      simpa [pow, _root_.pow_succ] using h

end QInterval

end SpectralArithmetic.Window
