import SpectralArithmetic.FiniteDim.Gibbs
import SpectralArithmetic.KMS.EpsKMS

/-! # KMSDock — the constructed Gibbs state satisfies the window certificate exactly

`KMSWindow.IsEpsKMSOn` certifies an ε-defect **relative to a given twist**. For the Gibbs state the
twist *is* the modular endpoint by construction (`FiniteDim.modularConj`), and the defect is
**exactly zero on every window**. A bound at `ε = 0` on a window implies the bound at every `ε ≥ 0`
and on every subwindow.

The ε here is `0` by *proof*, not by vacuity: `IsEpsKMSOn` is a bound on a norm, so `ε = 0` is the
strongest possible reading, and `Gibbs.gibbs_trace_kms` is what discharges it.
-/

namespace SpectralArithmetic.FiniteDim

open Matrix SpectralArithmetic.HarmonicMaass

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The window certificate is satisfied exactly (`ε = 0`) by the constructed twist, on every
window.** `modularConj (gibbs hH β)` is the modular endpoint `σ_{−i}` of the state
`Tr(gibbs ·)`, and the KMS defect against it vanishes identically. -/
theorem gibbs_isEpsKMSOn_zero [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (W : Finset (Matrix n n ℂ)) :
    KMSWindow.IsEpsKMSOn (stateOf (gibbs hH β)) (modularConj (gibbs hH β)) W 0 := by
  intro a _ b _
  rw [gibbs_trace_kms hH β a b, sub_self, norm_zero]

/-- Every tolerance is met, for free. -/
theorem gibbs_isEpsKMSOn [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (W : Finset (Matrix n n ℂ)) {ε : ℝ} (hε : 0 ≤ ε) :
    KMSWindow.IsEpsKMSOn (stateOf (gibbs hH β)) (modularConj (gibbs hH β)) W ε :=
  (gibbs_isEpsKMSOn_zero hH β W).slack hε

end SpectralArithmetic.FiniteDim
