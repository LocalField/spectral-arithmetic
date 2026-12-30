# spectral-arithmetic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25782171.svg)](https://doi.org/10.5281/zenodo.25782171)

Worked Lean 4 files on top of Mathlib. The main topics are Salem numbers and Lehmer's polynomial, harmonic Maass forms,
entropy and thermal states in finite dimension, and exponential-algebraic closedness.

64 files, about 16,000 lines. Lean 4.35.0-rc3, Mathlib v4.35.0-rc3. No `sorry`, and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

Most of the mathematics is known. Each file says at the top what it proves, where that comes from, and what it leaves out.

## Salem numbers and Lehmer's polynomial

`Dynamical`, `Irreducibility`, `BandEdge`, `Dobrowolski`, `SalemPisotGap`, `ReciprocalPrimary`, `Lehmer*`

| result | Lean |
|---|---|
| Lehmer's polynomial is irreducible over ℤ, and Lehmer's number is a Salem number. | `lehmerPoly_irreducible`, `exists_isSalem` |
| Let q be a monic integer polynomial of degree g, and p(x) = x^g q(x + 1/x). If q is irreducible with a real root above 2, and p has the root pattern of a Salem polynomial, then p is irreducible. | `irreducible_poly_of_trace` |
| For every monic q of degree g, p has Mahler measure 1 if and only if every complex root of q is real and lies in [−2, 2]. | `mahlerMeasure_poly_of_trace_eq_one_iff` |
| Lehmer's polynomial is the characteristic polynomial of an explicit matrix in Sp(10, ℤ), and of a Coxeter element of E₁₀. | `lehmerMatrix_isSalemMonodromy`, `lehmerMatrix_charpoly`, `e10Coxeter_charpoly` |
| Dobrowolski's constraint: for an integer d × d matrix M and a prime p, p^d divides det χ(M), where χ is the characteristic polynomial of M^p. For Lehmer's matrix and p = 2 the determinant is ±2¹⁰. | `pow_card_dvd_det_aeval_charpoly_pow`, `lehmerMatrix_dobrowolski_tight` |
| Modulo 2, Lehmer's matrix acts on the 1024 quadratic refinements of the symplectic form (the spin structures of a genus-5 surface). It fixes exactly one, which is even, and moves the others in 33 cycles of length 31. | `exists_unique_fixed`, `arf_of_fixed`, `lehmer_spin_cycleType` |
| The only integer orthogonal matrices that commute with Lehmer's matrix are ±1. | `lehmerMatrix_orthogonal_centralizer` |

The McKee–Smyth theorem on integer symmetric matrices and Lehmer's problem are stated in `BandEdge` and not proved.

## Harmonic Maass forms

`HarmonicMaass/`

| result | Lean |
|---|---|
| The weight-k hyperbolic Laplacian is −ξ_{2−k} ∘ ξ_k on C² functions. | `laplacianViaXi_eq_hyperbolicLaplacian` |
| The completed Eisenstein series E₂* is a harmonic Maass form with shadow 3/π. | `E2StarHMF`, `E2StarHMF_shadow_eq` |
| The shadow of a harmonic Maass form satisfies the Cauchy–Riemann equation ∂̄ = 0. If the form is real-differentiable, its shadow is modular of weight 2 − k. | `HarmonicMaassForm.wirtinger_dbar_shadow`, `HarmonicMaassForm.shadowH_slash` |
| For coefficients of polynomial growth, the non-holomorphic part of a mock modular form converges, and its shadow is computed term by term. | `summable_mockNonholo`, `xi_mockNonholoℂ_unconditional` |
| For the same series, an explicit number of terms that is enough for a given error. | `local_computability` |
| The partition function of the Bost–Connes system converges if and only if β > 1, and exactly then its Gibbs weights can be normalised. On the diagonal algebra the Gibbs state gives μₙμₙ* the value n^(−β). | `bc_partition_summable_iff`, `exists_bcGibbs_iff`, `bcState_rangeProj` |

## Entropy and thermal states

`FiniteDim/`, `Analysis/`, `Dequantization`

| result | Lean |
|---|---|
| Golden–Thompson: Tr e^(H+K) ≤ Tr e^H e^K for Hermitian matrices. | `golden_thompson` |
| Klein's inequality S(ρ‖σ) ≥ 0 for positive definite density matrices, with equality only for ρ = σ. Among them the Gibbs state is the only minimizer of the free energy. | `umegaki_nonneg`, `umegaki_eq_zero_iff`, `freeEnergy_eq_iff_gibbs` |
| Araki's relative entropy equals Umegaki's in finite dimension, and it is additive over tensor products. | `araki_eq_umegaki`, `logRelModular_eq_operator_log`, `umegaki_kronecker` |
| The Gibbs state is the only KMS state of the Hamiltonian flow on a full matrix block. Its modular flow is the Hamiltonian flow with time multiplied by β. | `kms_hamFlow_iff_eq_gibbs`, `modularFlow_gibbs_eq_hamFlow_all` |
| Entropic uncertainty for a unitary matrix. For the discrete Fourier transform on ℤ/N the minimum is log N, and it is attained. | `entropic_uncertainty`, `isLeast_entropy_sum_dft` |
| The Hirschman–Beckner inequality on ℝ, for Schwartz functions, with the sharp Hausdorff–Young inequality as a hypothesis. | `entropic_uncertainty_real_of_sharpHY` |

## Exponential-algebraic closedness

`Transcendence/`

| result | Lean |
|---|---|
| Zilber's exponential-algebraic closedness and its strong form, for the complex exponential. Both are open, and are stated as propositions. | `EAC`, `SEAC` |
| The Zariski-dense form is equivalent to the existence of a single point. | `expAlgClosed_iff_pt` |
| Both statements fail for the exponential e^(Re z). | `not_expAlgClosedPt_realPartExp`, `not_strongExpAlgClosed_realPartExp` |

## Smaller topics

- **Adeles.** ℚ is dense in the finite adeles: `denseRange_algebraMap` in `AdelicLattice`.
- **Arakelov Riemann–Roch over ℚ**, in its theta-function form: `riemann_roch` in `ArakelovRR`.
- **Mason–Stothers.** The case of vanishing derivatives cannot be dropped in characteristic p: `frobenius_escape`.
- **Fixed-point equations** z = Jz + b: when they are well posed, how far a perturbation moves the solution, and how many
  iterations a given precision takes. `CayleyWellPosed`, `ResolventConditioning`, `CriticalFugacity`, `DEQEquilibrium`.
- **Certified numerics.** Rational interval arithmetic, enclosures of π, exp, log and γ, and a check that every matrix in
  an interval enclosure is positive semidefinite. `WindowCertificate`, `Enclosures`, `PSDWitness`.
- **Hecke families, Cayley transforms, block projections, names for condensed sets.** `Hecke`, `CayleyTransform`,
  `PseudoUnitaryCayley`, `ProbeCycle`, `Pyknotic`, `Stiefel`.

## Build

Install [elan](https://github.com/leanprover/elan). The Mathlib cache takes about 7 GB of disk.

```bash
lake exe cache get
lake build
lake env lean Audit.lean      # checks the axioms of every declaration
```

## Use

Add this to your `lakefile.toml`, with the same Lean version:

```toml
[[require]]
name = "SpectralArithmetic"
git = "https://github.com/LocalField/spectral-arithmetic"
rev = "main"
```

```lean
import SpectralArithmetic.Irreducibility

#check Irreducibility.exists_isSalem
-- ∃ lam, 1 < lam ∧ (Polynomial.aeval lam) lehmerPoly = 0 ∧ IsSalem lam
```

Nine files are also part of [ccm-spectral-prover](https://github.com/LocalField/ccm-spectral-prover): `KMS/EpsKMS` and, in
`FiniteDim/`, `Gibbs`, `KMSCentralBlind`, `KMSDock`, `KleinEquality`, `KleinInequality`, `MatrixLog`, `ModularFlow` and
`Umegaki`. Here their names begin with `SpectralArithmetic`, there with `Compatibility`.

## Provenance and license

[PROVENANCE.md](PROVENANCE.md) says how the files were made. The license is Apache-2.0.

To cite it: [CITATION.cff](CITATION.cff), DOI [10.5281/zenodo.25782171](https://doi.org/10.5281/zenodo.25782171) (all versions) or
[10.5281/zenodo.25782172](https://doi.org/10.5281/zenodo.25782172) (v0.1.0).
