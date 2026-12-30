# Provenance

I directed the research and design of the project with the help of various AI systems for drafting, design,
implementation, critique, and proof building, with Claude AI as the main assistant.

— Brody

The proofs are checked by the Lean kernel. `Audit.lean` checks the axioms of every declaration, and CI rebuilds everything
from the pinned toolchain and Mathlib.

## Source of the files

This repository was cut on 2026-12-30 from a private development repository, commit `77f7943`. The development history is
not included. The comments were rewritten for this release. The code is unchanged, apart from
the library's name (its namespace and imports) and one lemma that Mathlib renamed (`unitary.mem_iff`, now
`Unitary.mem_iff`).

`KMS/EpsKMS.lean` and eight files of `FiniteDim/` (`Gibbs`, `KMSCentralBlind`, `KMSDock`, `KleinEquality`,
`KleinInequality`, `MatrixLog`, `ModularFlow`, `Umegaki`) come from
[ccm-spectral-prover](https://github.com/LocalField/ccm-spectral-prover), commit `442918d`, where they were released first.

`SchanuelConjecture` in `Transcendence/ExpAlgClosedness.lean` follows the statement in
[openai/math](https://github.com/openai/math) (`ComparatorChallenges/Schanuel.lean`, Apache-2.0).

The sources of the mathematics are named at the top of each file.
