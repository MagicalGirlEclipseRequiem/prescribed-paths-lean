# Acknowledgments and provenance

This repository accompanies *Prescribed paths in graphs with small induced trees* by **MagicalGirlEclipseRequiem**. The account is a public pseudonym. OpenAI Codex assisted with exploring the mathematics, producing and revising Lean proofs, checking examples, and drafting the paper and documentation.

## Scope

The theorem statements in [PrescribedPaths.lean](PrescribedPaths.lean) are the five claims checked by [Audit.lean](Audit.lean). The use of the original conjecture as a proposition in the background library permits reductions and comparisons. No proof of the unrestricted conjecture is supplied. This repository has no submission entry for that challenge. The paper is an independent research note and the code is a standalone Lean package. It does not represent a platform award, an official review or a journal publication.

## Reused material

- **David Torcivia**. [Connectivity-three sources](https://github.com/davidtorcivia/conjecture-199/tree/2f9153b34af4b06eaef4bc30156bd727307fbdb2/kappa3/lean), commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2. The adaptation in [K3](PrescribedPaths/K3) changes imports, proof steps and module boundaries for Lean 4.36.0 and adds interfaces to the path arguments. The relevant files include the original copyright and MIT notice. See [upstream license](LICENSE-TORCIVIA). Its reference to the upstream paper concerns Torcivia's paper.
- **The Formal Conjectures Authors**. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The adapted [K3/Invariants.lean](PrescribedPaths/K3/Invariants.lean) retains the authors' Apache 2.0 notice. The [formal statement of Conjecture 199](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean) informed the choice of conventions.
- **Goldbach Proofs contributors**. Two supporting modules from [the open project](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f8a7656cc9b8768788870cdb28c32d82d1734cd5/lean/Conjectures/WrittenOnTheWall) are included under [Support](PrescribedPaths/Support). These are [LeafBoundTraceability by Bidaya0](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ef1f4afdfa1daa886d1b14ed2c48e6c98cbef7d0) and [RadiusInducedTreeOrder by STARDUSTLC666](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d6b5952941ddcca5212c514bbd07f807296c6d67). The module paths were changed for this package. See the [Apache 2.0 license](LICENSE-APACHE). The latter file also credits Gebendorfer and work by marcusbuffett and alueke20.
- The Lean library for the partial results was developed against that project's conventions. This edition changes import paths, supplies a standalone Lake project and exposes a separate theorem and audit interface. The additional source files respect the attribution and license notices embedded in the adapted material.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies are fetched by Lake. The dependency revisions are fixed in lake-manifest.json.

## Mathematical references

See the [paper](paper/note.md) for the statements, bibliography and comparison with Fournier's theorem. We acknowledge the rotation arguments of [jakobschw17](https://github.com/jakobschw17/wowii-199-split/blob/main/ROTATIONS.md) and [n1ghtr1der365](https://github.com/n1ghtr1der365/wowii-199/blob/main/PROOFS.md). The successor matching idea in [FanRoutes](PrescribedPaths/FanRoutes.lean) is informed by [OpenAI's path-packing work](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/ListHadwiger/PathPacking.lean).

Related preprints treat different subfamilies. These include [Pin-Chen Ye on graphs with no induced pair of disjoint edges](https://hexagonmath.org/pdf/2612.08362v1) and [Alexander Richard Towell on pentagon colorings](https://aixiv.online/abs/2612.07762). No priority or exhaustiveness claim is made.
