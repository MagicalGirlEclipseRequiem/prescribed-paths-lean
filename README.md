# Prescribed paths in graphs with small induced trees

[**Read the paper (PDF)**](paper/prescribed-paths.pdf) · [Text version](paper/note.md) · [中文导读](README.zh-CN.md) · [Lean statements](PrescribedPaths.lean) · [Audit](Audit.lean)

**MagicalGirlEclipseRequiem** · January 2027 · Research note with Lean 4 proofs

Can a single simple path visit a specified set of vertices even when the rest of the graph has a large independent set? Here is a sufficient condition, together with a way to shrink the set of vertices that must be visited.

## Results

Let $G$ be a finite connected simple graph on at least two vertices. Suppose $k$ is a positive integer, the vertex connectivity is at least $k$, and every induced tree has at most $k+2$ vertices. Write $\alpha(M)=\alpha(G[M])$. A path covering $M$ may include additional vertices.

* **Prescribed vertices.** If $\alpha(M)\le k+3$, some simple path covers $M$.
* **Reduction.** Let $C(M)$ be the union of the independent subsets of $M$ of size at least $k+4$. A path covers $M$ if and only if a possibly different path covers $C(M)$, in the sense of existence.
* **Spanning path.** If $\alpha(G)\le k+4$, then $G$ has a Hamiltonian path. This uses a separate proof.

These are partial results on [Written on the Wall II, Conjecture 199](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture199/). The case of unbounded independence in the spanning problem remains outside the claims of this work.

## An example in 40 vertices

![Four groups of a clique and four independent triples](paper/groups.svg)

Consider a clique partitioned into four groups of seven. Give each group three additional vertices adjacent only to the seven in that group. The 12 added vertices form an independent set. The connectivity is seven and every induced tree has at most eight vertices. The reduction keeps exactly the 12 added vertices, even though they have no edges between them. The path can travel through the clique. See §7 or run [the example](examples/groups.py).

## Reproduce the proofs

Install [Lean via elan](https://lean-lang.org/install/), Git and Python 3.10 or newer. From the repository root, run

~~~sh
lake exe cache get
python verify.py
~~~

The first command fetches the Mathlib cache. The script builds the entry module from the pinned project, checks the audit, and runs four illustrative graph instances. The examples use only the Python standard library. To check just the formal results, run

~~~sh
lake build PrescribedPaths
lake env lean Audit.lean
~~~

The project pins Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The first build may take time. The five public theorems use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The [audit](Audit.lean) also restates the two main claims in terms of the graph, the cut condition and the path itself.

| Paper | Declaration under `PrescribedPaths` | Main proof location |
|---|---|---|
| Theorem 1 | `prescribed` | [FanFreeze](PrescribedPaths/FanFreeze.lean#L938) |
| Theorem 2 | `spanning` | [TwinFinish](PrescribedPaths/TwinFinish.lean#L1354) |
| Lemma 3 | `obstruction` | [FanFreeze](PrescribedPaths/FanFreeze.lean#L912) |
| Proposition 4 | `core_iff` | [Entry module](PrescribedPaths.lean) |
| Corollary 5 | `large_sets` | [FanFreeze](PrescribedPaths/FanFreeze.lean#L954) |

## Scope and credit

This independent project was developed with substantial AI assistance from OpenAI Codex, including mathematical exploration, formal proofs, writing and code. The note provides a proof guide. The complete formal arguments are in the Lean sources. This release does not claim priority, peer review, or a verdict on the full conjecture from the Open Conjecture Platform.

See [sources, dependencies and licenses](NOTICE.md) and [citation metadata](CITATION.cff). The PDF can be regenerated from the Markdown source with Python, ReportLab and Matplotlib by running `python paper/render.py`.
