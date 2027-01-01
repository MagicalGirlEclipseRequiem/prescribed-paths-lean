# Prescribed paths in graphs with small induced trees

**MagicalGirlEclipseRequiem** · January 2027 · Version 1.0.0

*Research note with a Lean 4 formalization*

## 1. Two path theorems

**Abstract.** Let G be a finite k-connected simple graph, k ≥ 1. Suppose every induced tree has at most k + 2 vertices. A simple path can visit any prescribed vertex set M of independence number at most k + 3. More generally, one may discard from M all vertices outside its independent sets of size at least k + 4 without changing whether such a path exists. A separate argument gives a spanning path when the whole graph has independence number at most k + 4. We give the reductions, an example and a guide to the machine-checked proofs.

**Setting.** All graphs are finite, undirected and simple, with at least two vertices. Write κ(G) for vertex connectivity, taking κ(G) = |V| − 1 for a complete graph. Write τ(G) for the largest order of an induced tree and α(M) for the independence number of G[M]. A path covers M if it visits every vertex of M. It may use vertices outside M, may have length zero and need not be induced. Throughout we assume

> 1 ≤ k ≤ κ(G)      and      τ(G) ≤ k + 2.     (1)

**Theorem 1 · Prescribed vertices.** Under (1), if α(M) ≤ k + 3, then some simple path in G covers M. There is no independent-set bound on the rest of G.

**Theorem 2 · Spanning path.** Under (1), if α(V) ≤ k + 4, then G has a Hamiltonian path.

Conjecture 199 of Written on the Wall II [1] asks for the conclusion of Theorem 2 with k = κ(G) and no independence hypothesis. Taking M = V in Theorem 1 gives only k + 3. The extra unit in Theorem 2 comes from using all vertices on a longest path. Neither result settles the unrestricted conjecture.

**Comparison.** Fournier’s cyclability theorem [2] gives a path through M for α(M) ≤ k + 1 without the tree bound. Add one universal vertex. The resulting graph is (k + 1)-connected, so M lies on a cycle. Delete the new vertex if present, or break an edge of the cycle otherwise. Theorem 1 uses the tree bound to allow two additional units of independence.

## 2. Which vertices must be prescribed?

Let P(M) mean that G contains a simple path covering M. Under (1), define C(M) to be the union of all independent subsets of M with at least k + 4 vertices. The empty union is empty. The following local obstruction controls the reduction.

**Lemma 3 · A witness through the missing vertex.** Suppose k ≥ 4, P(M) fails and P(M ∖ {u}) holds. There is an independent set J contained in M with u in J and |J| ≥ k + 4.

The requirement that J contain u is important. A large independent set somewhere else in M would not suffice. Sections 3–5 describe the proof of Lemma 3. The formal proof is in FanFreeze.lean, theorem terminal_four.

**Proposition 4 · Reduction.** For every M under (1), we have

> P(M)    ⇔    P(C(M)).     (2)

**Proof.** The forward implication is restriction of the requirement. Suppose the reverse fails. Among the subsets of M that contain C(M) and cannot be covered, choose an inclusion-minimal set B. Since C(M) can be covered, choose u in B ∖ C(M). Minimality gives P(B ∖ {u}). For k ≥ 4, Lemma 3 gives an independent subset of B of size at least k + 4 containing u. It is also a subset of M, so u belongs to C(M), a contradiction. For k ≤ 3 the small-connectivity theorem already gives a spanning path [3]. This proves (2).

**Proof of Theorem 1.** The assumption α(M) ≤ k + 3 makes C(M) empty. Any one vertex covers the empty set. Apply (2).

**Corollary 5.** If N contains every independent set of G of size at least k + 4, then G is traceable if and only if one path covers N. Indeed, C(V) is contained in N and a path covering N covers C(V). Apply (2) with M = V. The reverse implication follows from the definition of a spanning path.

This argument permits the path to change at every step. It makes no claim about inserting each new vertex into a previously selected path while preserving its edges. Nor does it prescribe a visiting order.

## 3. From a missed vertex to marked paths

We describe the main steps of the formal proof of Lemma 3. Named lemmas identify the exact path exchanges and counting arguments in the accompanying Lean sources. We use a root for an attachment vertex on a path and a mark for a prescribed vertex that is not a root.

**The reserved component.** Take a path covering M ∖ {u} whose vertex set is inclusion-maximal among such paths. It misses u. Let R be the component of its complement containing u. Every external neighbor of R lies on the path, and neither endpoint can meet R.

Take a fan from u to the path with k distinct ends and interiors in R. The fan exists by connectivity. Indeed, if the path had fewer than k vertices, deleting all but one endpoint would still leave a connection from that endpoint to u disjoint from the rest of the path. Shorten a fan arm to an edge whenever its endpoint sees u, and add all other direct contacts of u on the path. Write S for the resulting root set, q = |S| ≥ k and A = M ∖ ({u} ∪ S). No point of A sees u. If Lemma 3 were false, then

> α(A) ≤ k + 2.     (3)

**Changing the covering path.** Work in G − R with any simple path covering S ∪ A. Its endpoints cannot see R, since an extension through R to u would cover M. Add a temporary universal vertex z outside G to join the endpoints. There is no path covering S ∪ A ∪ {z} in this augmented graph with both ends in S ∪ {z}. Two root ends could be joined through u using their fan arms, after which deleting z gives the forbidden path in G. With one end z, delete z and extend the other end through its arm.

**Independent representatives.** Cut the augmented cycle at the roots and z. Each open interval must contain a mark, since an empty interval could be skipped to give a forbidden path. Choose the last mark in each interval in a common orientation. If two chosen marks were adjacent, cut the two unmarked tails up to their next roots or z and join the marks. The remaining path again has forbidden ends. We obtain q + 1 independent marks.

The formal interfaces are blocked in FanMarked.lean and the marked path lemmas in AllTargets.lean. The temporary universal vertex is used only for path exchanges. The induced-tree and connectivity assumptions are always applied in G.

## 4. A count over rotations

A crossing occurs when the initial vertex sees a nonroot strictly after the first root. Suppose first that no covering path has a crossing in either orientation. Enlarge the q + 1 intervals into disjoint connected regions outside R ∪ S. Assign unused vertices in the relevant components so that neighbors outside these regions can only lie among the roots or in R. A region is active if it can be brought to the front by the allowed rotations and reversals.

**Endpoint control.** For an active region D and its current exit root g, an admissible start in D can visit all marks of D within D and then reach g. Keeping the suffix at g gives an actual covering path. Such a start cannot meet R or another region. An edge to another region could be continued there up to the first encounter with the suffix, exposing a crossing after reversing the added segment.

Call D exceptional if it contains two nonadjacent marks neither of which sees any other region. Replacing the original representative in each exceptional region by its pair gives q + 1 plus the number of exceptions independent marks. By (3) there is at most one exception. In a nonexceptional active region the admissible marked starts therefore form a clique.

**Local boundary lemma.** When the admissible marked starts form a clique, a nonempty set of admissible starts has at most one external neighbor inside D ∪ {g}. This is marked_boundary in LocalFan.lean. The proof isolates the initial clique of attainable marks on a route. For a clique of required vertices one may route through a temporary vertex adjacent to the clique and then expand the clique in place. A first separating vertex toward g, or a two-arm fan in its absence, supplies the desired set. In G the set has at least k external neighbors, because u lies outside its closed neighborhood. At least k − 1 of them are roots other than g.

**The table.** Charge a pair (root, region) once if the root touches a feasible start of that region in some reachable order, or if they were consecutive in the original order. Any consecutive pair without such a contact remains consecutive, since a rotation changing that link exposes a contact. The table counts possible contacts, without requiring all witness paths to coexist.

If every region is active, a nonexceptional column costs at least k, and the possible exception costs at least one. Each root row costs at most k. The lower bound kq + 1 exceeds the upper bound kq. The row argument and the case of inactive regions continue on the next page.

## 5. The two counting contradictions

**Row capacity.** Choose one contacting start from each region supplying an actual contact to a root s. These starts are mutually nonadjacent and miss R. With one neighbor of s in R they form leaves of an induced star, allowing at most k contacts. If a row with a contact also has a consecutive pair lacking a contact, the missing region can occur only on the far side of s. Otherwise rotation at s exposes a start in that region adjacent to s. The missing region, when active, has both a neighbor and a nonneighbor of s. A shortest route to a nonneighbor within that region adds at least two vertices to s. This leaves room for at most k − 1 actual contacts and one missing pair. With no contact, only the two original incidences can be charged.

**An inactive region.** At least one possible first region is nonexceptional, since the two original ends are distinct. From such a start one cannot contact the root immediately following an inactive region. Rotation there would activate it. The k − 1 available contacts beyond the first root therefore force q ≥ k + 1. The independent representatives and (3) force equality and exclude all exceptions. All contacts except the first root and the barred root are now forced.

Avoid the first and last roots and the two flanking the inactive region. There are at most four exclusions and q ≥ 5. Rotations from both orientations expose each other region with a first root different from the selected root. The flanking links stay fixed. Hence k + 1 regions supply leaves at the selected root, violating the row bound. See Table.forced, expose_free and idle_free in FanOrbit.lean.

**A shortest crossing.** The free-end contradiction gives a crossing. Write X for the initial segment before the first root f, a for its first vertex, and d for a later nonroot adjacent to a. Minimize the length of X over all covering paths admitting such a crossing. The marked interval argument with d promoted to a root gives q + 2 independent marks, so q = k. A second possible later contact could be promoted simultaneously, giving q + 3. The rotation justifying simultaneous promotion uses minimality of X. These are Cut.promote and Cut.unique_jump.

Remove X from the moving part of the path, hold f as its final root and add d to the roots. The remaining marks have independence number at most k + 1, because one can adjoin the first mark of X to any independent set of them. This is Cut.mark_bound. A crossing from the moving end would yield opposite crossings on one actual path after restoring X, again giving q + 3 independent marks. Cut.quiet establishes the needed isolation for this second count.

## 6. The fixed end and the spanning result

**Completing Lemma 3.** We now have k + 1 regions and k + 1 roots. The reserved set is R ∪ X. At f it supports a rooted induced tree with at least two other vertices. Indeed, f meets both connected parts. If either contains a nonneighbor, take a shortest path to one through that part. Otherwise u and a are nonadjacent neighbors of f, since the original endpoint a misses R.

The k + 1 independent representatives and the reduced bound k + 1 leave no exceptional region. In the all-active case the fixed final root has only one side, so a genuine contact there leaves no missing incidence. Its row has capacity at most k − 1 by the preceding rooted tree. Without any genuine contact the row has at most one incidence. The table with k + 1 columns would therefore give

> k(k + 1) ≤ k(k + 1) − 1.

In the inactive case the forced contacts expose all k other regions. If the inactive region is not last, each can contact the final root. If it is last, both adjacent links persist and each other region can contact the penultimate root. That root supports a branch of at least two vertices through the inactive region and the final reserve. In either case the k leaves exceed the available capacity. This is the fixed-end argument of Table.idle_fixed. Applying Table.impossible to the order constructed in Cut.fixed_impossible contradicts (3). Adding u to the resulting independent marks proves Lemma 3.

**The distinct spanning argument.** For clarity, we give the formal reduction for Theorem 2. Suppose that α(V) ≤ k + 4 and there is no spanning path. The small-connectivity cases force k ≥ 4. Choose a longest path through a fixed vertex and a component R missed by it. Write S for the external neighborhood of R and Y for the remaining vertices outside R ∪ S.

The lemma Configuration.five_above in TwinFinish.lean shows that such a configuration has an independent set of size at least k + 5. Its proof first uses one_at_four to force exactly k attachment vertices and a single later contact for the first segment. It then holds that segment fixed and analyzes a crossing from the other end. Simultaneous accounting for the two fixed segments, on a common path, yields 2k ≤ k + 3, impossible for k ≥ 4. The formal argument appears in StrikeCount.lean and TwinFinish.lean.

The resulting independent set contradicts α(V) ≤ k + 4. This use of a longest path is specific to the spanning case. We do not claim that α(M) ≤ k + 4 suffices for arbitrary prescribed sets.

## 7. A family where the reduction removes most vertices

The next example separates the reduction in (2) from simply checking the two independence bounds. It also illustrates why paths through a prescribed set may use other vertices. This section is an elementary construction, separate from the Lean proofs.

Fix an integer p ≥ 4 and put k = 3p − 5. Start with a clique U partitioned into p groups U₁, …, Uₚ of size at least k, at least one of size exactly k. Add p disjoint triples X₁, …, Xₚ whose union X is independent. Each point in Xᵢ is adjacent precisely to the vertices in Uᵢ.

![An example with four groups.](groups.svg)

**Connectivity and trees.** After deleting fewer than k vertices, the remaining clique is nonempty and every remaining point of X has a neighbor in it. Removing a group of size k isolates its three points. Thus κ(G) = k. An induced tree uses at most two clique vertices because three form a triangle. With at least one clique vertex, it can use at most six independent points. With none, it has one vertex. Consequently τ(G) ≤ 8 ≤ k + 2.

**The reduced set.** The set X has 3p = k + 5 vertices. An independent set containing a clique vertex must omit the three points of its group and cannot contain another clique vertex. Its size is at most 1 + 3p − 3 = k + 3. Thus α(V) = k + 5 and C(V) = X. At fixed p, enlarging one group while keeping another of size k makes the fraction |C(V)| / |V| arbitrarily small.

**A path certificate.** In each group alternate four distinct clique vertices with its three independent points, beginning and ending in the clique. Link consecutive groups by clique edges. This path covers X, so Corollary 5 gives a spanning path. One can also insert all unused clique vertices at the end. For p = 4 and four groups of size seven, the reduction asks for 12 vertices out of 40. The graph induced by these 12 vertices has no edges.

## 8. Proof artifacts and sources

**Verification.** The companion repository pins Lean 4.36.0 and Mathlib. The logical proofs are the Lean terms. This note explains the main reductions and the mechanism of the counting lemmas. It omits the index calculations for the rotations and the full branching argument for Theorem 2.

The entry file PrescribedPaths.lean states five results in the namespace PrescribedPaths. The definitions of cuts, induced trees, independence and traceability are in Reduction.lean. Passes in AllTargets.lean uses the injective vertex sequence Line in Support/LeafBoundTraceability.lean.

- **prescribed** — Theorem 1, via Fan.passes_three.
- **spanning** — Theorem 2, via trace_of_stability_four.
- **obstruction** — Lemma 3, via Fan.terminal_four.
- **core_iff** — Proposition 4, via Fan.extend_three and the small cases.
- **large_sets** — Corollary 5, via Fan.trace_iff_large_four.

Run `lake exe cache get`, `lake build PrescribedPaths` and `lake env lean Audit.lean`. The audit expands the two main statements and prints axiom dependencies for all five results. The reported sets use only propext, Classical.choice and Quot.sound.

**Sources.** The formalization incorporates an adaptation of David Torcivia’s connectivity-three proof, auxiliary results from Goldbach Proofs and ideas from previous work on rotations and disjoint paths [3–6]. The repository records source versions and licenses. This is an independent research note, without a claim of priority, peer review or acceptance by a challenge platform.

### References and proof sources

[1] E. DeLaViña. *Written on the Wall II. Conjectures of Graffiti.pc*, Conjecture 199. [Problem statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) · [Formal Conjectures](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture199/)

[2] I. Fournier. Thèse d’État, Université de Paris-Sud, 1985. As reported in R. J. Gould, *Advances on the Hamiltonian Problem*, [Theorem 27](https://www.math.emory.edu/~rg/advances.pdf#page=8).

[3] D. Torcivia. *Induced trees, connectivity and Hamiltonian paths*. [Preprint and connectivity-three Lean sources](https://github.com/davidtorcivia/conjecture-199).

[4] Goldbach Proofs contributors. [Open Conjecture Platform](https://github.com/CGandGameEngineLearner/goldbach-proofs). Auxiliary graph modules for problems 84 and 190.

[5] Jakob Schw and n1ghtr1der365. [Rotations in split graphs](https://github.com/jakobschw17/wowii-199-split/blob/main/ROTATIONS.md) and [overlap arguments](https://github.com/n1ghtr1der365/wowii-199/blob/main/PROOFS.md).

[6] OpenAI. *A linear list-coloring bound in terms of the Hadwiger number*. [Path packing](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/ListHadwiger/PathPacking.lean).
