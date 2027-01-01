import PrescribedPaths.K3.Endgame

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Main. Imports, proofs and module boundaries
have been adjusted for this version of Mathlib.

MIT License

Copyright (c) 2026 David Torcivia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace WrittenOnTheWallII.GraphConjecture199
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

-- thm:main, k3hand/sec0_intro.tex:4–6.
theorem conjecture199_connectivity_three [Nontrivial V] (G : SimpleGraph V) (hc : G.Connected)
    (hk : vertexConnectivity G = 3) (ht : largestInducedTreeSize G ≤ 5) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  exact K3.traceability hc hk ht

-- The original conjecture's subtraction hypothesis, restricted to kappa = 3.
theorem conjecture199_restricted [Nontrivial V] (G : SimpleGraph V) (hc : G.Connected)
    (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply conjecture199_connectivity_three G hc hk
  omega
end WrittenOnTheWallII.GraphConjecture199
