import PrescribedPaths.K3.CoverCounting

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Imported. Imports, proofs and module boundaries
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
/- Cover and separation results from the main paper (../../paper/).
The cover proof uses TutteTwoFactor and CoverCounting. No copied proofs. -/
namespace K3.Imported
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

-- paper/sec_cover.tex:132, proof of thm:pc. General kappa >= 3 is needed
-- to retain the full scope of thm:f-factor; the main proof uses the specialization below.
theorem path_cycles_cover (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) : Nonempty (Cover G) := by
  exact CoverProof.cover_exists G hc hk ht

theorem path_cycles_cover_three (hc : G.Connected) (hk : vertexConnectivity G = 3)
    (ht : largestInducedTreeSize G ≤ 5) : Nonempty (Cover G) := by
  apply path_cycles_cover G hc <;> omega

-- paper/sec_tools.tex:55, lem:tools-sep. The distance is specified by its minimum property.
theorem separation (hc : G.Connected) (S T : Finset V)
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T)
    (ell : ℕ) (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell)
    (hm : ∀ x ∈ S, ∀ y ∈ T, ell ≤ G.dist x y) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + ell - 1 ≤ largestInducedTreeSize G := by
  exact CoverProof.separation_bound G hc S T hs ht ha ell hd hm
end K3.Imported
