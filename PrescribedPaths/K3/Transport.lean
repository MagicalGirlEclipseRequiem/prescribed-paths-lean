import PrescribedPaths.K3.Defs

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Transport. Imports, proofs and module boundaries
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
/- Relabeling for the pinned numerical invariants. -/
namespace K3.Transport
open SimpleGraph
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def induceIso (e : G ≃g H) (S : Set V) (T : Set W)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : G.induce S ≃g H.induce T where
  toEquiv := e.toEquiv.subtypeEquiv h
  map_rel_iff' := by intro a b; exact e.map_rel_iff

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem connected_iff (e : G ≃g H) : G.Connected ↔ H.Connected := e.connected_iff

omit [Fintype V] [Fintype W] in
theorem traceable_iff (e : G ≃g H) : Traceable G ↔ Traceable H := by
  constructor
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e a, e b, p.map e.toHom, hp.map e.bijective⟩
  · rintro ⟨a, b, p, hp⟩
    exact ⟨e.symm a, e.symm b, p.map e.symm.toHom, hp.map e.symm.bijective⟩

omit [Fintype V] [Fintype W] [DecidableEq V] in
private theorem tree_sizes_subset (e : G ≃g H) :
    {n | ∃ S : Finset V, S.card = n ∧ (G.induce (S : Set V)).IsTree} ⊆
    {n | ∃ T : Finset W, T.card = n ∧ (H.induce (T : Set W)).IsTree} := by
  rintro n ⟨S, rfl, hS⟩
  refine ⟨S.image e, Finset.card_image_of_injective S e.injective, ?_⟩
  exact (induceIso e (S : Set V) (↑(S.image e)) (by simp)).isTree_iff.mp hS

noncomputable def embeddingInduceIso (e : G ↪g H) (S : Finset V) :
    G.induce (S : Set V) ≃g H.induce (↑(S.image e) : Set W) where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨e x, Finset.mem_image.mpr ⟨x, x.property, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  map_rel_iff' := by intro a b; exact e.map_rel_iff

omit [Fintype V] [DecidableEq V] in
theorem largestInducedTreeSize_le (e : G ↪g H) :
    largestInducedTreeSize G ≤ largestInducedTreeSize H := by
  apply csSup_le'
  rintro n ⟨S, rfl, hS⟩
  have ht := (embeddingInduceIso e S).isTree_iff.mp hS
  have hb := card_le_largestInducedTreeSize ht
  simpa only [Finset.card_image_of_injective S e.injective] using hb

omit [Fintype V] [Fintype W] in
theorem largestInducedTreeSize_eq (e : G ≃g H) :
    largestInducedTreeSize G = largestInducedTreeSize H := by
  unfold largestInducedTreeSize
  congr 1
  exact Set.Subset.antisymm (tree_sizes_subset e) (tree_sizes_subset e.symm)

omit [DecidableEq V] in
private theorem cut_sizes_subset (e : G ≃g H) :
    {k | ∃ S : Finset V, S.card = k ∧
      (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ⊆
    {k | ∃ T : Finset W, T.card = k ∧
      (¬ (H.induce ((T : Set W)ᶜ)).Connected ∨ T.card = Fintype.card W - 1)} := by
  rintro k ⟨S, rfl, hS⟩
  have hc := Finset.card_image_of_injective S e.injective
  refine ⟨S.image e, hc, ?_⟩
  rcases hS with hS | hS
  · left
    exact mt (induceIso e ((S : Set V)ᶜ) ((↑(S.image e) : Set W)ᶜ)
      (by simp)).connected_iff.mpr hS
  · right
    rw [hc, ← Fintype.card_congr e.toEquiv]
    exact hS

theorem vertexConnectivity_eq (e : G ≃g H) :
    vertexConnectivity G = vertexConnectivity H := by
  have hc := Fintype.card_congr e.toEquiv
  have hs := Set.Subset.antisymm (cut_sizes_subset e) (cut_sizes_subset e.symm)
  unfold vertexConnectivity
  rw [hs, hc]

theorem counterexample_iff (e : G ≃g H) : Counterexample G ↔ Counterexample H := by
  unfold Counterexample
  rw [connected_iff e, vertexConnectivity_eq e, largestInducedTreeSize_eq e, traceable_iff e]

-- Same statement as Endgame.counterexample_on_fin, in a separate namespace for integration.
theorem counterexample_on_fin (h : Counterexample G) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), Counterexample H := by
  let e := Fintype.equivFin V
  exact ⟨G.map e, (counterexample_iff (SimpleGraph.Iso.map e G)).mp h⟩
end K3.Transport
