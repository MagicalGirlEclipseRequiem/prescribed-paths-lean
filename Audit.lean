import PrescribedPaths

open Finset SimpleGraph
open Wow199

/- Restate the two advertised results in the language of vertices and edges.
   These checks use the definitions by reduction, with no extra hypotheses. -/
section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
  {M : Finset V}

example (hc : G.Connected) (hk : 0 < k)
    (hs : ∀ C : Finset V, (¬ (G.induce ((C : Set V)ᶜ)).Connected ∨
        C.card = Fintype.card V - 1) → k ≤ C.card)
    (ht : ∀ T : Finset V, (G.induce (T : Set V)).IsTree → T.card ≤ k+2)
    (ha : ∀ H ⊆ M, (∀ x ∈ H, ∀ y ∈ H, ¬G.Adj x y) → H.card ≤ k+3) :
    ∃ (p : ℕ → V) (n : ℕ),
      (∀ i j, i ≤ n → j ≤ n → p i = p j → i = j) ∧
      (∀ i, i < n → G.Adj (p i) (p (i+1))) ∧
      ∀ v ∈ M, ∃ i, i ≤ n ∧ p i = v := by
  obtain ⟨p, n, path, visits⟩ := PrescribedPaths.prescribed (M := M) hc hk hs ht ha
  exact ⟨p,n,fun _ _ hi hj he => path.inj hi hj he,path.adj,visits⟩

example [DecidableRel G.Adj] (hc : G.Connected) (hk : 0 < k)
    (hs : ∀ C : Finset V, (¬ (G.induce ((C : Set V)ᶜ)).Connected ∨
        C.card = Fintype.card V - 1) → k ≤ C.card)
    (ht : ∀ T : Finset V, (G.induce (T : Set V)).IsTree → T.card ≤ k+2)
    (ha : ∀ H : Finset V, (∀ x ∈ H, ∀ y ∈ H, ¬G.Adj x y) → H.card ≤ k+4) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsHamiltonian :=
  PrescribedPaths.spanning hc hk hs ht ha
end

#print axioms PrescribedPaths.obstruction
#print axioms PrescribedPaths.prescribed
#print axioms PrescribedPaths.core_iff
#print axioms PrescribedPaths.large_sets
#print axioms PrescribedPaths.spanning
