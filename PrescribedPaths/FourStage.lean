import PrescribedPaths.Frontier
import PrescribedPaths.NoThreeRuns
import PrescribedPaths.OrderSixLinear
import PrescribedPaths.OrderSixLinear

/- The remaining component must contain four independent starts of runs.
   The size constraints also follow independently from a path construction
   across a maximum independent set. -/
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V}
  {R S Y I H A B T : Finset V}

theorem counter_order (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hn : ¬Trace G) :
    2*k+7 ≤ Fintype.card V ∧ 7*k+14 ≤ 3*Fintype.card V ∧
    2*k+5+Nat.sqrt (k-2) ≤ Fintype.card V ∧ 24*k+46 ≤ 11*Fintype.card V := by
  have := mt (trace_through_six hc hk hs ht) hn
  have := mt (trace_order_third hc hk hs ht) hn
  have := mt (trace_order_sqrt hc hk hs ht) hn
  have := mt (trace_order_linear hc hk hs ht) hn
  omega

/-- In every potential counterexample, a component separated from a
    missed vertex contains four independent vertices. -/
theorem trace_if_remote_independence_three (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (bound : ∀ u : V, ∀ H : Finset V, (G.induce (H : Set V)).Connected →
      u ∉ H → (∀ x ∈ H, ¬G.Adj x u) →
      ∀ L ⊆ H, Stable G L → L.card ≤ 3) : Trace G := by
  by_contra hn
  have hk4 : 4 ≤ k := by
    by_contra! h
    exact hn (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,d⟩ := barrier_at hc hk hs ht hn w
  obtain ⟨R,S,Y,I,H,c⟩ := necessary_piece d.path d.outside hk hs ht
  have hp := (Sealed.ofLong d.path).pos hc d.outside
  obtain ⟨T,t,h4⟩ := c.four_piece d.path hp (by omega) hs ht
  have b := bound u T t.part.connected
    (fun hv => Finset.disjoint_left.mp c.split.1 (t.part.sub hv) c.outside)
    (fun _ h => c.split.2 _ (t.part.sub h) _ c.outside)
    (I ∩ T) inter_subset_right
    (fun _ h _ h' => c.stable _ (mem_inter.mp h).1 _ (mem_inter.mp h').1)
  omega

def FourCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    ∀ T, Narrow G k S Y I T → 4 ≤ (I ∩ T).card → False

theorem to_four (h : Frozen) : FourCase := by
  intro V _ _ _ G _ k hk hn _ hc hs ht w p n u d he hh hl R S Y I H c A B sh f _ _ _
  exact to_frontier h V G k hk (by omega) hc hs ht w p n u d he hh hl R S Y I H c A B sh f

theorem of_four (h : FourCase) : Frozen := by
  apply of_frontier
  intro V _ _ _ G _ k hk _ hc hs ht w p n u d he hh hl R S Y I H c A B sh f
  have hn : ¬Trace G := fun htr => d.outside (long_spans htr d.path u)
  obtain ⟨h1,h2,_⟩ := counter_order hc (by omega) hs ht hn
  obtain ⟨T,ht',h4⟩ := c.four_piece d.path (by omega) (by omega) hs ht
  exact h V G k hk h1 h2 hc hs ht w p n u d he hh hl R S Y I H c A B sh f T ht' h4

theorem four_iff : Frozen ↔ FourCase := ⟨to_four,of_four⟩

end Wow199
