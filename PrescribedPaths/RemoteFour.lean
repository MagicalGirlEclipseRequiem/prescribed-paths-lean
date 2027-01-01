import PrescribedPaths.JointStage

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

/-- If every connected induced subgraph anticomplete to a vertex has
    independence at most four, the frozen hypotheses force a spanning path. -/
theorem trace_if_remote_independence_four [DecidableRel G.Adj]
    (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k)
    (bound : ∀ u : V, ∀ H : Finset V, (G.induce (H : Set V)).Connected →
      u ∉ H → (∀ x ∈ H, ¬G.Adj x u) →
      ∀ L ⊆ H, Stable G L → L.card ≤ 4) : Trace G := by
  by_contra hn
  have hk4 : 4 ≤ k := by
    by_contra! h
    exact hn (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,d⟩ := barrier_at hc hk hs ht hn w
  obtain ⟨R,S,Y,I,H,c⟩ := necessary_piece d.path d.outside hk hs ht
  have hp := (Sealed.ofLong d.path).pos hc d.outside
  obtain ⟨T,t⟩ := c.joint d.path hp hk4 hs ht
  obtain ⟨L,hL,hi,he⟩ := t.surplus
  have b := bound u T t.part.connected
    (fun hv => Finset.disjoint_left.mp c.split.1 (t.part.sub hv) c.outside)
    (fun _ h => c.split.2 _ (t.part.sub h) _ c.outside) L hL hi
  have := t.four
  omega

/-- Two high lower bounds on contact capacities cannot occur on
    distinct components when their sum exceeds the row budget. -/
theorem Sides.conflict (d : Sides G R S Y I) (ht : TreeBound G k)
    (t : Piece G Y T) (h : Piece G Y H) (ne : T ≠ H)
    {a b : ℕ} (h1 : ∀ x ∈ piecesAt G T S, a ≤ capacity G x T)
    (h2 : ∀ x ∈ piecesAt G H S, b ≤ capacity G x H)
    (ht' : (piecesAt G T S).Nonempty) (hh' : (piecesAt G H S).Nonempty) : a+b ≤ k := by
  have pair (f : Finset V → ℕ) (hle : (∑ J ∈ pieces G Y, f J) ≤ k) : f T + f H ≤ k := by
    have sub : ({T,H} : Finset _) ⊆ pieces G Y :=
      insert_subset (mem_pieces.mpr t) (singleton_subset_iff.mpr (mem_pieces.mpr h))
    exact le_trans (by rw [sum_pair ne]) ((sum_le_sum_of_subset (f := f) sub).trans hle)
  obtain ⟨x,hx⟩ := ht'
  obtain ⟨y,hy⟩ := hh'
  have sx := (mem_piecesAt.mp hx).1
  have sy := (mem_piecesAt.mp hy).1
  have ha := h1 x hx
  have hb := h2 y hy
  have miss (s) (K : Finset V) (hm : ¬Hits G s K) (ho : s ∉ K) : capacity G s K = 0 := by
    obtain ⟨U,hu,hr,he⟩ := capacity_witness G s K
    by_contra hn
    have hpos : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := hpos
    have ne : s ≠ v := fun e => ho (e.symm ▸ hu hv)
    have cut := closed_cut (S := ({s} : Finset V)) (G := G) (C := (insert s U)ᶜ)
        (mem_singleton_self s) (show v ∉ ({s} : Finset V) from mt mem_singleton.mp ne.symm)
        (by simp) (by simp [hv]) (by
          intro w hw z e
          obtain rfl := mem_singleton.mp hw
          by_cases hz : z ∈ U
          · exact (hm ⟨_,hu hz,e⟩).elim
          exact .inr (by simp [hz,e.ne.symm]))
    rcases cut with bad | _
    · rw [coe_compl,compl_compl] at bad
      exact bad hr.connected
    have hsU : s ∉ U := fun h' => ho (hu h')
    have := card_compl_add_card (insert s U)
    rw [card_insert_of_notMem hsU] at this
    have := card_le_univ (insert s U)
    rw [card_insert_of_notMem hsU] at this
    omega
  by_cases xx : Hits G x H
  · exact (Nat.add_le_add ha (h2 _ (mem_piecesAt.mpr ⟨sx,xx⟩))).trans
      (pair (capacity G x) (d.row ht sx))
  by_cases yy : Hits G y T
  · exact (Nat.add_le_add (h1 _ (mem_piecesAt.mpr ⟨sy,yy⟩)) hb).trans
      (pair (capacity G y) (d.row ht sy))
  have hx0 := miss x H xx (fun v => Finset.disjoint_left.mp d.left (h.sub v) sx)
  have hy0 := miss y T yy (fun v => Finset.disjoint_left.mp d.left (t.sub v) sy)
  have z := pair _ (d.row_distance ht sx sy)
  simp only [hx0,hy0,Nat.dist] at z
  omega


/-- At connectivity four the other components left by the real
    attachment set are all cliques. -/
theorem Joint.cliques_at_four (t : Joint G 4 S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G 4) (ht : TreeBound G 4)
    (h : Piece G Y H) (ne : T ≠ H) : K3.Clique G H := by
  intro u hu v hv diff
  by_contra e
  have heavy : ∀ x ∈ piecesAt G H S, 2 ≤ capacity G x H := by
    intro x hx
    obtain ⟨hx,hit⟩ := mem_piecesAt.mp hx
    exact two_capacity h.connected (fun h' => Finset.disjoint_left.mp d.left (h.sub h') hx)
      hit hu hv diff e
  have hh := h.boundary d.exterior d.split d.left d.right d.cover hs
  have := d.conflict ht t.part h ne t.high heavy
    (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) t.boundary))
    (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hh))
  omega

theorem Joint.unique_small (t : Joint G k S Y I T) (d : Sides G R S Y I)
    (ht : TreeBound G k) (hk : k ≤ 5) (hp : 0 < k) (h : Tall G k S Y I H) : T = H := by
  by_contra ne
  have := d.conflict ht t.part h.part ne t.high h.high
    (card_pos.mp (lt_of_lt_of_le hp t.boundary))
    (card_pos.mp (lt_of_lt_of_le hp h.boundary))
  omega

theorem Joint.thin_at_four (t : Joint G 4 S Y I T) (d : Sides G R S Y I)
    (hs : CutBound G 4) (ht : TreeBound G 4) (h : Thin G 4 S Y I H) : T = H := by
  by_contra ne
  have cl := t.cliques_at_four d hs ht h.part ne
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (I ∩ H).card by
    have := h.multiple
    omega)
  exact d.stable _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1
    (cl _ (mem_inter.mp hu).2 _ (mem_inter.mp hv).2 uv)

end Wow199
