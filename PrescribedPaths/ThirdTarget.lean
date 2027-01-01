import PrescribedPaths.BothMarks
import PrescribedPaths.ColorLock

/- The independence threshold for a prescribed set of vertices.
   Keep the support fixed in both crossing searches. Only afterwards
   shorten the tails free of requirements. -/
open SimpleGraph Finset Wow190 Wow199.Alpha Wow199.Alpha.Cross
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w u : V} {p : ℕ → V} {n k : ℕ}
    {R S Y I H M : Finset V}

/-- If the independence gain on the far side is tight, the same
    support admits two crossings facing in opposite directions. -/
theorem Configuration.opposite_turns (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (small : K3.independenceNumber G Y ≤ S.card + 4) :
    ∃ q r t y s, Line G q n ∧ (∀ v, On q n v ↔ On p n v) ∧
      r < t ∧ t ≤ n ∧ q t ∉ S ∧ q r ∈ S ∧ G.Adj (q 0) (q t) ∧
      r < y ∧ y < s ∧ s ≤ n ∧ q y ∉ insert (q t) S ∧
      q s ∈ insert (q t) S ∧ G.Adj (q n) (q y) := by
  have first : ∃ v, Reach G p n v ∧ Alpha.Crossing G v n S := by
    refine (d.cross_or_five_max hp hc hk hs ht).resolve_right ?_
    rintro ⟨J,sub,st,sz⟩
    have := stable_le_independence sub st
    omega
  obtain ⟨v,hv,hit⟩ := first
  have road : Alpha.Road G w p n R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath⟩
  obtain ⟨q,r,j,dq,f,mn,e,same⟩ := (road.reach hv).select_support hit
  let U := Alpha.Road.advance G q n Y r
  have ne : U.Nonempty := ⟨q j,Alpha.Road.first_contact e⟩
  have guard := mn.lock dq f
  have count : (S ∪ U).card = S.card + U.card := card_union_of_disjoint
    (guard.extra.disjoint dq)
  have lim : ∀ B ⊆ Y \ (run q r ∪ U), Stable G B → B.card ≤ (S ∪ U).card + 2 := by
    intro B sub st
    have a := dq.advance_surplus f sub st
    have := Alpha.Road.move_one G q r
    have un := card_pos.mpr ne
    omega
  obtain ⟨b,t,y,s,l,equiv,rest⟩ := guard.both ne (guard.active_cross_two hk hs ht lim)
  exact ⟨b,r,t,y,s,l,fun x => (equiv x).trans ((same x).trans hv.same),rest⟩

/-- Every required set in the far side contains at least three more
    independent vertices than there are attachments. -/
theorem Configuration.many_required (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (small : K3.independenceNumber G Y ≤ S.card + 4)
    (order : MarkedOrder G p n R S M) :
    ∃ J ⊆ M, Stable G J ∧ S.card+3 ≤ J.card := by
  obtain ⟨q,r,t,y,s,l,same,rt,tn,non,sr,edge,ry,ys,sn,ynot,ss,back⟩ :=
    d.opposite_turns hp hc hk hs ht small
  have ord : MarkedOrder G q n R S M :=
    ⟨l,fun v h => (same v).mpr (order.pass _ h),
      fun v h eq => order.avoid _ h ((same v).mp eq),order.forbid⟩
  exact ord.opposite rt tn non sr edge ry ys sn ynot ss back

/-- The last required vertex belongs to a stable set of size at least k+4. -/
theorem terminal_independent_four (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (fail : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k+4 ≤ J.card := by
  have hu : u ∈ M := by
    by_contra h
    rw [erase_eq_of_notMem h] at one
    exact fail one
  obtain ⟨w,p,n,hp,rest⟩ := one.maximal
  have out : ¬On p n u := by
    intro h
    refine fail ⟨p,n,hp.toLine,?_⟩
    intro v hv
    by_cases e : v = u
    · exact e.symm ▸ h
    exact rest _ (mem_erase.mpr ⟨e,hv⟩)
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece_max hp out (by omega : 0 < k) hs ht
  obtain ⟨cl,sz,insideY,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  obtain ⟨_,_,_,_,pair⟩ := d.end_at_five_max hp hc hk hs ht ha
  have order : MarkedOrder G p n R S (M ∩ Y) := by
    refine ⟨hp.toLine,?_,d.missed,
      forbidden_of_clique fail ?_ cl (by omega) d.hit pair⟩
    · intro v h
      rcases mem_union.mp h with h | h
      · exact d.onPath _ h
      obtain ⟨hm,hy⟩ := mem_inter.mp h
      have ne : v ≠ u := fun e => Finset.disjoint_left.mp d.split.1 hy (e.symm ▸ d.outside)
      exact rest v (mem_erase.mpr ⟨ne,hm⟩)
    intro x hx
    rcases d.cover x with h | h | h
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,h⟩))
    · exact mem_union_left _ (mem_union_left _ h)
    exact mem_union_right _ h
  obtain ⟨A,sub,st,lo⟩ := d.many_required hp hc hk hs ht (M := M ∩ Y)
    (by omega) order
  rw [sz] at lo
  have inside : A ⊆ M ∩ Y := sub
  have fy : A ⊆ Y := inside.trans inter_subset_right
  have ap : Apart G A {u} :=
    ⟨d.split.1.mono fy (singleton_subset_iff.mpr d.outside),
      fun _ h _ g => d.split.2 _ (fy h) _ (singleton_subset_iff.mpr d.outside g)⟩
  have ss : Stable G {u} := fun _ h _ g e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
  refine ⟨A ∪ {u},union_subset (inside.trans inter_subset_left) (singleton_subset_iff.mpr hu),
    mem_union_right _ (mem_singleton_self _),ap.join_stable st ss,?_⟩
  rw [card_union_of_disjoint ap.1,card_singleton]
  omega

/-- Every vertex set of independence at most k+3 can be visited
    by a simple path if the whole graph has independence at most k+5. -/
theorem passes_at_five_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (small : ∀ J ⊆ M, Stable G J → J.card ≤ k+3) : Passes G M := by
  classical
  by_cases tr : Trace G
  · obtain ⟨v⟩ := hc.nonempty
    obtain ⟨p,n,hp⟩ := Long.exists_path G v
    exact ⟨p,n,hp.toLine,fun x _ => long_spans tr hp x⟩
  have four : 4 ≤ k := by
    by_contra! h
    exact tr (small_connectivity hc hk hs ht (by omega))
  by_contra no
  let F := M.powerset.filter fun D => ¬Passes G D
  have yes : M ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩
  obtain ⟨D,h,best⟩ := F.exists_min_image Finset.card ⟨_,yes⟩
  obtain ⟨sub,blocked⟩ := mem_filter.mp h
  have inside := mem_powerset.mp sub
  have dn : D.Nonempty := by
    obtain ⟨x⟩ := hc.nonempty
    by_contra! h
    exact blocked ((Passes.point G x).mono (by rw [h]; exact empty_subset _))
  obtain ⟨v,hv⟩ := dn
  have one : Passes G (D.erase v) := by
    by_contra fail
    have up := best (D.erase v)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v D).trans inside),fail⟩)
    have := card_erase_add_one hv
    omega
  obtain ⟨J,hJ,_,st,lo⟩ := terminal_independent_four hc four hs ht ha blocked one
  have := small _ (hJ.trans inside) st
  omega

/-- It suffices to apply the prescribed-set bound to a transversal of
    the inclusion-minimal clique sides of boundary k. -/
theorem trace_at_five_meeting_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (meet : ∀ A, EndClique G k A → ∃ x ∈ M, x ∈ A)
    (small : ∀ J ⊆ M, Stable G J → J.card ≤ k+3) : Trace G := by
  by_cases four : 4 ≤ k
  · exact (trace_iff_meeting hc four hs ht ha meet).mpr (passes_at_five_three hc hk hs ht ha small)
  exact small_connectivity hc hk hs ht (by omega)

end Wow199
