import PrescribedPaths.FanRoutes

/- A small boundary inside the set of possible starting vertices of
   a marked path with a prescribed exit outside the region. -/
open SimpleGraph Finset Wow190
namespace Wow199.Fan

variable {V : Type} [DecidableEq V]

/-- A simple path from x through every mark in K, staying inside D
    until a final edge to the fixed exit g. -/
def OpenEnd (G : SimpleGraph V) (D K : Finset V) (g x : V) : Prop :=
  ∃ T ⊆ D, K ⊆ T ∧ ∃ y, Six.Route G T x y ∧ G.Adj y g

variable {G : SimpleGraph V}
    {D K A B T L : Finset V} {x y u z g b : V}


/- Split just before the first marked vertex. Keeping disjoint supports
   explicitly also lets us reverse an initial part in the last argument. -/
private theorem split_before (r : Six.Route G T x y) (hx : x ∉ K)
    (hit : ∃ a ∈ T, a ∈ K) :
    ∃ P Q w v, P ∪ Q = T ∧ Disjoint P Q ∧ Disjoint P K ∧
      Six.Route G P x w ∧ G.Adj w v ∧ v ∈ K ∧ Six.Route G Q v y := by
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    obtain ⟨a,ha,hk⟩ := hit
    have ax : a ≠ x := fun e => hx (e ▸ hk)
    have xy : x ≠ y := by
      intro eq
      have two : 1 < T.card := lt_of_not_ge fun h =>
        ax (card_le_one.mp h _ ha _ r.first)
      obtain ⟨_,p⟩ := r.peel two
      exact (mem_erase.mp p.last).1 eq.symm
    obtain ⟨z,e,s⟩ := drop_first r xy
    by_cases hz : z ∈ K
    · exact ⟨{x},T.erase x,x,z,by rw [singleton_union,insert_erase r.first],
        disjoint_singleton_left.mpr (notMem_erase _ _),disjoint_singleton_left.mpr hx,
        .one G _,e,hz,s⟩
    obtain ⟨P,Q,w,v,eq,d,c,p,f,hv,q⟩ := ih (T.erase x) (erase_ssubset r.first)
      s hz ⟨a,mem_erase.mpr ⟨ax,ha⟩,hk⟩
    have nx : x ∉ P ∪ Q := by rw [eq]; exact notMem_erase _ _
    have np : x ∉ P := fun h => nx (mem_union_left _ h)
    have nq : x ∉ Q := fun h => nx (mem_union_right _ h)
    exact ⟨insert x P,Q,w,v,by rw [insert_union,eq,insert_erase r.first],
      disjoint_insert_left.mpr ⟨nq,d⟩,disjoint_insert_left.mpr ⟨hx,c⟩,p.before np e,f,hv,q⟩

private theorem trim_to_mark (r : Six.Route G T x y) (hit : ∃ a ∈ T, a ∈ K) :
    ∃ B ⊆ T, K ∩ T ⊆ B ∧ ∃ v ∈ K, Six.Route G B v y := by
  by_cases hx : x ∈ K
  · exact ⟨T,Subset.rfl,inter_subset_right,x,hx,r⟩
  obtain ⟨P,Q,w,v,rfl,_,d,_,_,hv,q⟩ := split_before r hx hit
  refine ⟨Q,subset_union_right,?_,v,hv,q⟩
  intro z hz
  obtain ⟨hk,ht⟩ := mem_inter.mp hz
  exact (mem_union.mp ht).resolve_left (fun hp => Finset.disjoint_left.mp d hp hk)

/-- A nonempty set of compulsory vertices has a feasible marked start
    whenever it has any feasible start. -/
theorem OpenEnd.first_mark (ok : OpenEnd G D K g x) (ne : K.Nonempty) :
    ∃ v ∈ K, OpenEnd G D K g v := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨T,sub,pass,y,r,e⟩ := ok
  obtain ⟨B,hb,k,v,hv,q⟩ := trim_to_mark r ⟨a,pass ha,ha⟩
  exact ⟨v,hv,B,hb.trans sub,fun _ h => k (mem_inter.mpr ⟨h,pass h⟩),y,q,e⟩

private theorem end_of_route (ng : g ∉ D) (sub : T ⊆ insert g D) (kd : K ⊆ D)
    (pass : K ⊆ T) (hx : x ∈ D) (r : Six.Route G T x g) : OpenEnd G D K g x := by
  obtain ⟨v,e,p⟩ := drop_first r.back (fun h => ng (h.symm ▸ hx))
  refine ⟨T.erase g,?_,?_,v,p.back,e.symm⟩
  · intro a ha
    exact (mem_insert.mp (sub (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
  exact fun _ h => mem_erase.mpr ⟨fun eq => ng (eq ▸ kd h),pass h⟩

variable [Fintype V]

/- A one-path application. If there were no outgoing vertex, the
   connected subgraph on D would be contained in the failed cut. -/
private theorem exit_route (hd : (G.induce (D : Set V)).Connected)
    (ng : g ∉ D) (edge : Hits G g D) (hx : x ∈ D) :
    ∃ T ⊆ insert g D, Six.Route G T x g := by
  have cut : ∀ A ⊆ D, 1 ≤ (({x} ∪ (closedSet G A ∩ insert g D)) \ A).card := by
    intro A ha
    apply card_pos.mpr
    by_cases xa : x ∈ A
    · by_contra no
      have closed : ∀ u ∈ A, ∀ v ∈ insert g D, G.Adj u v → v ∈ A := by
        intro u hu v hv e
        by_contra vn
        exact no ⟨v,mem_sdiff.mpr ⟨mem_union_right _
          (mem_inter.mpr ⟨mem_closedSet.mpr (.inr ⟨_,hu,e⟩),hv⟩),vn⟩⟩
      have all := K3.connected_subset_closed (G := G) (S := D) (C := A)
        hd ⟨x,mem_inter.mpr ⟨hx,xa⟩⟩ (fun u hu v hv => closed u hu v (mem_insert_of_mem hv))
      obtain ⟨v,hv,e⟩ := edge
      exact ng (ha (closed v (all hv) g (mem_insert_self ..) e.symm))
    exact ⟨x,mem_sdiff.mpr ⟨mem_union_left _ (mem_singleton_self _),xa⟩⟩
  obtain ⟨L,s,t,r,a,b,mid,_⟩ := paths G (subset_insert g D)
    (singleton_subset_iff.mpr (mem_insert_of_mem hx)) cut
  have sx : s 0 = x := mem_singleton.mp (a 0)
  have tg : t 0 = g := (mem_insert.mp (mem_sdiff.mp (b 0)).1).resolve_right
    (mem_sdiff.mp (b 0)).2
  refine ⟨L 0,?_,by rw [← sx,← tg]; exact r 0⟩
  intro v hv
  by_cases e : v = t 0
  · exact e.symm ▸ (mem_sdiff.mp (b 0)).1
  exact mem_insert_of_mem (mid _ _ hv e)


/- Minimize the side of a one-vertex boundary. The optional anchor J
   is empty for two or more marks, and is the mark in the one-mark case.
   A mark allowed to lie on the boundary counts towards its size. -/
private theorem small_side {J : Finset V} (hd : (G.induce (D : Set V)).Connected)
    (sub : K ⊆ D) (anchor : J ⊆ K) (size : 1 < K.card ∨ J.Nonempty)
    (ng : g ∉ D) (edge : Hits G g D) :
    ∃ L ⊆ D, L.Nonempty ∧ J ⊆ L ∧ (fringe G L ∩ insert g D).card ≤ 1 ∧
      ∃ b, b ∉ L ∧ K ⊆ insert b L ∧ (∃ B ⊆ insert g D \ L, Six.Route G B b g) ∧
        ∀ A ⊂ L, J ⊆ A → 2 ≤ ((K ∪ (closedSet G A ∩ insert b L)) \ A).card := by
  classical
  let M := insert g D
  let cuts := fun A => (K ∪ (closedSet G A ∩ M)) \ A
  let F := D.powerset.filter fun A => J ⊆ A ∧ (cuts A).card ≤ 1
  have top : D ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,anchor.trans sub,?_⟩
    have h : cuts D ⊆ {g} := by
      intro v hv
      obtain ⟨h,n⟩ := mem_sdiff.mp hv
      rcases mem_union.mp h with k | p
      · exact (n (sub k)).elim
      exact mem_singleton.mpr ((mem_insert.mp (mem_inter.mp p).2).resolve_right n)
    simpa only [card_singleton] using card_le_card h
  obtain ⟨L,hl,best⟩ := F.exists_min_image Finset.card ⟨D,top⟩
  obtain ⟨mem,js,small⟩ := mem_filter.mp hl
  have ld := mem_powerset.mp mem
  have ne : L.Nonempty := by
    rcases size with two | jne
    · by_contra emp
      have k : K ⊆ cuts L := fun v hv => mem_sdiff.mpr ⟨mem_union_left _ hv,
        fun h => emp ⟨v,h⟩⟩
      exact two.not_ge ((card_le_card k).trans small)
    exact jne.mono js
  obtain ⟨a,ha⟩ := ne
  obtain ⟨T,ts,r⟩ := exit_route hd ng edge (ld ha)
  obtain ⟨P,Q,b,v,eq,_,avoid,p,e,hv,_⟩ := split_before r.back
    (show g ∉ L from fun h => ng (ld h)) ⟨a,r.first,ha⟩
  have ps : P ⊆ M := (show P ⊆ T by rw [← eq]; exact subset_union_left).trans ts
  have nb : b ∉ L := Finset.disjoint_left.mp avoid p.last
  have hit : b ∈ cuts L := mem_sdiff.mpr ⟨mem_union_right _
    (mem_inter.mpr ⟨mem_closedSet.mpr (.inr ⟨v,hv,e.symm⟩),ps p.last⟩),nb⟩
  have inside : K ∪ (closedSet G L ∩ M) ⊆ insert b L := by
    intro w hw
    by_cases h : w ∈ L
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (card_le_one.mp small w (mem_sdiff.mpr ⟨hw,h⟩) b hit))
  have bd : fringe G L ∩ M ⊆ cuts L := by
    intro w hw
    obtain ⟨fr,hm⟩ := mem_inter.mp hw
    obtain ⟨nw,adj⟩ := mem_fringe.mp fr
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_inter.mpr
      ⟨mem_closedSet.mpr (.inr adj),hm⟩),nw⟩
  refine ⟨L,ld,⟨a,ha⟩,js,(card_le_card bd).trans small,b,nb,
    subset_union_left.trans inside,
    ⟨P,fun _ h => mem_sdiff.mpr ⟨ps h,Finset.disjoint_left.mp avoid h⟩,p.back⟩,?_⟩
  intro A al ja
  have large : 2 ≤ (cuts A).card := by
    by_contra! q
    have up := best A (mem_filter.mpr ⟨mem_powerset.mpr (al.1.trans ld),ja,by omega⟩)
    exact (card_lt_card al).not_ge up
  apply large.trans (card_le_card ?_)
  intro w hw
  obtain ⟨h,n⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨?_,n⟩
  rcases mem_union.mp h with k | c
  · exact mem_union_left _ k
  obtain ⟨ca,hm⟩ := mem_inter.mp c
  exact mem_union_right _ (mem_inter.mpr ⟨ca,inside (mem_union_right _
    (mem_inter.mpr ⟨closedSet_mono G al.1 ca,hm⟩))⟩)


/- Name the two paths by their tips, allowing either tip to be a seed. -/
private theorem twin_routes {M U N : Finset V} (sub : U ⊆ M) (seed : N ⊆ M)
    (out : ∀ v ∈ M \ U, v = x ∨ v = b)
    (cut : ∀ A ⊆ U, 2 ≤ ((N ∪ (closedSet G A ∩ M)) \ A).card) :
    ∃ P Q a c, P ⊆ M ∧ Q ⊆ M ∧ Disjoint P Q ∧
      Six.Route G P x a ∧ a ∈ N ∧ Six.Route G Q b c ∧ c ∈ N := by
  obtain ⟨L,s,t,r,h,term,mid,dis⟩ := paths G sub seed cut
  have ins : ∀ i, L i ⊆ M := by
    intro i v hv
    by_cases e : v = t i
    · exact e.symm ▸ (mem_sdiff.mp (term i)).1
    exact sub (mid _ _ hv e)
  have apart := dis 0 1 (by decide)
  have ne : t 0 ≠ t 1 := fun e =>
    Finset.disjoint_left.mp apart (r 0).last (e.symm ▸ (r 1).last)
  rcases out _ (term 0) with p | p
  · have q := (out _ (term 1)).resolve_left (fun e => ne (p.trans e.symm))
    rw [← p,← q]
    exact ⟨_,_,_,_,ins 0,ins 1,apart,(r 0).back,h 0,(r 1).back,h 1⟩
  have q := (out _ (term 1)).resolve_right (fun e => ne (p.trans e.symm))
  rw [← q,← p]
  exact ⟨_,_,_,_,ins 1,ins 0,apart.symm,(r 1).back,h 1,(r 0).back,h 0⟩

/- The continuation at the first mark can be chosen after the mark
   has been identified. The unused part of the old path is discarded. -/
omit [Fintype V] in
private theorem prepend_to_first (r : Six.Route G T x y) (hy : y ∈ K) :
    ∃ a ∈ K, a ∈ T ∧ ∀ B z, (∀ v ∈ T, v ∈ B → v ∈ K) →
      Six.Route G B a z → ∃ C ⊆ T ∪ B, B ⊆ C ∧ Six.Route G C x z := by
  by_cases hx : x ∈ K
  · exact ⟨x,hx,r.first,fun B _ _ q => ⟨B,subset_union_right,Subset.rfl,q⟩⟩
  obtain ⟨P,Q,w,v,rfl,_,avoid,p,e,hv,q⟩ := split_before r hx ⟨y,r.last,hy⟩
  refine ⟨v,hv,mem_union_right _ q.first,?_⟩
  intro B z meet s
  have d : Disjoint P B := Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp avoid ha (meet a (mem_union_left _ ha) hb)
  exact ⟨_,union_subset_union subset_union_left Subset.rfl,subset_union_right,p.join s d e⟩

private theorem clique_route (hx : x ∈ L) (sub : K ⊆ insert b L)
    (cl : K3.Clique G K)
    (large : ∀ A ⊂ L, 2 ≤ ((K ∪ (closedSet G A ∩ insert b L)) \ A).card) :
    ∃ T ⊆ insert b L, K ⊆ T ∧ Six.Route G T x b := by
  have out : ∀ v ∈ insert b L \ L.erase x, v = x ∨ v = b := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    rcases mem_insert.mp h with e | h
    · exact .inr e
    exact .inl (by_contra fun ne => n (mem_erase.mpr ⟨ne,h⟩))
  have cut : ∀ A ⊆ L.erase x, 2 ≤ ((K ∪ (closedSet G A ∩ insert b L)) \ A).card := by
    intro A ha
    exact large A ⟨ha.trans (erase_subset ..),fun h => notMem_erase x L (ha (h hx))⟩
  obtain ⟨P,Q,a,c,ps,qs,d,p,ha,q,hc⟩ :=
    twin_routes ((erase_subset x L).trans (subset_insert b L)) sub out cut
  obtain ⟨u,hu,hp,addP⟩ := prepend_to_first p ha
  obtain ⟨v,hv,hq,addQ⟩ := prepend_to_first q hc
  have ne : u ≠ v := fun h => Finset.disjoint_left.mp d hp (h.symm ▸ hq)
  obtain ⟨C,cs,kc,r⟩ := addQ K u (fun _ _ h => h) (Budget.clique_ends cl hv hu ne.symm)
  have meet : ∀ w ∈ P, w ∈ C → w ∈ K := fun w hw hw' =>
    (mem_union.mp (cs hw')).resolve_left (Finset.disjoint_left.mp d hw)
  obtain ⟨T,ts,ct,t⟩ := addP C b meet r.back
  exact ⟨T,ts.trans (union_subset ps (cs.trans (union_subset qs sub))),kc.trans ct,t⟩


/- For a single compulsory vertex u take its neighbours as seeds,
   deleting u itself. In the original side a failed cut would have to
   include u. This is the reason for keeping the anchor in small_side. -/
private theorem single_route (hx : x ∈ L) (hu : u ∈ L) (xu : x ≠ u)
    (large : ∀ A ⊂ L, {u} ⊆ A →
      2 ≤ (({u} ∪ (closedSet G A ∩ insert b L)) \ A).card) :
    ∃ T ⊆ insert b L, {u} ⊆ T ∧ Six.Route G T x b := by
  let M := (insert b L).erase u
  let U := (L.erase x).erase u
  let N := closedSet G {u} ∩ M
  have sub : U ⊆ M := erase_subset_erase _
    ((erase_subset x L).trans (subset_insert b L))
  have out : ∀ v ∈ M \ U, v = x ∨ v = b := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    obtain ⟨vu,hv⟩ := mem_erase.mp h
    rcases mem_insert.mp hv with e | h
    · exact .inr e
    exact .inl (by_contra fun ne => n (mem_erase.mpr ⟨vu,mem_erase.mpr ⟨ne,h⟩⟩))
  have cut : ∀ A ⊆ U, 2 ≤ ((N ∪ (closedSet G A ∩ M)) \ A).card := by
    intro A ha
    have al : insert u A ⊂ L := by
      refine ⟨insert_subset hu (ha.trans ((erase_subset ..).trans (erase_subset ..))),?_⟩
      intro back
      have xa := (mem_insert.mp (back hx)).resolve_left xu
      exact notMem_erase x L (mem_erase.mp (ha xa)).2
    apply (large _ al (singleton_subset_iff.mpr (mem_insert_self ..))).trans (card_le_card ?_)
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    have vu : v ≠ u := fun e => n (mem_insert.mpr (.inl e))
    obtain ⟨c,vm⟩ := mem_inter.mp ((mem_union.mp h).resolve_left
      (fun h => vu (mem_singleton.mp h)))
    have m : v ∈ M := mem_erase.mpr ⟨vu,vm⟩
    refine mem_sdiff.mpr ⟨?_,fun h => n (mem_insert_of_mem h)⟩
    obtain ⟨z,hz,e⟩ := (mem_closedSet.mp c).resolve_left n
    rcases mem_insert.mp hz with rfl | ha
    · exact mem_union_left _ (mem_inter.mpr
        ⟨mem_closedSet.mpr (.inr ⟨_,mem_singleton_self _,e⟩),m⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_closedSet.mpr (.inr ⟨_,ha,e⟩),m⟩)
  obtain ⟨P,Q,a,c,ps,qs,d,p,ha,q,hc⟩ := twin_routes sub
    (show N ⊆ M from inter_subset_right) out cut
  have adj : ∀ v ∈ N, G.Adj u v := by
    intro v hv
    obtain ⟨h,m⟩ := mem_inter.mp hv
    obtain ⟨z,hz,e⟩ := (mem_closedSet.mp h).resolve_left
      (fun h => (mem_erase.mp m).1 (mem_singleton.mp h))
    rwa [mem_singleton.mp hz] at e
  have np : u ∉ P := fun h => notMem_erase u _ (ps h)
  have nq : u ∉ Q := fun h => notMem_erase u _ (qs h)
  have r := (p.after np (adj a ha).symm).join q.back
    (disjoint_insert_left.mpr ⟨nq,d⟩) (adj c hc)
  exact ⟨_,union_subset (insert_subset (mem_insert_of_mem hu) (ps.trans (erase_subset ..)))
    (qs.trans (erase_subset ..)),singleton_subset_iff.mpr
      (mem_union_left _ (mem_insert_self ..)),r⟩

omit [Fintype V] in
private theorem continue_tail (ld : L ⊆ D) (hx : x ∈ L) (nb : b ∉ L)
    (ng : g ∉ D) (kd : K ⊆ D) (bs : B ⊆ insert g D \ L) (tail : Six.Route G B b g)
    (visit : ∃ T ⊆ insert b L, K ⊆ T ∧ Six.Route G T x b) :
    OpenEnd G D K g x := by
  obtain ⟨T,ts,pass,r⟩ := visit
  obtain ⟨w,e,q⟩ := drop_first r.back (fun eq => nb (eq.symm ▸ hx))
  have tl : T.erase b ⊆ L := fun _ h =>
    (mem_insert.mp (ts (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  have d : Disjoint (T.erase b) B := Finset.disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp (bs j)).2 (tl h)
  apply end_of_route ng (union_subset (tl.trans (ld.trans (subset_insert g D)))
    (bs.trans sdiff_subset)) kd _ (ld hx) (q.back.join tail d e.symm)
  intro v hv
  by_cases eq : v = b
  · exact mem_union_right _ (eq.symm ▸ tail.first)
  exact mem_union_left _ (mem_erase.mpr ⟨eq,pass hv⟩)

/-- A connected region with a prescribed exit outside the region and a nonempty
    clique of marks has a nonempty set of feasible starts with at most
    one outside neighbour in the region together with its exit. -/
theorem clique_boundary (G : SimpleGraph V) {D K : Finset V} {g : V}
    (hd : (G.induce (D : Set V)).Connected) (sub : K ⊆ D) (ne : K.Nonempty)
    (cl : K3.Clique G K) (ng : g ∉ D) (edge : Hits G g D) :
    ∃ L ⊆ D, L.Nonempty ∧ (∀ x ∈ L, OpenEnd G D K g x) ∧
      (fringe G L ∩ insert g D).card ≤ 1 := by
  by_cases two : 1 < K.card
  · obtain ⟨L,ld,ln,_,bd,b,nb,kb,⟨B,bs,tail⟩,large⟩ :=
      small_side hd sub (empty_subset _) (.inl two) ng edge
    refine ⟨L,ld,ln,?_,bd⟩
    intro x hx
    exact continue_tail ld hx nb ng sub bs tail
      (clique_route hx kb cl (fun A al => large A al (empty_subset _)))
  have pos := card_pos.mpr ne
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show K.card = 1 by omega)
  obtain ⟨L,ld,ln,us,bd,b,nb,_,⟨B,bs,tail⟩,large⟩ :=
    small_side hd sub Subset.rfl (.inr ne) ng edge
  refine ⟨L,ld,ln,?_,bd⟩
  intro x hx
  by_cases xu : x = u
  · subst x
    obtain ⟨T,ts,r⟩ := exit_route hd ng edge (ld hx)
    exact end_of_route ng ts sub (singleton_subset_iff.mpr r.first) (ld hx) r
  exact continue_tail ld hx nb ng sub bs tail
    (single_route hx (singleton_subset_iff.mp us) xu large)


/- The suffix B starts with a non-feasible mark or the exit. If a
   later set Y contains every feasible mark of B and the start sees
   every member of Y on B, rotate at its first occurrence. Trimming
   to the first mark of the newly reversed section gives a feasible
   mark of B strictly before that occurrence. -/
omit [Fintype V] in
private theorem avoid_later {v : V} {Y : Finset V}
    (ng : g ∉ D) (kd : K ⊆ D) (feas : ∀ a ∈ K, OpenEnd G D K g a → a ∈ A)
    (scope : T ∪ B ⊆ insert g D) (pass : K ⊆ T ∪ B) (d : Disjoint T B)
    (p : Six.Route G T x z) (e : G.Adj z v) (q : Six.Route G B v g)
    (vk : v ∈ insert g K) (vy : v ∉ Y)
    (all : ∀ a ∈ B, a ∈ A → a ∈ Y) (link : ∀ a ∈ B, a ∈ Y → G.Adj x a) :
    Disjoint B Y := by
  apply Finset.disjoint_left.mpr
  intro t ht hY
  obtain ⟨R,Q,w,c,rfl,dis,avoid,r,_,hc,s⟩ := split_before q vy ⟨t,ht,hY⟩
  have nv : v ≠ g := fun eq =>
    Finset.disjoint_left.mp dis r.first (eq.symm ▸ s.last)
  have mark := (mem_insert.mp vk).resolve_left nv
  have chord := link c (mem_union_right _ s.first) hc
  obtain ⟨U,ur,ku,a,ha,h⟩ := trim_to_mark r.back ⟨v,r.first,mark⟩
  have rt : Disjoint U T := (d.symm.mono_left (ur.trans subset_union_left))
  have tq : Disjoint T Q := d.mono_right subset_union_right
  have cut : Disjoint (U ∪ T) Q := disjoint_union_left.mpr ⟨dis.mono_left ur,tq⟩
  have path := (h.join p.back rt e.symm).join s cut chord
  have small : U ∪ T ∪ Q ⊆ insert g D := by
    apply Subset.trans _ scope
    exact union_subset
      (union_subset (ur.trans (subset_union_left.trans subset_union_right)) subset_union_left)
      (subset_union_right.trans subset_union_right)
  have cover : K ⊆ U ∪ T ∪ Q := by
    intro j hj
    rcases mem_union.mp (pass hj) with m | m
    · exact mem_union_left _ (mem_union_right _ m)
    rcases mem_union.mp m with m | m
    · exact mem_union_left _ (mem_union_left _ (ku (mem_inter.mpr ⟨hj,m⟩)))
    exact mem_union_right _ m
  have yes := feas a ha (end_of_route ng small kd cover (kd ha) path)
  exact Finset.disjoint_left.mp avoid (ur h.first) (all a (mem_union_left _ (ur h.first)) yes)

/- Membership propagates along a route contained in the ambient set
   of a component. -/
omit [Fintype V] in
private theorem in_piece (piece : Piece G D L) (sub : T ⊆ D)
    (p : Six.Route G T x y) (hx : x ∈ L) : y ∈ L := by
  by_contra hy
  obtain ⟨P,Q,w,v,rfl,_,avoid,r,e,hv,s⟩ := split_before p
    (show x ∉ T \ L from fun h => (mem_sdiff.mp h).2 hx)
    ⟨y,p.last,mem_sdiff.mpr ⟨p.last,hy⟩⟩
  have hw : w ∈ L := by
    by_contra hn
    exact Finset.disjoint_left.mp avoid r.last
      (mem_sdiff.mpr ⟨mem_union_left _ r.last,hn⟩)
  exact (mem_sdiff.mp hv).2 (piece.closed w hw v (sub (mem_union_right _ s.first)) e)


/- Split the witness at the first mark outside the clique of feasible
   marks, allowing the exit itself when there is no such mark. The
   remaining suffix contains no feasible mark, by a first rotation. -/
private theorem find_tail (ng : g ∉ D) (ak : A ⊆ K)
    (feas : ∀ a ∈ K, OpenEnd G D K g a → a ∈ A)
    (cl : K3.Clique G A) (hx : x ∈ A) (ok : OpenEnd G D K g x) :
    ∃ B ⊆ insert g D, Disjoint B A ∧ K ⊆ A ∪ B ∧
      ∃ v ∈ insert g K, Six.Route G B v g ∧
        ∃ F, Piece G (D \ B) F ∧ A ⊆ F ∧ Hits G v F := by
  obtain ⟨T,td,kt,y,r,h⟩ := ok
  have kd := kt.trans td
  have xg : x ≠ g := fun e => ng (e ▸ kd (ak hx))
  have xs : x ∉ insert g (K \ A) := fun m =>
    (mem_sdiff.mp ((mem_insert.mp m).resolve_left xg)).2 hx
  have full := r.after (show g ∉ T from fun hg => ng (td hg)) h
  obtain ⟨P,B,w,v,eq,d,avoid,p,e,hv,q⟩ := split_before full xs
    ⟨g,full.last,mem_insert_self ..⟩
  have scope : P ∪ B ⊆ insert g D := by rw [eq]; exact insert_subset_insert g td
  have pass : K ⊆ P ∪ B := by rw [eq]; exact kt.trans (subset_insert g T)
  have vk : v ∈ insert g K := insert_subset_insert g (show K \ A ⊆ K from sdiff_subset) hv
  have va : v ∉ A := by
    intro ha
    rcases mem_insert.mp hv with rfl | m
    · exact ng (kd (ak ha))
    exact (mem_sdiff.mp m).2 ha
  have ba : Disjoint B A := by
    apply avoid_later ng kd feas scope pass d p e q vk va (fun _ _ m => m)
    intro a hb ha
    exact cl x hx a ha (fun eq => Finset.disjoint_left.mp d p.first (eq.symm ▸ hb))
  have cover : K ⊆ A ∪ B := by
    intro a ha
    rcases mem_union.mp (pass ha) with m | m
    · apply mem_union_left
      by_contra n
      exact Finset.disjoint_left.mp avoid m (mem_insert_of_mem (mem_sdiff.mpr ⟨ha,n⟩))
    exact mem_union_right _ m
  have ps : P ⊆ D \ B := by
    intro a ha
    have n : a ∉ B := Finset.disjoint_left.mp d ha
    exact mem_sdiff.mpr ⟨(mem_insert.mp (scope (mem_union_left _ ha))).resolve_left
      (fun eq => n (eq.symm ▸ q.last)),n⟩
  have asub : A ⊆ D \ B := fun _ ha => mem_sdiff.mpr
    ⟨kd (ak ha),Finset.disjoint_left.mp ba.symm ha⟩
  obtain ⟨F,af,piece⟩ := piece_over_connected (K3.clique_connected cl ⟨x,hx⟩) asub
  exact ⟨B,subset_union_right.trans scope,ba,cover,v,vk,q,F,piece,af,
    w,in_piece piece ps p (af hx),e.symm⟩

/- A second rotation rules out every edge from a replacement start
   to the fixed suffix strictly beyond its first point. -/
omit [Fintype V] in
private theorem replace_start {F : Finset V} {v : V}
    (ng : g ∉ D) (kd : K ⊆ D) (feas : ∀ a ∈ K, OpenEnd G D K g a → a ∈ A)
    (bs : B ⊆ insert g D) (ba : Disjoint B A) (cover : K ⊆ A ∪ B)
    (vk : v ∈ insert g K) (q : Six.Route G B v g) (fs : F ⊆ D \ B)
    (ok : OpenEnd G F A v x) :
    OpenEnd G D K g x ∧ ∀ y ∈ B, G.Adj x y → y = v := by
  obtain ⟨P,ps,ap,w,p,e⟩ := ok
  have pd : P ⊆ D := ps.trans (fs.trans sdiff_subset)
  have scope : P ∪ B ⊆ insert g D := union_subset (pd.trans (subset_insert g D)) bs
  have pass := cover.trans (union_subset_union ap (Subset.refl B))
  have d : Disjoint P B := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (fs (ps h))).2
  refine ⟨end_of_route ng scope kd pass (pd p.first) (p.join q d e),?_⟩
  intro y hy edge
  by_contra ne
  have ny : v ∉ ({y} : Finset V) := fun h => ne (mem_singleton.mp h).symm
  have no := avoid_later ng kd feas scope pass d p e q vk ny
    (fun _ hb ha => (Finset.disjoint_left.mp ba hb ha).elim)
    (fun _ _ h => (mem_singleton.mp h).symm ▸ edge)
  exact Finset.disjoint_left.mp no hy (mem_singleton_self _)


/-- Only the marks which occur as feasible starting vertices need
    be pairwise adjacent. The witness itself supplies the necessary
    connected region even if D has other components. -/
theorem marked_boundary (G : SimpleGraph V) {D K : Finset V} {g : V}
    (ne : K.Nonempty) (ng : g ∉ D) (ok : ∃ x, OpenEnd G D K g x)
    (cl : ∀ x ∈ K, OpenEnd G D K g x → ∀ y ∈ K, OpenEnd G D K g y → x ≠ y → G.Adj x y) :
    ∃ L ⊆ D, L.Nonempty ∧ (∀ x ∈ L, OpenEnd G D K g x) ∧
      (fringe G L ∩ insert g D).card ≤ 1 := by
  classical
  obtain ⟨_,h⟩ := ok
  obtain ⟨x,hx,p⟩ := h.first_mark ne
  have kd : K ⊆ D := by
    obtain ⟨_,s,k,_⟩ := h
    exact k.trans s
  let A := K.filter (OpenEnd G D K g)
  have feas : ∀ a ∈ K, OpenEnd G D K g a → a ∈ A :=
    fun _ ha h => mem_filter.mpr ⟨ha,h⟩
  have clique : K3.Clique G A := by
    intro a ha b hb
    obtain ⟨ak,ra⟩ := mem_filter.mp ha
    obtain ⟨bk,rb⟩ := mem_filter.mp hb
    exact cl a ak ra b bk rb
  have xa := feas x hx p
  obtain ⟨B,bs,ba,cover,v,vk,q,F,piece,af,hit⟩ :=
    find_tail ng (filter_subset _ _) feas clique xa p
  have vf : v ∉ F := fun h => (mem_sdiff.mp (piece.sub h)).2 q.first
  obtain ⟨L,lf,ln,all,bd⟩ := clique_boundary G piece.connected af ⟨x,xa⟩ clique vf hit
  have lift (a : V) (ha : a ∈ L) :=
    replace_start ng kd feas bs ba cover vk q piece.sub (all a ha)
  refine ⟨L,lf.trans (piece.sub.trans sdiff_subset),ln,fun a ha => (lift a ha).1,?_⟩
  apply le_trans (card_le_card ?_) bd
  intro y hy
  obtain ⟨fr,m⟩ := mem_inter.mp hy
  obtain ⟨_,a,ha,e⟩ := mem_fringe.mp fr
  refine mem_inter.mpr ⟨fr,?_⟩
  by_cases h : y ∈ B
  · exact mem_insert.mpr (.inl ((lift a ha).2 y h e))
  have yd : y ∈ D := (mem_insert.mp m).resolve_left (fun eq => h (eq.symm ▸ q.last))
  exact mem_insert_of_mem (piece.closed a (lf ha) y (mem_sdiff.mpr ⟨yd,h⟩) e)

end Wow199.Fan

namespace Wow199.Fan

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D K L T B : Finset V} {b g x y : V}

/-- The actual set of starts, with its unique exit. The same
    clique can be traversed to that exit from every such start. -/
structure Chamber (G : SimpleGraph V) (D K : Finset V) (g : V)
    (L : Finset V) (b : V) : Prop where
  inside : L ⊆ D
  mark : (L ∩ K).Nonempty
  out : b ∉ L
  marks : K ⊆ insert b L
  exit : Hits G b L
  tail : ∃ B ⊆ insert g D \ L, Six.Route G B b g
  only : ∀ v ∈ fringe G L, v ∈ insert g D → v = b
  visits : ∀ x ∈ L, OpenEnd G L (L ∩ K) b x
  exactStarts : ∀ x, x ∈ L ↔ OpenEnd G D K g x

/-- A path ending outside a one-exit region cannot have both
    endpoints outside the region while visiting it. -/
theorem one_exit_start (edge : ∀ v ∈ fringe G L, v ∈ insert g D → v = b)
    (ng : g ∉ L) (sub : T ⊆ insert g D) (path : Six.Route G T x g)
    (hit : ∃ a ∈ T, a ∈ L) : x ∈ L := by
  by_contra no
  obtain ⟨P,Q,w,v,eq,dis,avoid,left,e,hv,right⟩ := split_before path no hit
  have pk := (show P ⊆ T by rw [← eq]; exact subset_union_left).trans sub
  have qk := (show Q ⊆ T by rw [← eq]; exact subset_union_right).trans sub
  have wb := edge w (mem_fringe.mpr ⟨Finset.disjoint_left.mp avoid left.last,_,hv,e.symm⟩)
    (pk left.last)
  obtain ⟨R,S,z,u,rs,_,off,back,adj,hu,_⟩ := split_before right.back ng ⟨v,right.first,hv⟩
  have rq : R ⊆ Q := by rw [← rs]; exact subset_union_left
  have zb := edge z (mem_fringe.mpr ⟨Finset.disjoint_left.mp off back.last,_,hu,adj.symm⟩)
    (qk (rq back.last))
  exact Finset.disjoint_left.mp dis left.last ((zb.trans wb.symm) ▸ rq back.last)

theorem chamber_of_visits (ld : L ⊆ D) (ne : (L ∩ K).Nonempty)
    (nb : b ∉ L) (ng : g ∉ D) (kd : K ⊆ D) (bs : B ⊆ insert g D \ L)
    (tail : Six.Route G B b g) (bd : (fringe G L ∩ insert g D).card ≤ 1)
    (visit : ∀ x ∈ L, ∃ T ⊆ insert b L, K ⊆ T ∧ Six.Route G T x b) :
    Chamber G D K g L b := by
  have start (x) (hx : x ∈ L) : OpenEnd G L (L ∩ K) b x := by
    obtain ⟨T,ts,pass,r⟩ := visit x hx
    exact end_of_route nb ts inter_subset_left (inter_subset_right.trans pass) hx r
  obtain ⟨u,hu⟩ := ne
  have m := (mem_inter.mp hu).1
  obtain ⟨_,sub,cover,_⟩ := visit u m
  obtain ⟨P,inc,_,y,h,e⟩ := start u m
  have hit : Hits G b L := ⟨y,inc h.last,e.symm⟩
  have exit : b ∈ fringe G L ∩ insert g D :=
    mem_inter.mpr ⟨mem_fringe.mpr ⟨nb,_,inc h.last,e⟩,(mem_sdiff.mp (bs tail.first)).1⟩
  have only (v) (hv : v ∈ fringe G L) (inD : v ∈ insert g D) : v = b :=
    card_le_one.mp bd _ (mem_inter.mpr ⟨hv,inD⟩) _ exit
  refine ⟨ld,⟨u,hu⟩,nb,cover.trans sub,hit,?_,only,start,?_⟩
  · exact ⟨_,bs,tail⟩
  intro x
  constructor
  · exact fun hx => continue_tail ld hx nb ng kd bs tail (visit x hx)
  rintro ⟨Z,zD,pass,w,path,adj⟩
  have endPath := path.after (show g ∉ Z from fun h => ng (zD h)) adj
  exact one_exit_start only (fun h => ng (ld h)) (insert_subset_insert _ zD) endPath
    ⟨u,mem_insert_of_mem (pass (mem_inter.mp hu).2),m⟩

/-- With a clique of compulsory vertices, expose every admissible
    start at once. The one-element case retains the compulsory point. -/
theorem clique_chamber (G : SimpleGraph V) {D K : Finset V} {g : V}
    (hd : (G.induce (D : Set V)).Connected) (sub : K ⊆ D) (ne : K.Nonempty)
    (cl : K3.Clique G K) (ng : g ∉ D) (edge : Hits G g D) :
    ∃ L b, Chamber G D K g L b := by
  by_cases two : 1 < K.card
  · obtain ⟨L,ld,ln,_,bd,b,nb,kb,⟨B,bs,tail⟩,large⟩ :=
      small_side hd sub (empty_subset _) (.inl two) ng edge
    have marks : (L ∩ K).Nonempty := by
      by_contra miss
      have single : K ⊆ {b} := fun v hv => mem_singleton.mpr
        ((mem_insert.mp (kb hv)).resolve_right fun h => miss ⟨v,mem_inter.mpr ⟨h,hv⟩⟩)
      exact two.not_ge ((card_le_card single).trans (card_singleton _).le)
    exact ⟨_,_,chamber_of_visits ld marks nb ng sub bs tail bd
      (fun _ hx => clique_route hx kb cl (fun A al => large A al (empty_subset _)))⟩
  have pos := card_pos.mpr ne
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show K.card = 1 by omega)
  obtain ⟨L,ld,_,us,bd,b,_,_,⟨B,bs,tail⟩,large⟩ := small_side hd sub Subset.rfl (.inr ne) ng edge
  have ul := singleton_subset_iff.mp us
  obtain ⟨T,ts,path⟩ := exit_route hd ng edge (ld ul)
  let W := insert g D \ L
  have gl : g ∉ L := fun h => ng (ld h)
  obtain ⟨P,Q,x,c,eq,dis,off,hp,e,hc,hq⟩ := split_before path
    (show u ∉ W from fun m => (mem_sdiff.mp m).2 ul)
    ⟨g,path.last,mem_sdiff.mpr ⟨mem_insert_self ..,gl⟩⟩
  have pl : P ⊆ L := by
    intro v hv
    by_contra h
    apply Finset.disjoint_left.mp off hv
    exact mem_sdiff.mpr ⟨ts (eq ▸ mem_union_left Q hv),h⟩
  obtain ⟨cg,nc⟩ := mem_sdiff.mp hc
  have gate : c ∈ fringe G L ∩ insert g D :=
    mem_inter.mpr ⟨mem_fringe.mpr ⟨nc,x,pl hp.last,e⟩,cg⟩
  have only (v) (hv : v ∈ fringe G L) (inD : v ∈ insert g D) : v = c :=
    card_le_one.mp bd _ (mem_inter.mpr ⟨hv,inD⟩) _ gate
  have qs : Q ⊆ insert g D := (show Q ⊆ T by rw [← eq]; exact subset_union_right).trans ts
  have outside : Q ⊆ W := by
    intro v hv
    exact mem_sdiff.mpr ⟨qs hv,fun hl => nc (one_exit_start only gl qs hq ⟨_,hv,hl⟩)⟩
  refine ⟨L,c,chamber_of_visits ld ⟨u,mem_inter.mpr ⟨ul,mem_singleton_self ..⟩⟩
    nc ng sub outside hq bd ?_⟩
  intro v mv
  by_cases vu : v = u
  · subst v
    exact ⟨_,insert_subset_insert _ pl,singleton_subset_iff.mpr (mem_insert_of_mem hp.first),
      hp.after (fun m => nc (pl m)) e⟩
  apply single_route mv ul vu
  intro A al ua
  apply (large A al ua).trans (card_le_card (sdiff_subset_sdiff (union_subset_union
    (Subset.refl _) ?_) (Subset.refl _)))
  intro y hy
  obtain ⟨near,inside⟩ := mem_inter.mp hy
  refine mem_inter.mpr ⟨near,?_⟩
  by_cases yl : y ∈ L
  · exact mem_insert_of_mem yl
  have fr : y ∈ fringe G L := by
    rcases mem_closedSet.mp near with hit | ⟨a,ha,adj⟩
    · exact (yl (al.1 hit)).elim
    exact mem_fringe.mpr ⟨yl,_,al.1 ha,adj⟩
  have bD : b ∈ insert g D := (mem_sdiff.mp (bs tail.first)).1
  exact mem_insert.mpr (.inl (only _ fr ((insert_subset bD (ld.trans (subset_insert ..))) inside)))

end Wow199.Fan

/- Small internal boundaries from two independent feasible marks. -/
namespace Wow199.Fan
namespace BoundaryTwo
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D K B X F P Q T H L : Finset V} {g v x y w z t a b r : V}

/-- Suffix of a legal route beginning at an infeasible internal vertex. -/
private structure Suffix (G : SimpleGraph V) (D K : Finset V) (g : V)
    (B : Finset V) (v : V) : Prop where
  sub : B ⊆ insert g D
  tail : Six.Route G B v g
  mem : v ∈ D
  bad : ¬OpenEnd G D K g v
  start : ∃ x, OpenEnd G (D \ B) (K \ B) v x

private def Best (G : SimpleGraph V) (D K : Finset V) (g : V) (B : Finset V) : Prop :=
  ∀ Q w, Suffix G D K g Q w → (K \ B).card ≤ (K \ Q).card

private def Bound (G : SimpleGraph V) (D K : Finset V) (g : V) : Prop :=
  ∀ J ⊆ K, Stable G J → (∀ x ∈ J, OpenEnd G D K g x) → J.card ≤ 2

private def Small [Fintype V] (G : SimpleGraph V) (D K : Finset V) (g : V) : Prop :=
  ∃ L ⊆ D, L.Nonempty ∧ (∀ x ∈ L, OpenEnd G D K g x) ∧
    (fringe G L ∩ insert g D).card ≤ 2

private theorem suffix_of_split (sub : X ∪ B ⊆ insert g D) (cover : K ⊆ X ∪ B)
    (dis : Disjoint X B) (p : Six.Route G X x z) (edge : G.Adj z v)
    (q : Six.Route G B v g) (vd : v ∈ D) (bad : ¬OpenEnd G D K g v) :
    Suffix G D K g B v := by
  refine ⟨subset_union_right.trans sub,q,vd,bad,x,X,?_,?_,z,p,edge⟩
  · intro a ha
    have na := Finset.disjoint_left.mp dis ha
    exact mem_sdiff.mpr ⟨(mem_insert.mp (sub (mem_union_left _ ha))).resolve_left
      (fun e => na (e.symm ▸ q.last)),na⟩
  intro a ha
  exact (mem_union.mp (cover (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2

private theorem no_suffix [Fintype V] (ng : g ∉ D) (ok : ∃ x, OpenEnd G D K g x)
    (none : ¬∃ B v, Suffix G D K g B v) : Small G D K g := by
  classical
  let E := D.filter (OpenEnd G D K g)
  obtain ⟨a,ha⟩ := ok
  have ad : a ∈ D := by
    obtain ⟨_,s,_,_,p,_⟩ := ha
    exact s p.first
  refine ⟨E,filter_subset _ _,⟨a,mem_filter.mpr ⟨ad,ha⟩⟩,
    fun _ hx => (mem_filter.mp hx).2,?_⟩
  suffices sub : fringe G E ∩ insert g D ⊆ {g} by
    exact (card_le_card sub).trans (by simp)
  intro y hy
  obtain ⟨fr,mem⟩ := mem_inter.mp hy
  rcases mem_insert.mp mem with rfl | yd
  · exact mem_singleton_self _
  obtain ⟨yn,x,hx,xy⟩ := mem_fringe.mp fr
  obtain ⟨X,xd,kx,z,p,e⟩ := (mem_filter.mp hx).2
  by_cases h : y ∈ X
  · have ny : x ∉ ({y} : Finset V) := fun m => xy.ne (mem_singleton.mp m)
    obtain ⟨P,Q,w,v,eq,d,_,path,link,m,q⟩ := split_before p ny ⟨y,h,mem_singleton_self _⟩
    have vg := mem_singleton.mp m
    subst v
    have gn : g ∉ X := fun m => ng (xd m)
    have gx : g ∉ P ∪ Q := eq.symm ▸ gn
    have nq : g ∉ Q := fun m => gx (mem_union_right _ m)
    have full := q.after nq e
    have same : P ∪ insert g Q = insert g X := by rw [union_insert,eq]
    apply (none ⟨_,_,suffix_of_split (same.symm ▸ insert_subset_insert g xd)
      (show K ⊆ P ∪ insert g Q by rw [same]; exact kx.trans (subset_insert ..))
      (disjoint_insert_right.mpr ⟨fun m => gx (mem_union_left _ m),d⟩)
      path link full yd (fun yes => yn (mem_filter.mpr ⟨yd,yes⟩))⟩).elim
  exact (yn (mem_filter.mpr ⟨yd,insert y X,insert_subset yd xd,
    kx.trans (subset_insert ..),z,p.before h xy.symm,e⟩)).elim

private theorem Suffix.lift (s : Suffix G D K g B v) (ng : g ∉ D) (kd : K ⊆ D)
    (fs : F ⊆ D \ B) (ok : OpenEnd G F (K \ B) v x) : OpenEnd G D K g x := by
  obtain ⟨T,tf,mark,z,p,e⟩ := ok
  have td := tf.trans fs
  have dis : Disjoint T B := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (td h)).2
  refine end_of_route ng (union_subset ((td.trans sdiff_subset).trans (subset_insert ..)) s.sub)
    kd ?_ (mem_sdiff.mp (td p.first)).1 (p.join s.tail dis e)
  intro a ha
  by_cases hb : a ∈ B
  · exact mem_union_right _ hb
  exact mem_union_left _ (mark (mem_sdiff.mpr ⟨ha,hb⟩))

private theorem Suffix.nonempty (s : Suffix G D K g B v) (ng : g ∉ D) (kd : K ⊆ D) :
    (K \ B).Nonempty := by
  by_contra no
  have all : K ⊆ B := fun a ha => by
    by_contra nb
    exact no ⟨a,mem_sdiff.mpr ⟨ha,nb⟩⟩
  exact s.bad (end_of_route ng s.sub kd all s.mem s.tail)

private theorem Best.shorter (best : Best G D K g B) (xs : X ⊆ D \ B)
    (p : Six.Route G X x z) (edge : G.Adj z v) (qs : Q ⊆ insert g D)
    (q : Six.Route G Q v g) (dis : Disjoint X Q) (cover : K ⊆ X ∪ Q)
    (vd : v ∈ D) (bad : ¬OpenEnd G D K g v) (ha : a ∈ K \ B) (na : a ∉ X) : False := by
  have cand := suffix_of_split (union_subset ((xs.trans sdiff_subset).trans (subset_insert ..)) qs)
    cover dis p edge q vd bad
  have le := best Q v cand
  have prev (u) (hu : u ∈ K \ Q) : u ∈ X :=
    (mem_union.mp (cover (mem_sdiff.mp hu).1)).resolve_right (mem_sdiff.mp hu).2
  have lt : K \ Q ⊂ K \ B :=
    ⟨fun u hu => mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,(mem_sdiff.mp (xs (prev u hu))).2⟩,
      fun sub => na (prev a (sub ha))⟩
  exact (Nat.not_lt.mpr le) (card_lt_card lt)

private theorem Suffix.marked (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (ha : a ∈ K \ B) :
    OpenEnd G D K g a := by
  obtain ⟨x,h⟩ := s.start
  have fx := s.lift ng kd Subset.rfl h
  by_contra bad
  obtain ⟨X,xs,pass,z,p,edge⟩ := h
  have na : x ∉ ({a} : Finset V) := fun e => bad ((mem_singleton.mp e) ▸ fx)
  obtain ⟨P,Q,w,t,eq,dis,avoid,r,link,ht,q⟩ := split_before p na
    ⟨a,pass ha,mem_singleton_self _⟩
  have tm := mem_singleton.mp ht
  subst t
  have both : P ∪ Q ⊆ D \ B := eq.symm ▸ xs
  have ps := subset_union_left.trans both
  have qs := subset_union_right.trans both
  have sep : Disjoint (P ∪ Q) B := Finset.disjoint_left.mpr fun _ e => (mem_sdiff.mp (both e)).2
  apply best.shorter ps r link (union_subset ((qs.trans sdiff_subset).trans (subset_insert ..)) s.sub)
    (q.join s.tail (sep.mono_left subset_union_right) edge)
    (disjoint_union_right.mpr ⟨dis,sep.mono_left subset_union_left⟩) _ (kd (mem_sdiff.mp ha).1) bad ha
    (fun m => Finset.disjoint_left.mp avoid m (mem_singleton_self _))
  intro i hi
  rw [← union_assoc,eq]
  by_cases h : i ∈ B
  · exact mem_union_right _ h
  exact mem_union_left _ (pass (mem_sdiff.mpr ⟨hi,h⟩))


/-- A suffix vertex reachable by a local endpoint. -/
private def Contact (G : SimpleGraph V) (D K B : Finset V) (v y : V) : Prop :=
  ∃ x, OpenEnd G (D \ B) (K \ B) v x ∧ G.Adj x y

private def Anchor (G : SimpleGraph V) (D K B : Finset V) (g r : V) : Prop :=
  r ∈ K ∧ OpenEnd G D K g r ∧ ∀ t ∈ K \ B, ¬G.Adj r t

private theorem avoid_prefix (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (xs : X ⊆ D \ B) (pass : K \ B ⊆ X)
    (p : Six.Route G X x z) (zv : G.Adj z v) (xy : G.Adj x y)
    (ps : P ⊆ B) (qs : Q ⊆ B) (dis : Disjoint P Q)
    (cover : K ∩ B ⊆ P ∪ Q) (f : Six.Route G P v r) (h : Six.Route G Q y g)
    (ha : a ∈ K \ B) (edge : G.Adj r a) : False := by
  have sep : Disjoint X B := Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp (xs i)).2
  have split : Disjoint (P ∪ X) Q :=
    disjoint_union_left.mpr ⟨dis,sep.mono_right qs⟩
  have keep : K ⊆ P ∪ X ∪ Q := by
    intro t ht
    by_cases hb : t ∈ B
    · rcases mem_union.mp (cover (mem_inter.mpr ⟨ht,hb⟩)) with hp | hq
      · exact mem_union_left _ (mem_union_left _ hp)
      exact mem_union_right _ hq
    exact mem_union_left _ (mem_union_right _ (pass (mem_sdiff.mpr ⟨ht,hb⟩)))
  have xd : X ⊆ insert g D := (xs.trans sdiff_subset).trans (subset_insert ..)
  have reach : P ∪ X ∪ Q ⊆ insert g D := union_subset (union_subset (ps.trans s.sub) xd)
    (qs.trans s.sub)
  by_cases za : z = a
  · subst z
    exact s.bad (end_of_route ng reach kd keep s.mem
      ((f.join p.back (sep.symm.mono_left ps) edge).join h split xy))
  obtain ⟨L,H,u,t,eq,d,off,l,e,ma,m⟩ := split_before p.back
    (show z ∉ ({a} : Finset V) from fun q => za (mem_singleton.mp q))
    ⟨a,pass ha,mem_singleton_self _⟩
  have ta := mem_singleton.mp ma
  subst t
  have sub : L ∪ H ⊆ D \ B := eq.symm ▸ xs
  have lb := Finset.disjoint_left.mpr (show ∀ ⦃i⦄, i ∈ L → i ∈ B → False from
    fun _ i => (mem_sdiff.mp (sub (mem_union_left _ i))).2)
  have hh : H ⊆ X := eq ▸ (show H ⊆ L ∪ H from subset_union_right)
  have tail := (f.join m ((sep.symm.mono_left ps).mono_right hh) edge).join h
    (split.mono_left (union_subset_union (Subset.refl P) hh)) xy
  have left : Disjoint L (P ∪ H ∪ Q) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨lb.mono_right ps,d⟩,lb.mono_right qs⟩
  have mark : K ⊆ L ∪ (P ∪ H ∪ Q) := by
    intro i hi
    have mem := keep hi
    rw [← eq] at mem
    simp only [mem_union] at mem ⊢
    tauto
  exact best.shorter (subset_union_left.trans sub) l.back zv
    (union_subset (union_subset (ps.trans s.sub) (hh.trans xd)) (qs.trans s.sub)) tail left mark
    s.mem s.bad ha (fun i => Finset.disjoint_left.mp off i (mem_singleton_self _))

private theorem contact_start (s : Suffix G D K g B v) (ng : g ∉ D) (kd : K ⊆ D)
    (contact : Contact G D K B v y)
    (ps : P ⊆ B) (qs : Q ⊆ B) (dis : Disjoint P Q)
    (cover : K ∩ B ⊆ P ∪ Q) (f : Six.Route G P v r) (h : Six.Route G Q y g) :
    OpenEnd G D K g r := by
  obtain ⟨x,⟨X,xs,pass,z,p,zv⟩,xy⟩ := contact
  have sep : Disjoint X B := Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp (xs i)).2
  have split : Disjoint (P ∪ X) Q :=
    disjoint_union_left.mpr ⟨dis,sep.mono_right qs⟩
  have keep : K ⊆ P ∪ X ∪ Q := by
    intro t ht
    by_cases hb : t ∈ B
    · rcases mem_union.mp (cover (mem_inter.mpr ⟨ht,hb⟩)) with hp | hq
      · exact mem_union_left _ (mem_union_left _ hp)
      exact mem_union_right _ hq
    exact mem_union_left _ (mem_union_right _ (pass (mem_sdiff.mpr ⟨ht,hb⟩)))
  have xd : X ⊆ insert g D := (xs.trans sdiff_subset).trans (subset_insert ..)
  have reach : P ∪ X ∪ Q ⊆ insert g D := union_subset (union_subset (ps.trans s.sub) xd)
    (qs.trans s.sub)
  have rd : r ∈ D := (mem_insert.mp (s.sub (ps f.last))).resolve_left
    (fun e => Finset.disjoint_left.mp dis f.last (e.symm ▸ h.last))
  exact end_of_route ng reach kd keep rd
    ((f.back.join p.back (sep.symm.mono_left ps) zv.symm).join h split xy)

private theorem anchor_of_contact (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (contact : Contact G D K B v y)
    (ps : P ⊆ B) (qs : Q ⊆ B) (dis : Disjoint P Q)
    (cover : K ∩ B ⊆ P ∪ Q) (f : Six.Route G P v r) (h : Six.Route G Q y g)
    (rk : r ∈ K) : Anchor G D K B g r := by
  refine ⟨rk,contact_start s ng kd contact ps qs dis cover f h,?_⟩
  obtain ⟨x,⟨X,xs,pass,z,p,zv⟩,xy⟩ := contact
  exact fun _ ha => avoid_prefix s best ng kd xs pass p zv xy ps qs dis cover f h ha

private theorem contact_anchor (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (contact : Contact G D K B v y)
    (eq : P ∪ Q = B) (dis : Disjoint P Q) (p : Six.Route G P v z)
    (h : Six.Route G Q y g) :
    ∃ T ⊆ P, K ∩ P ⊆ T ∧ ∃ r, Six.Route G T v r ∧ Anchor G D K B g r := by
  have ps : P ⊆ B := eq ▸ subset_union_left
  have qs : Q ⊆ B := eq ▸ subset_union_right
  have hit : ∃ a ∈ P, a ∈ K := by
    by_contra no
    have cover : K ∩ B ⊆ {v} ∪ Q := by
      intro a ha
      have j : a ∈ P ∪ Q := eq.symm ▸ (mem_inter.mp ha).2
      exact mem_union_right _ ((mem_union.mp j).resolve_left (fun m => no ⟨_,m,(mem_inter.mp ha).1⟩))
    exact s.bad (contact_start s ng kd contact (singleton_subset_iff.mpr s.tail.first) qs
      (disjoint_singleton_left.mpr (Finset.disjoint_left.mp dis p.first)) cover (.one G v) h)
  obtain ⟨T,tp,mark,r,rk,q⟩ := trim_to_mark p.back hit
  refine ⟨T,tp,mark,r,q.back,anchor_of_contact s best ng kd contact (tp.trans ps) qs
    (dis.mono_left tp) ?_ q.back h rk⟩
  intro a ha
  have j : a ∈ P ∪ Q := eq.symm ▸ (mem_inter.mp ha).2
  exact (mem_union.mp j).elim (fun m => mem_union_left _ (mark (mem_inter.mpr ⟨(mem_inter.mp ha).1,m⟩)))
    (fun m => mem_union_right _ m)


/-- Three pairwise nonadjacent feasible marks would contradict the bound. -/
private theorem forced_edge (bound : Bound G D K g)
    (ma : a ∈ K) (ea : OpenEnd G D K g a)
    (mx : x ∈ K) (ex : OpenEnd G D K g x)
    (my : y ∈ K) (ey : OpenEnd G D K g y)
    (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y)
    (nx : ¬G.Adj a x) (ny : ¬G.Adj a y) : G.Adj x y := by
  by_contra no
  have st : Stable G {a,x,y} := by
    intro i hi j hj e
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact e.ne rfl
    · exact nx e
    · exact ny e
    · exact nx e.symm
    · exact e.ne rfl
    · exact no e
    · exact ny e.symm
    · exact no e.symm
    · exact e.ne rfl
  have sz := bound {a,x,y} (insert_subset ma (insert_subset mx (singleton_subset_iff.mpr my))) st
    (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ea
      · exact ex
      exact ey)
  simp [ax,ay,xy] at sz

private theorem clique_of_contact (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (inB : y ∈ B) (ne : y ≠ v) (contact : Contact G D K B v y) :
    K3.Clique G (K \ B) := by
  obtain ⟨P,Q,u,t,eq,dis,_,p,_,m,q⟩ := split_before s.tail
    (show v ∉ ({y} : Finset V) from fun h => ne (mem_singleton.mp h).symm)
    ⟨y,inB,mem_singleton_self _⟩
  have ty := mem_singleton.mp m
  subst t
  obtain ⟨T,tp,_,a,r,ak,ea,no⟩ := contact_anchor s best ng kd contact eq dis p q
  have ab : a ∈ B := eq ▸ mem_union_left Q (tp r.last)
  intro x hx z hz xz
  exact forced_edge bound ak ea (mem_sdiff.mp hx).1 (s.marked best ng kd hx)
    (mem_sdiff.mp hz).1 (s.marked best ng kd hz)
    (fun e => (mem_sdiff.mp hx).2 (e ▸ ab)) (fun e => (mem_sdiff.mp hz).2 (e ▸ ab))
    xz (no _ hx) (no _ hz)

/-- Place all the marked vertices before the second contact on the
    initial part ending at the first contact. -/
private theorem detour {u : V}
    (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (eq : P ∪ (Q ∪ T) = B) (sp : Disjoint P (Q ∪ T)) (sq : Disjoint Q T)
    (p : Six.Route G P v u) (ey : G.Adj u y)
    (q : Six.Route G Q y z) (ew : G.Adj z w) (t : Six.Route G T w g) :
    ∃ H ⊆ P ∪ Q, K ∩ (P ∪ Q) ⊆ H ∧ Six.Route G H v y := by
  have pq := sp.mono_right (show Q ⊆ Q ∪ T from subset_union_left)
  have ps : P ⊆ B := eq ▸ subset_union_left
  have qs : Q ⊆ B := eq ▸ (show Q ⊆ P ∪ (Q ∪ T) from subset_union_left.trans subset_union_right)
  have ts : T ⊆ B := eq ▸ (show T ⊆ P ∪ (Q ∪ T) from subset_union_right.trans subset_union_right)
  by_cases hit : ∃ x ∈ Q, x ∈ K
  · obtain ⟨L,lp,kl,r,left,ar⟩ := contact_anchor s best ng kd cy eq sp p (q.join t sq ew)
    obtain ⟨X,xq,kx,b,bk,right⟩ := trim_to_mark q.back hit
    have PXT : Disjoint (P ∪ X) T := disjoint_union_left.mpr
      ⟨sp.mono_right subset_union_right,sq.mono_left xq⟩
    have covers : K ∩ B ⊆ P ∪ X ∪ T := by
      intro i hi
      have all : i ∈ P ∪ (Q ∪ T) := eq.symm ▸ (mem_inter.mp hi).2
      rcases mem_union.mp all with hp | ht
      · exact mem_union_left _ (mem_union_left _ hp)
      rcases mem_union.mp ht with hq | tt
      · exact mem_union_left _ (mem_union_right _ (kx (mem_inter.mpr ⟨(mem_inter.mp hi).1,hq⟩)))
      exact mem_union_right _ tt
    have ab := anchor_of_contact s best ng kd cw (union_subset ps (xq.trans qs)) ts PXT
      covers (p.join right.back (pq.mono_right xq) ey) t bk
    obtain ⟨a,ha⟩ := s.nonempty ng kd
    have rp := lp left.last
    have bq := xq right.first
    have edge : G.Adj r b := forced_edge bound (mem_sdiff.mp ha).1 (s.marked best ng kd ha)
      ar.1 ar.2.1 ab.1 ab.2.1
      (fun e => (mem_sdiff.mp ha).2 (e.symm ▸ ps rp))
      (fun e => (mem_sdiff.mp ha).2 (e.symm ▸ qs bq))
      (fun e => Finset.disjoint_left.mp pq rp (e.symm ▸ bq))
      (fun e => ar.2.2 _ ha e.symm) (fun e => ab.2.2 _ ha e.symm)
    refine ⟨L ∪ X, union_subset_union lp xq,?_,
      left.join right ((pq.mono_left lp).mono_right xq) edge⟩
    intro i hi
    obtain ⟨ik,ip⟩ := mem_inter.mp hi
    exact (mem_union.mp ip).elim (fun hp => mem_union_left _ (kl (mem_inter.mpr ⟨ik,hp⟩)))
      (fun hq => mem_union_right _ (kx (mem_inter.mpr ⟨ik,hq⟩)))
  refine ⟨insert y P,insert_subset (mem_union_right _ q.first) subset_union_left,?_,
    p.after (Finset.disjoint_right.mp pq q.first) ey⟩
  intro i hi
  obtain ⟨ik,ip⟩ := mem_inter.mp hi
  exact mem_insert_of_mem ((mem_union.mp ip).resolve_right (fun h => hit ⟨i,h,ik⟩))

private def Patched (G : SimpleGraph V) (K B X : Finset V) (v g : V) : Prop :=
  ∃ W ⊆ B ∪ X, K ∩ B ⊆ W ∧ X ⊆ W ∧ Six.Route G W v g

private theorem patch_ordered {u : V}
    (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (eq : P ∪ H = B) (sp : Disjoint P H)
    (p : Six.Route G P v u) (ey : G.Adj u y)
    (h : Six.Route G H y g) (hw : w ∈ H) (yw : y ≠ w)
    (xb : Disjoint X B) (route : Six.Route G X a b) (l : G.Adj y a) (r : G.Adj b w) :
    Patched G K B X v g := by
  obtain ⟨Q,T,z,j,qt,sq,_,q,edge,m,t⟩ := split_before h
    (show y ∉ ({w} : Finset V) from fun hn => yw (mem_singleton.mp hn))
    ⟨w,hw,mem_singleton_self _⟩
  have jv := mem_singleton.mp m
  subst j
  have full : P ∪ (Q ∪ T) = B := by rw [qt,eq]
  have sep : Disjoint P (Q ∪ T) := by rwa [qt]
  obtain ⟨L,ls,mark,part⟩ := detour s best ng kd bound cy cw full sep sq p ey q edge t
  have lb : L ⊆ B := ls.trans (by rw [← full]; exact union_subset_union (Subset.refl _) subset_union_left)
  have tb : T ⊆ B := by rw [← full]; exact subset_union_right.trans subset_union_right
  have lt : Disjoint L T :=
    (disjoint_union_left.mpr ⟨sep.mono_right subset_union_right,sq⟩).mono_left ls
  refine ⟨L ∪ X ∪ T,union_subset (union_subset_union lb (Subset.refl _))
    (tb.trans subset_union_left),?_,subset_union_right.trans subset_union_left,
    (part.join route (xb.symm.mono_left lb) l).join t
      (disjoint_union_left.mpr ⟨lt,xb.mono_right tb⟩) r⟩
  intro i hi
  have all : i ∈ P ∪ Q ∪ T := by rw [union_assoc,full]; exact (mem_inter.mp hi).2
  exact (mem_union.mp all).elim
    (fun hp => mem_union_left _ (mem_union_left _ (mark (mem_inter.mpr ⟨(mem_inter.mp hi).1,hp⟩))))
    (fun ht => mem_union_right _ ht)

private theorem patch (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (hy : y ∈ B) (hw : w ∈ B) (yv : y ≠ v) (wv : w ≠ v) (yw : y ≠ w)
    (xb : Disjoint X B) (route : Six.Route G X a b) (l : G.Adj y a) (r : G.Adj b w) :
    Patched G K B X v g := by
  have no : v ∉ ({y,w} : Finset V) := by simp [Ne.symm yv,Ne.symm wv]
  obtain ⟨P,H,u,j,eq,dis,off,p,e,m,h⟩ := split_before s.tail no
    ⟨y,hy,mem_insert.mpr (.inl rfl)⟩
  rcases mem_insert.mp m with rfl | other
  · have wh : w ∈ H := (mem_union.mp (show w ∈ P ∪ H from eq.symm ▸ hw)).resolve_left
      (fun hp => Finset.disjoint_left.mp off hp (mem_insert_of_mem (mem_singleton_self _)))
    exact patch_ordered s best ng kd bound cy cw eq dis p e h wh yw xb route l r
  have jw := mem_singleton.mp other
  subst j
  have yh : y ∈ H := (mem_union.mp (show y ∈ P ∪ H from eq.symm ▸ hy)).resolve_left
    (fun hp => Finset.disjoint_left.mp off hp (mem_insert.mpr (.inl rfl)))
  exact patch_ordered s best ng kd bound cw cy eq dis p e h yh yw.symm xb route.back r.symm l.symm


variable [Fintype V]

/-- A bridge through the marks on the start side of the chamber would
    give a forbidden start or leave fewer marks before the bad vertex. -/
private theorem no_patch (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (fs : F ⊆ D \ B)
    (ch : Chamber G F (K \ B) v L b)
    (xl : X ⊆ L) (pass : L ∩ (K \ B) ⊆ X) (patched : Patched G K B X v g) :
    False := by
  obtain ⟨W,ws,keep,xw,path⟩ := patched
  have xs := xl.trans (ch.inside.trans fs)
  have scope : W ⊆ insert g D := ws.trans (union_subset s.sub
    ((xs.trans sdiff_subset).trans (subset_insert ..)))
  have all : K ⊆ insert b W := by
    intro i hi
    by_cases m : i ∈ B
    · exact mem_insert_of_mem (keep (mem_inter.mpr ⟨hi,m⟩))
    have im := mem_sdiff.mpr (show i ∈ K ∧ i ∉ B from ⟨hi,m⟩)
    rcases mem_insert.mp (ch.marks im) with rfl | il
    · exact mem_insert_self ..
    exact mem_insert_of_mem (xw (pass (mem_inter.mpr ⟨il,im⟩)))
  by_cases eq : b = v
  · have sub : K ⊆ W := all.trans (insert_subset (eq.symm ▸ path.first) Subset.rfl)
    exact s.bad (end_of_route ng scope kd sub s.mem path)
  obtain ⟨P,ps,r⟩ := ch.tail
  obtain ⟨z,edge,q⟩ := drop_first r.back (Ne.symm eq)
  have sub : P.erase v ⊆ D \ B := by
    intro i hi
    obtain ⟨ne,hp⟩ := mem_erase.mp hi
    exact fs ((mem_insert.mp (mem_sdiff.mp (ps hp)).1).resolve_left ne)
  have away {i} (hi : i ∈ P.erase v) : i ∉ L := (mem_sdiff.mp (ps (mem_erase.mp hi).2)).2
  have off : Disjoint (P.erase v) W := by
    apply Finset.disjoint_left.mpr
    intro i hi iw
    rcases mem_union.mp (ws iw) with ib | ix
    · exact (mem_sdiff.mp (sub hi)).2 ib
    exact away hi (xl ix)
  obtain ⟨a,ha⟩ := ch.mark
  obtain ⟨al,ak⟩ := mem_inter.mp ha
  exact best.shorter sub q.back edge.symm scope path off
    (all.trans (insert_subset (mem_union_left _ q.last) subset_union_right))
    s.mem s.bad ak (fun m => away m al)

/-- Change the outlet temporarily to a vertex of the old suffix.
    A second such contact would splice the two sides using just the
    marks inside the chamber. No dummy vertex is needed for this step. -/
private theorem chamber_small (s : Suffix G D K g B v) (best : Best G D K g B)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (fs : F ⊆ D \ B) (piece : Piece G (D \ B) F)
    (clique : K3.Clique G (K \ B)) (ch : Chamber G F (K \ B) v L b) :
    Small G D K g := by
  have ls := ch.inside.trans fs
  have sub : L ⊆ D := ls.trans sdiff_subset
  have ends (a) (ha : a ∈ L) : OpenEnd G D K g a :=
    s.lift ng kd fs ((ch.exactStarts a).mp ha)
  have contact {y a} (ha : a ∈ L) (e : G.Adj a y) : Contact G D K B v y := by
    obtain ⟨T,tf,pass,z,path,edge⟩ := (ch.exactStarts a).mp ha
    exact ⟨a,⟨T,tf.trans fs,pass,z,path,edge⟩,e⟩
  have outside (i) (hi : i ∈ insert g D) (a) (ha : a ∈ L) (e : G.Adj a i) :
      i ∈ insert v F ∨ i ∈ B ∧ i ≠ v := by
    by_cases eq : i = v
    · exact .inl (mem_insert.mpr (.inl eq))
    by_cases ib : i ∈ B
    · exact .inr ⟨ib,eq⟩
    have id : i ∈ D := (mem_insert.mp hi).resolve_left (fun h => ib (h.symm ▸ s.tail.last))
    exact .inl (mem_insert_of_mem (piece.closed a (ch.inside ha) i (mem_sdiff.mpr ⟨id,ib⟩) e))
  by_cases hit : ∃ y ∈ B, y ≠ v ∧ Hits G y L
  · obtain ⟨y,yb,yv,a,al,ya⟩ := hit
    have yn : y ∉ L := fun m => (mem_sdiff.mp (ls m)).2 yb
    obtain ⟨P,ps,pass,z,p,_⟩ := ch.visits a al
    have initial : OpenEnd G L (L ∩ (K \ B)) y z := ⟨P,ps,pass,a,p.back,ya.symm⟩
    obtain ⟨T,tl,tn,ok,bd⟩ := marked_boundary G ch.mark yn ⟨z,initial⟩
      (fun i hi _ j hj _ => clique i (mem_inter.mp hi).2 j (mem_inter.mp hj).2)
    have no {w x} (hw : w ∈ B) (wv : w ≠ v) (hx : x ∈ T) (e : G.Adj x w) : w = y := by
      by_contra wy
      obtain ⟨X,xl,kx,t,path,ty⟩ := ok x hx
      have xb : Disjoint X B :=
        Finset.disjoint_left.mpr fun _ m => (mem_sdiff.mp (ls (xl m))).2
      exact no_patch s best ng kd fs ch xl kx
        (patch s best ng kd bound (contact (tl hx) e) (contact al ya.symm)
          hw yb wv yv wy xb path e.symm ty)
    refine ⟨T,tl.trans sub,tn,fun x h => ends x (tl h),?_⟩
    have small : fringe G T ∩ insert g D ⊆ insert b (fringe G T ∩ insert y L) := by
      intro i hi
      obtain ⟨fr,id⟩ := mem_inter.mp hi
      obtain ⟨_,x,hx,e⟩ := mem_fringe.mp fr
      by_cases il : i ∈ L
      · exact mem_insert_of_mem (mem_inter.mpr ⟨fr,mem_insert_of_mem il⟩)
      rcases outside i id x (tl hx) e with iv | ⟨ib,nv⟩
      · exact mem_insert.mpr (.inl (ch.only i (mem_fringe.mpr ⟨il,x,tl hx,e⟩) iv))
      exact mem_insert_of_mem (mem_inter.mpr ⟨fr,mem_insert.mpr (.inl (no ib nv hx e))⟩)
    exact (card_le_card small).trans ((card_insert_le ..).trans (by omega))
  obtain ⟨x,hx⟩ := ch.mark
  refine ⟨L,sub,⟨x,(mem_inter.mp hx).1⟩,ends,?_⟩
  suffices small : fringe G L ∩ insert g D ⊆ {b} by
    exact (card_le_card small).trans (by simp)
  intro i hi
  obtain ⟨fr,id⟩ := mem_inter.mp hi
  obtain ⟨_,x,hx,e⟩ := mem_fringe.mp fr
  rcases outside i id x hx e with iv | ⟨ib,nv⟩
  · exact mem_singleton.mpr (ch.only i fr iv)
  exact (hit ⟨i,ib,nv,x,hx,e.symm⟩).elim


private theorem solve (G : SimpleGraph V) (D K : Finset V) (g : V)
    (hd : (G.induce (D : Set V)).Connected) (kd : K ⊆ D) (ne : K.Nonempty)
    (ng : g ∉ D) (ok : ∃ x, OpenEnd G D K g x) (bound : Bound G D K g) :
    Small G D K g := by
  classical
  induction D using Finset.strongInductionOn generalizing K g with
  | _ D ih =>
    by_cases yes : ∃ B v, Suffix G D K g B v
    · let choices := (insert g D).powerset.filter (fun B => ∃ v, Suffix G D K g B v)
      have exists_choice : choices.Nonempty := by
        obtain ⟨T,v,s⟩ := yes
        exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr s.sub,v,s⟩⟩
      obtain ⟨B,mem,best⟩ := choices.exists_min_image (fun B => (K \ B).card) exists_choice
      obtain ⟨v,s⟩ := (mem_filter.mp mem).2
      have minimal : Best G D K g B := fun Q w q =>
        best Q (mem_filter.mpr ⟨mem_powerset.mpr q.sub,w,q⟩)
      obtain ⟨x,X,xs,pass,z,p,e⟩ := s.start
      have conn : (G.induce (X : Set V)).Connected := by
        obtain ⟨_,path,rfl,_,_⟩ := p
        exact K3.shortfall_path_connected path
      obtain ⟨F,xf,piece⟩ := piece_over_connected conn xs
      have vd : v ∉ F := fun h => (mem_sdiff.mp (piece.sub h)).2 s.tail.first
      have mark := s.nonempty ng kd
      by_cases hit : ∃ y ∈ B, y ≠ v ∧ Contact G D K B v y
      · obtain ⟨y,yb,yv,c⟩ := hit
        have cl := clique_of_contact s minimal ng kd bound yb yv c
        obtain ⟨L,b,ch⟩ := clique_chamber G piece.connected (pass.trans xf) mark cl vd
          ⟨z,xf p.last,e.symm⟩
        exact chamber_small s minimal ng kd bound piece.sub piece cl ch
      have smaller : F ⊂ D :=
        ⟨piece.sub.trans sdiff_subset,fun sub => vd (sub s.mem)⟩
      have next : Bound G F (K \ B) v := by
        intro J sub st feasible
        exact bound J (sub.trans sdiff_subset) st
          (fun _ hj => s.lift ng kd piece.sub (feasible _ hj))
      obtain ⟨L,lf,ln,ends,bd⟩ := ih F smaller (K \ B) v piece.connected (pass.trans xf)
        mark vd ⟨x,X,xf,pass,z,p,e⟩ next
      refine ⟨L,lf.trans (piece.sub.trans sdiff_subset),ln,
        fun _ h => s.lift ng kd piece.sub (ends _ h),?_⟩
      apply le_trans (card_le_card ?_) bd
      intro y hy
      obtain ⟨fr,id⟩ := mem_inter.mp hy
      obtain ⟨_,a,ha,edge⟩ := mem_fringe.mp fr
      refine mem_inter.mpr ⟨fr,?_⟩
      by_cases yb : y ∈ B
      · by_cases eq : y = v
        · exact mem_insert.mpr (.inl eq)
        obtain ⟨T,tf,tk,b,r,adj⟩ := ends a ha
        exact (hit ⟨y,yb,eq,a,⟨T,tf.trans piece.sub,tk,b,r,adj⟩,edge⟩).elim
      have yd : y ∈ D := (mem_insert.mp id).resolve_left (fun eq => yb (eq.symm ▸ s.tail.last))
      exact mem_insert_of_mem (piece.closed a (lf ha) y (mem_sdiff.mpr ⟨yd,yb⟩) edge)
    exact no_suffix ng ok yes

end BoundaryTwo

/-- If every independent set of feasible marks has size at most two,
    some nonempty set of feasible starts has internal boundary at most
    two, counting the prescribed exit in that boundary. -/
theorem marked_boundary_two {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) {D K : Finset V} {g : V}
    (hd : (G.induce (D : Set V)).Connected) (kd : K ⊆ D) (ne : K.Nonempty)
    (ng : g ∉ D) (ok : ∃ x, OpenEnd G D K g x)
    (bound : ∀ J ⊆ K, Stable G J → (∀ x ∈ J, OpenEnd G D K g x) → J.card ≤ 2) :
    ∃ L ⊆ D, L.Nonempty ∧ (∀ x ∈ L, OpenEnd G D K g x) ∧
      (fringe G L ∩ insert g D).card ≤ 2 :=
  BoundaryTwo.solve G D K g hd kd ne ng ok bound

end Wow199.Fan


/- A prescribed component (or a union of components) of feasible starts. -/
namespace Wow199.Fan
namespace BoundaryTwo

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {D K C B X F P Q T H L : Finset V} {g v x y w z t a b r : V}

/-- A nonempty union of components in the graph of legal starts. -/
private structure Region (G : SimpleGraph V) (D K : Finset V) (g : V)
    (C : Finset V) : Prop where
  inside : C ⊆ D
  ne : C.Nonempty
  ends : ∀ x ∈ C, OpenEnd G D K g x
  off : ∀ x, OpenEnd G D K g x → x ∉ C → ¬Hits G x C

private def InRegion [Fintype V] (G : SimpleGraph V) (D C : Finset V) (g : V) : Prop :=
  ∃ L ⊆ C, L.Nonempty ∧ (fringe G L ∩ insert g D).card ≤ 2

private theorem Region.close (u : Region G D K g C) (hx : x ∈ C)
    (e : G.Adj x y) (ok : OpenEnd G D K g y) : y ∈ C := by
  by_contra hy
  exact u.off _ ok hy ⟨x,hx,e.symm⟩

/-- Every feasible start belongs to the same component as a first
    compulsory vertex of a witnessing route. The ambient predicate
    lets the same argument apply to a local route with a fixed suffix. -/
private theorem Region.inherit_start {M : Finset V} (u : Region G D K g C)
    (ne : M.Nonempty) (sub : ∀ t ∈ M, OpenEnd G D K g t → t ∈ C)
    (extend : ∀ y, OpenEnd G F M v y → OpenEnd G D K g y)
    (ok : OpenEnd G F M v x) : x ∈ C := by
  obtain ⟨T,inside,pass,z,p,e⟩ := ok
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    by_cases mark : x ∈ M
    · exact sub x mark (extend x ⟨T,inside,pass,z,p,e⟩)
    obtain ⟨a,ha⟩ := ne
    have ax : a ≠ x := fun eq => mark (eq ▸ ha)
    have xz : x ≠ z := by
      intro eq
      have two : 1 < T.card := lt_of_not_ge fun h =>
        ax (card_le_one.mp h _ (pass ha) _ p.first)
      obtain ⟨_,q⟩ := p.peel two
      exact (mem_erase.mp q.last).1 eq.symm
    obtain ⟨y,xy,q⟩ := drop_first p xz
    have rest : M ⊆ T.erase x :=
      fun _ h => mem_erase.mpr ⟨fun eq => mark (eq ▸ h),pass h⟩
    have yc := ih (T.erase x) (erase_ssubset p.first) ((erase_subset ..).trans inside) rest q
    exact u.close yc xy.symm (extend x ⟨T,inside,pass,z,p,e⟩)

/-- The complement's feasible marks form a clique relative to a fixed
    feasible mark of this region, and conversely. -/
private theorem Region.clique (u : Region G D K g C)
    (bound : Bound G D K g) (outside : ∃ x ∈ K, OpenEnd G D K g x ∧ x ∉ C) :
    K3.Clique G (K ∩ C) := by
  obtain ⟨r,rk,er,rc⟩ := outside
  intro x hx y hy xy
  obtain ⟨xk,xc⟩ := mem_inter.mp hx
  obtain ⟨yk,yc⟩ := mem_inter.mp hy
  exact forced_edge bound rk er xk (u.ends _ xc) yk (u.ends _ yc)
    (fun h => rc (h.symm ▸ xc)) (fun h => rc (h.symm ▸ yc)) xy
    (fun h => u.off _ er rc ⟨x,xc,h⟩) (fun h => u.off _ er rc ⟨y,yc,h⟩)

/-- A suffix with a initial segment wholly marked in C cannot itself contain a
    feasible mark of C. Otherwise rotating at the first such mark
    enters C again, forcing a feasible start at its infeasible head. -/
private theorem Region.no_return (u : Region G D K g C) (s : Suffix G D K g B v)
    (ng : g ∉ D) (kd : K ⊆ D) (marks : K \ B ⊆ C)
    (cl : K3.Clique G (K ∩ C)) : Disjoint B (K ∩ C) := by
  obtain ⟨_,ok⟩ := s.start
  obtain ⟨x,xk,X,xs,pass,z,p,zv⟩ := ok.first_mark (s.nonempty ng kd)
  have vc : v ∉ C := fun h => s.bad (u.ends v h)
  apply Finset.disjoint_left.mpr
  intro a ab ac
  obtain ⟨P,Q,w,t,eq,dis,off,f,link,ht,h⟩ := split_before s.tail
    (show v ∉ K ∩ C from fun m => vc (mem_inter.mp m).2) ⟨a,ab,ac⟩
  have ps : P ⊆ B := eq ▸ subset_union_left
  have qs : Q ⊆ B := eq ▸ subset_union_right
  have edge := cl x (mem_inter.mpr ⟨(mem_sdiff.mp xk).1,marks xk⟩) t ht
    (fun g => (mem_sdiff.mp xk).2 (g.symm ▸ qs h.first))
  have contact : Contact G D K B v t := ⟨x,⟨X,xs,pass,z,p,zv⟩,edge⟩
  have start {R : Finset V} (rp : R ⊆ P) (kp : K ∩ P ⊆ R)
      {r : V} (path : Six.Route G R v r) : OpenEnd G D K g r := by
    refine contact_start s ng kd contact (rp.trans ps) qs (dis.mono_left rp) ?_ path h
    intro i hi
    have j : i ∈ P ∪ Q := eq.symm ▸ (mem_inter.mp hi).2
    exact (mem_union.mp j).elim
      (fun hp => mem_union_left _ (kp (mem_inter.mpr ⟨(mem_inter.mp hi).1,hp⟩)))
      (fun hq => mem_union_right _ hq)
  have first : ∀ R ⊆ P, K ∩ P ⊆ R → ∀ r, Six.Route G R v r → r ∈ C → False := by
    intro R rp kp r pr rc
    induction R using Finset.strongInductionOn generalizing r with
    | _ R ih =>
      have rv : r ≠ v := fun e => vc (e ▸ rc)
      obtain ⟨j,adj,leg⟩ := drop_first pr.back rv
      have sub := (erase_subset r R).trans rp
      have keep : K ∩ P ⊆ R.erase r := by
        intro i hi
        refine mem_erase.mpr ⟨?_,kp hi⟩
        intro e
        exact Finset.disjoint_left.mp off (rp pr.last)
          (mem_inter.mpr ⟨e ▸ (mem_inter.mp hi).1,rc⟩)
      exact ih _ (erase_ssubset pr.last) sub keep j leg.back
        (u.close rc adj (start sub keep leg.back))
  exact first P Subset.rfl inter_subset_right _ f (u.close (mem_inter.mp ht).2
    link.symm (start Subset.rfl inter_subset_right f))


/-- The suffix contains no mark of C, and its complement contains
    only marks of C. This replaces global minimality of the initial segment. -/
private structure Side (G : SimpleGraph V) (D K C B : Finset V) (g : V) : Prop where
  region : Region G D K g C
  marks : K \ B ⊆ C
  away : Disjoint B (K ∩ C)
  clique : K3.Clique G (K ∩ C)

private theorem side_anchor_of_contact (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (contact : Contact G D K B v y)
    (ps : P ⊆ B) (qs : Q ⊆ B) (dis : Disjoint P Q)
    (cover : K ∩ B ⊆ P ∪ Q) (f : Six.Route G P v r) (h : Six.Route G Q y g)
    (rk : r ∈ K) : Anchor G D K B g r := by
  refine ⟨rk,contact_start s ng kd contact ps qs dis cover f h,?_⟩
  have no : r ∉ C := fun rc =>
    Finset.disjoint_left.mp side.away (ps f.last) (mem_inter.mpr ⟨rk,rc⟩)
  exact fun x hx e => side.region.off _ (contact_start s ng kd contact ps qs dis cover f h)
    no ⟨x,side.marks hx,e⟩

private theorem side_contact_anchor (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (contact : Contact G D K B v y)
    (eq : P ∪ Q = B) (dis : Disjoint P Q) (p : Six.Route G P v z)
    (h : Six.Route G Q y g) :
    ∃ T ⊆ P, K ∩ P ⊆ T ∧ ∃ r, Six.Route G T v r ∧ Anchor G D K B g r := by
  have ps : P ⊆ B := eq ▸ subset_union_left
  have qs : Q ⊆ B := eq ▸ subset_union_right
  have hit : ∃ a ∈ P, a ∈ K := by
    by_contra no
    have cover : K ∩ B ⊆ {v} ∪ Q := by
      intro a ha
      have j : a ∈ P ∪ Q := eq.symm ▸ (mem_inter.mp ha).2
      exact mem_union_right _ ((mem_union.mp j).resolve_left (fun m => no ⟨_,m,(mem_inter.mp ha).1⟩))
    exact s.bad (contact_start s ng kd contact (singleton_subset_iff.mpr s.tail.first) qs
      (disjoint_singleton_left.mpr (Finset.disjoint_left.mp dis p.first)) cover (.one G v) h)
  obtain ⟨T,tp,mark,r,rk,q⟩ := trim_to_mark p.back hit
  refine ⟨T,tp,mark,r,q.back,side_anchor_of_contact s side ng kd contact (tp.trans ps) qs
    (dis.mono_left tp) ?_ q.back h rk⟩
  intro a ha
  have j : a ∈ P ∪ Q := eq.symm ▸ (mem_inter.mp ha).2
  exact (mem_union.mp j).elim (fun m => mem_union_left _ (mark (mem_inter.mpr ⟨(mem_inter.mp ha).1,m⟩)))
    (fun m => mem_union_right _ m)

/-- Place all the marked vertices before the second contact on the
    initial part ending at the first contact. -/
private theorem side_detour {u : V}
    (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (eq : P ∪ (Q ∪ T) = B) (sp : Disjoint P (Q ∪ T)) (sq : Disjoint Q T)
    (p : Six.Route G P v u) (ey : G.Adj u y)
    (q : Six.Route G Q y z) (ew : G.Adj z w) (t : Six.Route G T w g) :
    ∃ H ⊆ P ∪ Q, K ∩ (P ∪ Q) ⊆ H ∧ Six.Route G H v y := by
  have pq := sp.mono_right (show Q ⊆ Q ∪ T from subset_union_left)
  have ps : P ⊆ B := eq ▸ subset_union_left
  have qs : Q ⊆ B := eq ▸ (show Q ⊆ P ∪ (Q ∪ T) from subset_union_left.trans subset_union_right)
  have ts : T ⊆ B := eq ▸ (show T ⊆ P ∪ (Q ∪ T) from subset_union_right.trans subset_union_right)
  by_cases hit : ∃ x ∈ Q, x ∈ K
  · obtain ⟨L,lp,kl,r,left,ar⟩ := side_contact_anchor s side ng kd cy eq sp p (q.join t sq ew)
    obtain ⟨X,xq,kx,b,bk,right⟩ := trim_to_mark q.back hit
    have PXT : Disjoint (P ∪ X) T := disjoint_union_left.mpr
      ⟨sp.mono_right subset_union_right,sq.mono_left xq⟩
    have covers : K ∩ B ⊆ P ∪ X ∪ T := by
      intro i hi
      have all : i ∈ P ∪ (Q ∪ T) := eq.symm ▸ (mem_inter.mp hi).2
      rcases mem_union.mp all with hp | ht
      · exact mem_union_left _ (mem_union_left _ hp)
      rcases mem_union.mp ht with hq | tt
      · exact mem_union_left _ (mem_union_right _ (kx (mem_inter.mpr ⟨(mem_inter.mp hi).1,hq⟩)))
      exact mem_union_right _ tt
    have ab := side_anchor_of_contact s side ng kd cw (union_subset ps (xq.trans qs)) ts PXT
      covers (p.join right.back (pq.mono_right xq) ey) t bk
    obtain ⟨a,ha⟩ := s.nonempty ng kd
    have rp := lp left.last
    have bq := xq right.first
    have edge : G.Adj r b := forced_edge bound (mem_sdiff.mp ha).1 (side.region.ends _ (side.marks ha))
      ar.1 ar.2.1 ab.1 ab.2.1
      (fun e => (mem_sdiff.mp ha).2 (e.symm ▸ ps rp))
      (fun e => (mem_sdiff.mp ha).2 (e.symm ▸ qs bq))
      (fun e => Finset.disjoint_left.mp pq rp (e.symm ▸ bq))
      (fun e => ar.2.2 _ ha e.symm) (fun e => ab.2.2 _ ha e.symm)
    refine ⟨L ∪ X, union_subset_union lp xq,?_,
      left.join right ((pq.mono_left lp).mono_right xq) edge⟩
    intro i hi
    obtain ⟨ik,ip⟩ := mem_inter.mp hi
    exact (mem_union.mp ip).elim (fun hp => mem_union_left _ (kl (mem_inter.mpr ⟨ik,hp⟩)))
      (fun hq => mem_union_right _ (kx (mem_inter.mpr ⟨ik,hq⟩)))
  refine ⟨insert y P,insert_subset (mem_union_right _ q.first) subset_union_left,?_,
    p.after (Finset.disjoint_right.mp pq q.first) ey⟩
  intro i hi
  obtain ⟨ik,ip⟩ := mem_inter.mp hi
  exact mem_insert_of_mem ((mem_union.mp ip).resolve_right (fun h => hit ⟨i,h,ik⟩))

private theorem side_patch_ordered {u : V}
    (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (eq : P ∪ H = B) (sp : Disjoint P H)
    (p : Six.Route G P v u) (ey : G.Adj u y)
    (h : Six.Route G H y g) (hw : w ∈ H) (yw : y ≠ w)
    (xb : Disjoint X B) (route : Six.Route G X a b) (l : G.Adj y a) (r : G.Adj b w) :
    Patched G K B X v g := by
  obtain ⟨Q,T,z,j,qt,sq,_,q,edge,m,t⟩ := split_before h
    (show y ∉ ({w} : Finset V) from fun hn => yw (mem_singleton.mp hn))
    ⟨w,hw,mem_singleton_self _⟩
  have jv := mem_singleton.mp m
  subst j
  have full : P ∪ (Q ∪ T) = B := by rw [qt,eq]
  have sep : Disjoint P (Q ∪ T) := by rwa [qt]
  obtain ⟨L,ls,mark,part⟩ := side_detour s side ng kd bound cy cw full sep sq p ey q edge t
  have lb : L ⊆ B := ls.trans (by rw [← full]; exact union_subset_union (Subset.refl _) subset_union_left)
  have tb : T ⊆ B := by rw [← full]; exact subset_union_right.trans subset_union_right
  have lt : Disjoint L T :=
    (disjoint_union_left.mpr ⟨sep.mono_right subset_union_right,sq⟩).mono_left ls
  refine ⟨L ∪ X ∪ T,union_subset (union_subset_union lb (Subset.refl _))
    (tb.trans subset_union_left),?_,subset_union_right.trans subset_union_left,
    (part.join route (xb.symm.mono_left lb) l).join t
      (disjoint_union_left.mpr ⟨lt,xb.mono_right tb⟩) r⟩
  intro i hi
  have all : i ∈ P ∪ Q ∪ T := by rw [union_assoc,full]; exact (mem_inter.mp hi).2
  exact (mem_union.mp all).elim
    (fun hp => mem_union_left _ (mem_union_left _ (mark (mem_inter.mpr ⟨(mem_inter.mp hi).1,hp⟩))))
    (fun ht => mem_union_right _ ht)

private theorem side_patch (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (cy : Contact G D K B v y) (cw : Contact G D K B v w)
    (hy : y ∈ B) (hw : w ∈ B) (yv : y ≠ v) (wv : w ≠ v) (yw : y ≠ w)
    (xb : Disjoint X B) (route : Six.Route G X a b) (l : G.Adj y a) (r : G.Adj b w) :
    Patched G K B X v g := by
  have no : v ∉ ({y,w} : Finset V) := by simp [Ne.symm yv,Ne.symm wv]
  obtain ⟨P,H,u,j,eq,dis,off,p,e,m,h⟩ := split_before s.tail no
    ⟨y,hy,mem_insert.mpr (.inl rfl)⟩
  rcases mem_insert.mp m with rfl | other
  · have wh : w ∈ H := (mem_union.mp (show w ∈ P ∪ H from eq.symm ▸ hw)).resolve_left
      (fun hp => Finset.disjoint_left.mp off hp (mem_insert_of_mem (mem_singleton_self _)))
    exact side_patch_ordered s side ng kd bound cy cw eq dis p e h wh yw xb route l r
  have jw := mem_singleton.mp other
  subst j
  have yh : y ∈ H := (mem_union.mp (show y ∈ P ∪ H from eq.symm ▸ hy)).resolve_left
    (fun hp => Finset.disjoint_left.mp off hp (mem_insert.mpr (.inl rfl)))
  exact side_patch_ordered s side ng kd bound cw cy eq dis p e h yh yw.symm xb route.back r.symm l.symm


variable [Fintype V]

/-- Patching the suffix through the chamber would put one of C's
    marks after its bad initial vertex, contradicting no_return. -/
private theorem side_no_patch (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (fs : F ⊆ D \ B)
    (ch : Chamber G F (K \ B) v L b)
    (xl : X ⊆ L) (pass : L ∩ (K \ B) ⊆ X) (patched : Patched G K B X v g) :
    False := by
  obtain ⟨W,ws,keep,xw,path⟩ := patched
  have xs := xl.trans (ch.inside.trans fs)
  have scope : W ⊆ insert g D := ws.trans (union_subset s.sub
    ((xs.trans sdiff_subset).trans (subset_insert ..)))
  have all : K ⊆ insert b W := by
    intro i hi
    by_cases m : i ∈ B
    · exact mem_insert_of_mem (keep (mem_inter.mpr ⟨hi,m⟩))
    have im := mem_sdiff.mpr (show i ∈ K ∧ i ∉ B from ⟨hi,m⟩)
    rcases mem_insert.mp (ch.marks im) with rfl | il
    · exact mem_insert_self ..
    exact mem_insert_of_mem (xw (pass (mem_inter.mpr ⟨il,im⟩)))
  by_cases eq : b = v
  · have sub : K ⊆ W := all.trans (insert_subset (eq.symm ▸ path.first) Subset.rfl)
    exact s.bad (end_of_route ng scope kd sub s.mem path)
  obtain ⟨P,ps,r⟩ := ch.tail
  obtain ⟨z,edge,q⟩ := drop_first r.back (Ne.symm eq)
  have sub : P.erase v ⊆ D \ B := by
    intro i hi
    obtain ⟨ne,hp⟩ := mem_erase.mp hi
    exact fs ((mem_insert.mp (mem_sdiff.mp (ps hp)).1).resolve_left ne)
  have off : Disjoint (P.erase v) W := by
    apply Finset.disjoint_left.mpr
    intro i hi iw
    rcases mem_union.mp (ws iw) with ib | ix
    · exact (mem_sdiff.mp (sub hi)).2 ib
    exact (mem_sdiff.mp (ps (mem_erase.mp hi).2)).2 (xl ix)
  obtain ⟨a,ha⟩ := ch.mark
  have ak := (mem_inter.mp ha).2
  have cover : K ⊆ P.erase v ∪ W :=
    all.trans (insert_subset (mem_union_left _ q.last) subset_union_right)
  have before : K \ W ⊆ C := by
    intro i hi
    obtain ⟨ik,iw⟩ := mem_sdiff.mp hi
    have ip := (mem_union.mp (cover ik)).resolve_right iw
    exact side.marks (mem_sdiff.mpr ⟨ik,(mem_sdiff.mp (sub ip)).2⟩)
  have new := suffix_of_split
    (union_subset ((sub.trans sdiff_subset).trans (subset_insert ..)) scope)
    cover off q.back edge.symm path s.mem s.bad
  have no := side.region.no_return new ng kd before side.clique
  exact Finset.disjoint_left.mp no (xw (pass ha))
    (mem_inter.mpr ⟨(mem_sdiff.mp ak).1,side.marks ak⟩)

/-- Change the outlet temporarily to a vertex of the old suffix.
    A second such contact would splice the two sides using just the
    marks inside the chamber. No dummy vertex is needed for this step. -/
private theorem side_chamber_small (s : Suffix G D K g B v) (side : Side G D K C B g)
    (ng : g ∉ D) (kd : K ⊆ D) (bound : Bound G D K g)
    (fs : F ⊆ D \ B) (piece : Piece G (D \ B) F)
    (clique : K3.Clique G (K \ B)) (ch : Chamber G F (K \ B) v L b) :
    InRegion G D C g := by
  have ls := ch.inside.trans fs
  have lc : L ⊆ C := fun a ha =>
    side.region.inherit_start (s.nonempty ng kd) (fun _ m _ => side.marks m)
      (fun _ h => s.lift ng kd fs h) ((ch.exactStarts a).mp ha)
  have contact {y a} (ha : a ∈ L) (e : G.Adj a y) : Contact G D K B v y := by
    obtain ⟨T,tf,pass,z,path,edge⟩ := (ch.exactStarts a).mp ha
    exact ⟨a,⟨T,tf.trans fs,pass,z,path,edge⟩,e⟩
  have outside (i) (hi : i ∈ insert g D) (a) (ha : a ∈ L) (e : G.Adj a i) :
      i ∈ insert v F ∨ i ∈ B ∧ i ≠ v := by
    by_cases eq : i = v
    · exact .inl (mem_insert.mpr (.inl eq))
    by_cases ib : i ∈ B
    · exact .inr ⟨ib,eq⟩
    have id : i ∈ D := (mem_insert.mp hi).resolve_left (fun h => ib (h.symm ▸ s.tail.last))
    exact .inl (mem_insert_of_mem (piece.closed a (ch.inside ha) i (mem_sdiff.mpr ⟨id,ib⟩) e))
  by_cases hit : ∃ y ∈ B, y ≠ v ∧ Hits G y L
  · obtain ⟨y,yb,yv,a,al,ya⟩ := hit
    have yn : y ∉ L := fun m => (mem_sdiff.mp (ls m)).2 yb
    obtain ⟨P,ps,pass,z,p,_⟩ := ch.visits a al
    have initial : OpenEnd G L (L ∩ (K \ B)) y z := ⟨P,ps,pass,a,p.back,ya.symm⟩
    obtain ⟨T,tl,tn,ok,bd⟩ := marked_boundary G ch.mark yn ⟨z,initial⟩
      (fun i hi _ j hj _ => clique i (mem_inter.mp hi).2 j (mem_inter.mp hj).2)
    have no {w x} (hw : w ∈ B) (wv : w ≠ v) (hx : x ∈ T) (e : G.Adj x w) : w = y := by
      by_contra wy
      obtain ⟨X,xl,kx,t,path,ty⟩ := ok x hx
      have xb : Disjoint X B :=
        Finset.disjoint_left.mpr fun _ m => (mem_sdiff.mp (ls (xl m))).2
      exact side_no_patch s side ng kd fs ch xl kx
        (side_patch s side ng kd bound (contact (tl hx) e) (contact al ya.symm)
          hw yb wv yv wy xb path e.symm ty)
    refine ⟨T,tl.trans lc,tn,?_⟩
    have small : fringe G T ∩ insert g D ⊆ insert b (fringe G T ∩ insert y L) := by
      intro i hi
      obtain ⟨fr,id⟩ := mem_inter.mp hi
      obtain ⟨_,x,hx,e⟩ := mem_fringe.mp fr
      by_cases il : i ∈ L
      · exact mem_insert_of_mem (mem_inter.mpr ⟨fr,mem_insert_of_mem il⟩)
      rcases outside i id x (tl hx) e with iv | ⟨ib,nv⟩
      · exact mem_insert.mpr (.inl (ch.only i (mem_fringe.mpr ⟨il,x,tl hx,e⟩) iv))
      exact mem_insert_of_mem (mem_inter.mpr ⟨fr,mem_insert.mpr (.inl (no ib nv hx e))⟩)
    exact (card_le_card small).trans ((card_insert_le ..).trans (by omega))
  obtain ⟨x,hx⟩ := ch.mark
  refine ⟨L,lc,⟨x,(mem_inter.mp hx).1⟩,?_⟩
  suffices small : fringe G L ∩ insert g D ⊆ {b} by
    exact (card_le_card small).trans (by simp)
  intro i hi
  obtain ⟨fr,id⟩ := mem_inter.mp hi
  obtain ⟨_,x,hx,e⟩ := mem_fringe.mp fr
  rcases outside i id x hx e with iv | ⟨ib,nv⟩
  · exact mem_singleton.mpr (ch.only i fr iv)
  exact (hit ⟨i,ib,nv,x,hx,e.symm⟩).elim


omit [Fintype V] in
/-- Cut at the first vertex outside C. If all the starts along the
    path lie in C up to that cut, the new suffix begins at a bad
    vertex and every mark left in the initial segment belongs to C. -/
private theorem Region.cut (u : Region G D K g C) (ng : g ∉ D)
    (yd : y ∈ D) (yc : y ∉ C) (hit : Hits G y C) :
    ∃ B v, Suffix G D K g B v ∧ K \ B ⊆ C := by
  obtain ⟨x,xc,yx⟩ := hit
  obtain ⟨X,xd,pass,z,p,edge⟩ := u.ends _ xc
  have yx' : y ∈ X := by
    by_contra no
    exact u.off _ ⟨insert y X,insert_subset yd xd,pass.trans (subset_insert ..),z,
      p.before no yx,edge⟩ yc ⟨x,xc,yx⟩
  have not_out : x ∉ D \ C := fun h => (mem_sdiff.mp h).2 xc
  obtain ⟨P,Q,w,v,eq,dis,off,r,e,hv,q⟩ := split_before p not_out
    ⟨y,yx',mem_sdiff.mpr ⟨yd,yc⟩⟩
  have pd : P ⊆ D := (show P ⊆ X from eq ▸ subset_union_left).trans xd
  have pc : P ⊆ C := by
    intro a ha
    by_contra no
    exact Finset.disjoint_left.mp off ha (mem_sdiff.mpr ⟨pd ha,no⟩)
  have bad : ¬OpenEnd G D K g v :=
    fun h => (mem_sdiff.mp hv).2 (u.close (pc r.last) e h)
  have gx : g ∉ P ∪ Q := fun m => ng (xd (eq ▸ m))
  have tail := q.after (show g ∉ Q from fun m => gx (mem_union_right _ m)) edge
  have same : P ∪ insert g Q = insert g X := by rw [union_insert,eq]
  have cover : K ⊆ P ∪ insert g Q := by rw [same]; exact pass.trans (subset_insert ..)
  have scope : P ∪ insert g Q ⊆ insert g D := by rw [same]; exact insert_subset_insert g xd
  refine ⟨_,_,suffix_of_split scope cover
    (disjoint_insert_right.mpr ⟨fun m => gx (mem_union_left _ m),dis⟩)
    r e tail (mem_sdiff.mp hv).1 bad,?_⟩
  intro a ha
  exact pc ((mem_union.mp (cover (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2)

/-- For a proper component, splitting at the first departure fixes
    exactly the marks on this side. A single chamber calculation
    suffices, without minimizing across components. -/
private theorem Region.solve (u : Region G D K g C)
    (hd : (G.induce (D : Set V)).Connected) (kd : K ⊆ D) (ne : K.Nonempty)
    (ng : g ∉ D) (bound : Bound G D K g) : InRegion G D C g := by
  by_cases outside : ∃ x ∈ K, OpenEnd G D K g x ∧ x ∉ C
  · have cl := u.clique bound outside
    by_cases touch : ∃ y ∈ D, y ∉ C ∧ Hits G y C
    · obtain ⟨y,yd,yc,hit⟩ := touch
      obtain ⟨B,v,s,all⟩ := u.cut ng yd yc hit
      have away := u.no_return s ng kd all cl
      have side : Side G D K C B g := ⟨u,all,away,cl⟩
      obtain ⟨x,X,xs,pass,z,p,e⟩ := s.start
      have conn : (G.induce (X : Set V)).Connected := by
        obtain ⟨_,path,rfl,_,_⟩ := p
        exact K3.shortfall_path_connected path
      obtain ⟨F,xf,piece⟩ := piece_over_connected conn xs
      have vf : v ∉ F := fun h => (mem_sdiff.mp (piece.sub h)).2 s.tail.first
      have clique : K3.Clique G (K \ B) :=
        fun i hi j hj => cl i (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,all hi⟩)
          j (mem_inter.mpr ⟨(mem_sdiff.mp hj).1,all hj⟩)
      obtain ⟨L,b,ch⟩ := clique_chamber G piece.connected (pass.trans xf)
        (s.nonempty ng kd) clique vf ⟨z,xf p.last,e.symm⟩
      exact side_chamber_small s side ng kd bound piece.sub piece clique ch
    refine ⟨C,Subset.rfl,u.ne,?_⟩
    suffices sub : fringe G C ∩ insert g D ⊆ {g} by
      exact (card_le_card sub).trans (by simp)
    intro y hy
    obtain ⟨fr,mem⟩ := mem_inter.mp hy
    rcases mem_insert.mp mem with rfl | yd
    · exact mem_singleton_self _
    obtain ⟨yc,x,xc,e⟩ := mem_fringe.mp fr
    exact (touch ⟨y,yd,yc,x,xc,e.symm⟩).elim
  have marks : ∀ x ∈ K, OpenEnd G D K g x → x ∈ C := by
    intro x xk ok
    by_contra no
    exact outside ⟨x,xk,ok,no⟩
  obtain ⟨a,ha⟩ := u.ne
  obtain ⟨L,_,ln,ends,small⟩ := marked_boundary_two G hd kd ne ng ⟨a,u.ends _ ha⟩ bound
  exact ⟨L,fun x hx => u.inherit_start ne marks (fun _ h => h) (ends x hx),ln,small⟩

end BoundaryTwo

/-- The two-vertex boundary can be found inside each nonempty union
    of components of the feasible-start graph, including any single
    component. The counted ambient set contains the prescribed exit. -/
theorem marked_boundary_two_piece {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) {D K L : Finset V} {g : V}
    (hd : (G.induce (D : Set V)).Connected) (kd : K ⊆ D) (ne : K.Nonempty)
    (ng : g ∉ D)
    (bound : ∀ J ⊆ K, Stable G J → (∀ x ∈ J, OpenEnd G D K g x) → J.card ≤ 2)
    (ls : L ⊆ D) (neL : L.Nonempty)
    (feas : ∀ x ∈ L, OpenEnd G D K g x)
    (closed : ∀ x ∈ L, ∀ y, OpenEnd G D K g y → G.Adj x y → y ∈ L) :
    ∃ B ⊆ L, B.Nonempty ∧ (fringe G B ∩ insert g D).card ≤ 2 := by
  have reg : BoundaryTwo.Region G D K g L :=
    ⟨ls,neL,feas,fun y ok no ⟨x,hx,e⟩ => no (closed x hx y ok e.symm)⟩
  exact reg.solve hd kd ne ng bound

end Wow199.Fan
