import PrescribedPaths.FiveTight

/- CliqueEnds -/
section
/- Clique fragments at the next equality. Their smallest subfragments
   have a useful uncrossing property. The end vertices for a traversal
   of a missed clique can be specified by any two distinct roots. -/
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B J D R S Y I H : Finset V} {a b x y w u : V} {k n : ℕ} {p : ℕ → V}

noncomputable def closedSet (G : SimpleGraph V) (A : Finset V) := A ∪ fringe G A

theorem mem_closedSet : x ∈ closedSet G A ↔ x ∈ A ∨ ∃ v ∈ A, G.Adj v x := by
  rw [closedSet,mem_union,mem_fringe]
  tauto

theorem closedSet_mono (G : SimpleGraph V) (sub : A ⊆ B) : closedSet G A ⊆ closedSet G B := by
  intro v hv
  rcases mem_closedSet.mp hv with h | ⟨x,hx,e⟩
  · exact mem_closedSet.mpr (.inl (sub h))
  exact mem_closedSet.mpr (.inr ⟨x,sub hx,e⟩)

theorem closedSet_card (G : SimpleGraph V) (A : Finset V) :
    (closedSet G A).card = A.card + (fringe G A).card :=
  card_union_of_disjoint (Finset.disjoint_right.mpr fun _ h => (mem_fringe.mp h).1)

theorem closedSet_union (G : SimpleGraph V) (A B : Finset V) :
    closedSet G (A ∪ B) = closedSet G A ∪ closedSet G B := by
  apply Finset.Subset.antisymm _ (union_subset (closedSet_mono G subset_union_left)
    (closedSet_mono G subset_union_right))
  intro v hv
  rcases mem_closedSet.mp hv with h | ⟨x,hx,e⟩
  · exact union_subset_union (subset_union_left (s₂ := fringe G A))
      (subset_union_left (s₂ := fringe G B)) h
  rcases mem_union.mp hx with a | b
  · exact mem_union_left _ (mem_closedSet.mpr (.inr ⟨_,a,e⟩))
  exact mem_union_right _ (mem_closedSet.mpr (.inr ⟨_,b,e⟩))

theorem fringe_submodular (G : SimpleGraph V) (A B : Finset V) :
    (fringe G (A ∩ B)).card + (fringe G (A ∪ B)).card ≤
      (fringe G A).card + (fringe G B).card := by
  have sub : closedSet G (A ∩ B) ⊆ closedSet G A ∩ closedSet G B :=
    subset_inter (closedSet_mono G inter_subset_left) (closedSet_mono G inter_subset_right)
  have h := Nat.add_le_add_left (card_le_card sub) (closedSet G (A ∪ B)).card
  nth_rw 2 [closedSet_union] at h
  rw [card_union_add_card_inter,closedSet_card,closedSet_card,
    closedSet_card,closedSet_card] at h
  have := card_union_add_card_inter A B
  omega

theorem fringe_lower (hs : CutBound G k) (ne : A.Nonempty) (out : y ∉ closedSet G A) :
    k ≤ (fringe G A).card := by
  obtain ⟨v,hv⟩ := ne
  obtain ⟨ny,nf⟩ := notMem_union.mp out
  apply hs
  refine closed_cut hv ny (fun h => (mem_fringe.mp h).1 hv) nf ?_
  intro x hx t e
  by_cases h : t ∈ A
  · exact .inl h
  exact .inr (mem_fringe.mpr ⟨h,x,hx,e⟩)

theorem clique_pair_route (hs : CutBound G k)
    (cl : K3.Clique G A) (sz : (fringe G A).card = k)
    (out : y ∉ closedSet G A)
    (ha : a ∈ fringe G A) (hb : b ∈ fringe G A) (ne : a ≠ b) :
    ∃ v t, G.Adj a v ∧ Six.Route G A v t ∧ G.Adj t b := by
  obtain ⟨_,v,hv,e⟩ := mem_fringe.mp ha
  obtain ⟨_,t,ht,d⟩ := mem_fringe.mp hb
  by_cases pair : ∃ x ∈ A, ∃ z ∈ A, G.Adj a x ∧ G.Adj z b ∧ x ≠ z
  · obtain ⟨x,hx,z,hz,ax,zb,nz⟩ := pair
    exact ⟨x,z,ax,Budget.clique_ends cl hx hz nz,zb⟩
  have eq : v = t := by_contra fun h => pair ⟨_,hv,_,ht,e.symm,d,h⟩
  subst t
  by_cases unit : A = {v}
  · rw [unit]
    exact ⟨v,v,e.symm,Six.Route.one _ _,d⟩
  have hn : (A.erase v).Nonempty := by
    by_contra h
    apply unit
    exact Finset.Subset.antisymm (fun x hx => mem_singleton.mpr
      (by_contra fun n => h ⟨x,mem_erase.mpr ⟨n,hx⟩⟩)) (singleton_subset_iff.mpr hv)
  have low := fringe_lower hs hn (fun h => out (closedSet_mono G (erase_subset v A) h))
  have sub : fringe G (A.erase v) ⊆ insert v (((fringe G A).erase a).erase b) := by
    intro x hx
    obtain ⟨away,z,hz,zx⟩ := mem_fringe.mp hx
    obtain ⟨n,ha'⟩ := mem_erase.mp hz
    by_cases h : x = v
    · exact mem_insert.mpr (.inl h)
    have af : x ∈ fringe G A :=
      mem_fringe.mpr ⟨fun g => away (mem_erase.mpr ⟨h,g⟩),z,ha',zx⟩
    have xa : x ≠ a := by
      rintro rfl
      exact pair ⟨z,ha',v,hv,zx.symm,d,n⟩
    have xb : x ≠ b := by
      rintro rfl
      exact pair ⟨v,hv,z,ha',e.symm,zx,n.symm⟩
    exact mem_insert_of_mem (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,af⟩⟩)
  have h := (low.trans (card_le_card sub)).trans (card_insert_le ..)
  have h₁ := card_erase_add_one ha
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩)
  omega

/-- An inclusion-minimal nonempty side of boundary size k inside a clique. -/
structure EndClique (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop where
  nonempty : A.Nonempty
  clique : K3.Clique G A
  size : (fringe G A).card = k
  minimal : ∀ D ⊆ A, D.Nonempty → (fringe G D).card = k → A ⊆ D

theorem find_end_clique (ne : R.Nonempty) (cl : K3.Clique G R)
    (sz : (fringe G R).card = k) : ∃ A ⊆ R, EndClique G k A := by
  classical
  let T := R.powerset.filter fun B => B.Nonempty ∧ (fringe G B).card = k
  have yes : R ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,sz⟩
  obtain ⟨A,hA,best⟩ := exists_min_image T Finset.card ⟨_,yes⟩
  obtain ⟨sub,ha,eq⟩ := mem_filter.mp hA
  have ar := mem_powerset.mp sub
  refine ⟨A,ar,ha,fun x hx y hy => cl x (ar hx) y (ar hy),eq,?_⟩
  intro D hd dn he
  have h := best D (mem_filter.mpr ⟨mem_powerset.mpr (hd.trans ar),dn,he⟩)
  exact (eq_of_subset_of_card_le hd h).symm.subset

theorem EndClique.uncross (h : EndClique G k A) (hs : CutBound G k)
    (other : (fringe G B).card = k) (out : y ∉ closedSet G (A ∪ B))
    (meet : (A ∩ B).Nonempty) : A ⊆ B := by
  have ib : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have both := fringe_lower hs meet (fun hx => out (closedSet_mono G ib hx))
  have un := fringe_lower hs (meet.mono ib) out
  have bound := fringe_submodular G A B
  rw [h.size,other] at bound
  exact (h.minimal _ inter_subset_left meet (by omega)).trans inter_subset_right

theorem EndClique.disjoint_of_not_subset (h : EndClique G k A) (hs : CutBound G k)
    (cl : K3.Clique G B) (other : (fringe G B).card = k)
    (far : Apart G J A) (large : k < J.card) (miss : ¬A ⊆ B) : Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra ne
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  have ex : ∃ y ∈ J, y ∉ fringe G B := by
    by_contra! all
    exact large.not_ge ((card_le_card (show J ⊆ fringe G B from fun _ hx => all _ hx)).trans other.le)
  obtain ⟨y,hy,out⟩ := ex
  refine miss (h.uncross hs other (y := y) ?_ ⟨_,hx⟩)
  rw [closedSet_union]
  have ya := Finset.disjoint_left.mp far.1 hy
  have yb : y ∉ B := fun p => far.2 _ hy _ xa (cl _ p _ xb (fun e => ya (e.symm ▸ xa)))
  exact notMem_union.mpr ⟨fun a => (mem_closedSet.mp a).elim ya
    (fun ⟨_,v,e⟩ => far.2 _ hy _ v e.symm),notMem_union.mpr ⟨yb,out⟩⟩

end Wow199

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {A R S Y I H : Finset V}

theorem Configuration.end_at_five_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T, Stable G T → T.card ≤ k+5) :
    ∃ A ⊆ R, EndClique G k A ∧
      (∃ J, Apart G J A ∧ Stable G J ∧ k+4 ≤ J.card) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
        ∃ v a, G.Adj s v ∧ Six.Route G R v a ∧ G.Adj a t := by
  obtain ⟨cl,sz,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  rw [d.real] at sz
  obtain ⟨A,sub,endA⟩ := find_end_clique d.exterior cl sz
  obtain ⟨J,jy,st,low⟩ := d.gain_four_max hp hc hk hs ht
  have ap : Apart G J A :=
    ⟨d.split.1.mono jy sub, fun _ h _ g => d.split.2 _ (jy h) _ (sub g)⟩
  refine ⟨A,sub,endA,⟨J,ap,st,(Nat.add_le_add_right d.wide 4).trans low⟩,?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by omega)
  have nx : x ∉ closedSet G R := by
    rw [closedSet,← d.real]
    exact notMem_union.mpr ⟨Finset.disjoint_left.mp d.split.1 (jy hx),
      Finset.disjoint_left.mp d.left (jy hx)⟩
  rw [d.real]
  exact fun _ a _ b ne => clique_pair_route hs cl sz nx a b ne

theorem Configuration.end_at_five (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T, Stable G T → T.card ≤ k+5) :
    ∃ A ⊆ R, EndClique G k A ∧
      (∃ J, Apart G J A ∧ Stable G J ∧ k+4 ≤ J.card) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
        ∃ v a, G.Adj s v ∧ Six.Route G R v a ∧ G.Adj a t :=
  Configuration.end_at_five_max d (MaxLine.ofLong hp) hc hk hs ht ha

/-- For a minimal clique side of boundary size k, prescribing one member forces
    every member on a longest path through that point. -/
theorem EndClique.forced_max (c : EndClique G k A)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T, Stable G T → T.card ≤ k+5) (hw : w ∈ A)
    (hp : MaxLine G w p n) : ∀ v ∈ A, On p n v := by
  intro v hv
  by_contra off
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece_max hp off (by omega : 0 < k) hs ht
  obtain ⟨_,sz,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  rw [d.real] at sz
  have out : ∃ y ∈ Y, y ∉ fringe G A := by
    obtain ⟨K,sub,_,h⟩ := d.gain_four_max hp hc hk hs ht
    by_contra! all
    have cap := card_le_card (show K ⊆ fringe G A from fun _ g => all _ (sub g))
    rw [c.size] at cap
    have := d.wide
    omega
  obtain ⟨y,hy,away⟩ := out
  have yr := Finset.disjoint_left.mp d.split.1 hy
  have ya : y ∉ A := by
    intro h
    exact d.split.2 _ hy _ d.outside (c.clique _ h _ hv (fun e => yr (e.symm ▸ d.outside)))
  have free : y ∉ closedSet G (A ∪ R) := by
    rw [closedSet_union]
    change y ∉ (A ∪ fringe G A) ∪ (R ∪ fringe G R)
    rw [← d.real]
    exact notMem_union.mpr ⟨notMem_union.mpr ⟨ya,away⟩,
      notMem_union.mpr ⟨yr,Finset.disjoint_left.mp d.left hy⟩⟩
  exact d.missed _ (c.uncross hs sz free ⟨v,mem_inter.mpr ⟨hv,d.outside⟩⟩ hw) hp.root

theorem EndClique.forced (c : EndClique G k A)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T, Stable G T → T.card ≤ k+5) (hw : w ∈ A)
    (hp : Long G w p n) : ∀ v ∈ A, On p n v :=
  EndClique.forced_max c hc hk hs ht ha hw (MaxLine.ofLong hp)

end Wow199

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A : Finset V} {s x y : V} {k : ℕ}

theorem EndClique.two (c : EndClique G k A) (hs : CutBound G k)
    (out : y ∉ closedSet G A) (hx : x ∈ A) (big : 1 < A.card)
    (contact : s ∈ fringe G A) : ∃ v ∈ A, v ≠ x ∧ G.Adj v s := by
  have non : (A.erase x).Nonempty := by
    rw [← card_pos,card_erase_of_mem hx]
    omega
  have lo := fringe_lower hs non (fun h => out (closedSet_mono G (erase_subset x A) h))
  have strict : k < (fringe G (A.erase x)).card := by
    refine lt_of_le_of_ne lo ?_
    intro e
    exact notMem_erase _ _ (c.minimal _ (erase_subset x A) non e.symm hx)
  by_contra no
  have sub : fringe G (A.erase x) ⊆ insert x ((fringe G A).erase s) := by
    intro v hv
    by_cases h : v = x
    · exact mem_insert.mpr (.inl h)
    obtain ⟨n,z,hz,e⟩ := mem_fringe.mp hv
    obtain ⟨ne,za⟩ := mem_erase.mp hz
    have vs : v ≠ s := fun eq => no ⟨_,za,ne,eq ▸ e⟩
    exact mem_insert_of_mem (mem_erase.mpr ⟨vs,
      mem_fringe.mpr ⟨fun g => n (mem_erase.mpr ⟨h,g⟩),z,za,e⟩⟩)
  have upper := (card_le_card sub).trans (card_insert_le ..)
  rw [card_erase_add_one contact,c.size] at upper
  omega

variable [DecidableRel G.Adj]

/-- Two disjoint minimal clique fragments are necessary at k+5.
    Each is anticomplete to an independent set of size at least k+4. -/
theorem two_ends_at_five (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (no : ¬Trace G) :
    ∃ A B, EndClique G k A ∧ EndClique G k B ∧ Disjoint A B ∧
      (∃ J, Apart G J A ∧ Stable G J ∧ k+4 ≤ J.card) ∧
      (∃ K, Apart G K B ∧ Stable G K ∧ k+4 ≤ K.card) := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,b⟩ := barrier_at hc (by omega : 0 < k) hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside (by omega : 0 < k) hs ht
  obtain ⟨A,_,a,ja,_⟩ := d.end_at_five b.path hc hk hs ht ha
  obtain ⟨x,hx⟩ := a.nonempty
  obtain ⟨q,m,v,b'⟩ := barrier_at hc (by omega : 0 < k) hs ht no x
  obtain ⟨R',S',Y',I',H',d'⟩ := necessary_piece b'.path b'.outside (by omega : 0 < k) hs ht
  obtain ⟨B,sub,e,jb,_⟩ := d'.end_at_five b'.path hc hk hs ht ha
  have forced := a.forced hc hk hs ht ha hx b'.path
  refine ⟨A,B,a,e,Finset.disjoint_left.mpr ?_,ja,jb⟩
  exact fun _ hy hy' => d'.missed _ (sub hy') (forced _ hy)

theorem trace_at_five_intersecting (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (meet : ∀ A B, EndClique G k A → EndClique G k B → ¬Disjoint A B) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨A,B,a,b,dis,_⟩ := two_ends_at_five hc four hs ht ha no
  exact meet A B a b dis

end Wow199

end

/- Markers -/
section
/- Prescribing a collection of vertices simultaneously. On a maximal
   support the first omitted terminal lies in a clique, so the closure
   through that clique can retain the terminal even when some points
   of the old path are deliberately omitted. -/
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {u v w x y : V} {p q : ℕ → V} {A B R S Y I H M : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem MaxLine.reroot (h : MaxLine G w p n) (hv : On p n v) : MaxLine G v p n :=
  ⟨h.toLine,hv,h.limit⟩

def Passes (G : SimpleGraph V) (M : Finset V) : Prop :=
  ∃ p n, Line G p n ∧ ∀ x ∈ M, On p n x

noncomputable def candidates (G : SimpleGraph V) (k : ℕ) : Finset V := by
  classical
  exact univ.filter fun x => ∃ A, EndClique G k A ∧ x ∈ A

theorem mem_candidates : x ∈ candidates G k ↔ ∃ A, EndClique G k A ∧ x ∈ A := by
  classical
  simp [candidates]

omit [Fintype V] [DecidableEq V] in
theorem Passes.mono (h : Passes G B) (sub : A ⊆ B) : Passes G A := by
  obtain ⟨p,n,l,c⟩ := h
  exact ⟨p,n,l,fun _ g => c _ (sub g)⟩

omit [Fintype V] [DecidableEq V] in
theorem Passes.point (G : SimpleGraph V) (x : V) : Passes G {x} :=
  ⟨fun _ => x,0,⟨by intros; omega,by intros; omega⟩,
    fun _ h => ⟨0,le_rfl,(mem_singleton.mp h).symm⟩⟩

omit [DecidableEq V] in
theorem Passes.maximal (h : Passes G M) :
    ∃ w p n, MaxLine G w p n ∧ ∀ x ∈ M, On p n x := by
  obtain ⟨p,n,l,c⟩ := h
  obtain ⟨q,m,hq,sub⟩ := MaxLine.extend l (w := p 0) ⟨0,Nat.zero_le _,rfl⟩
  exact ⟨_,_,_,hq,fun _ g => sub _ (c _ g)⟩

structure MinimalMiss (G : SimpleGraph V) (k : ℕ) (M : Finset V) : Prop where
  sub : M ⊆ candidates G k
  blocked : ¬ Passes G M
  remove : ∀ u ∈ M, Passes G (M.erase u)

theorem MinimalMiss.nonempty (a : MinimalMiss G k M) (hc : G.Connected) : M.Nonempty := by
  obtain ⟨x⟩ := hc.nonempty
  by_contra! h
  exact a.blocked ((Passes.point G x).mono (by rw [h]; exact empty_subset _))

theorem MinimalMiss.choose (a : MinimalMiss G k M) (hu : u ∈ M) :
    ∃ w p n, MaxLine G w p n ∧ ¬On p n u ∧ ∀ v ∈ M.erase u, On p n v := by
  obtain ⟨w,p,n,hp,all⟩ := (a.remove _ hu).maximal
  refine ⟨w,p,n,hp,?_,all⟩
  intro h
  refine a.blocked ⟨p,n,hp.toLine,?_⟩
  intro v hv
  by_cases e : v = u
  · exact e.symm ▸ h
  exact all _ (mem_erase.mpr ⟨e,hv⟩)

variable [DecidableRel G.Adj]

theorem trace_iff_candidates (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) :
    Trace G ↔ Passes G (candidates G k) := by
  constructor
  · intro tr
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨p,n,hp⟩ := Long.exists_path G x
    exact ⟨p,n,hp.toLine,fun y _ => long_spans tr hp y⟩
  intro hit
  obtain ⟨w,p,n,hp,all⟩ := hit.maximal
  apply hp.toLine.ham
  intro u
  by_contra no
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece_max hp no (by omega : 0 < k) hs ht
  obtain ⟨J,sub,e,_⟩ := d.end_at_five_max hp hc hk hs ht ha
  obtain ⟨v,hv⟩ := e.nonempty
  exact d.missed v (sub hv) (all v (mem_candidates.mpr ⟨J,e,hv⟩))

theorem minimal_miss_of_no_trace (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (no : ¬Trace G) : ∃ M, MinimalMiss G k M := by
  classical
  let F := (candidates G k).powerset.filter (fun M => ¬Passes G M)
  have yes : candidates G k ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),mt (trace_iff_candidates hc hk hs ht ha).mpr no⟩
  obtain ⟨M,h,best⟩ := F.exists_min_image Finset.card ⟨_,yes⟩
  obtain ⟨sub,blocked⟩ := mem_filter.mp h
  have inside := mem_powerset.mp sub
  refine ⟨M,inside,blocked,?_⟩
  intro u hu
  by_contra fail
  have up := best (M.erase u)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset u M).trans inside),fail⟩)
  have := card_erase_add_one hu
  omega

theorem MinimalMiss.separate (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (c : EndClique G k A) (d : EndClique G k B)
    (hu : u ∈ M) (hv : v ∈ M) (au : u ∈ A) (bv : v ∈ B) (ne : v ≠ u) :
    Disjoint A B := by
  obtain ⟨w,p,n,hp,out,rest⟩ := a.choose hu
  have onB := d.forced_max hc hk hs ht ha bv (hp.reroot (rest v (mem_erase.mpr ⟨ne,hv⟩)))
  refine Finset.disjoint_left.mpr ?_
  intro x hx g
  exact out (c.forced_max hc hk hs ht ha hx (hp.reroot (onB _ g)) u au)

/-- Every omitted terminal has a witness covering the others. Any
    distinct terminal in the same clique would have forced this one. -/
theorem MinimalMiss.witness (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) (hu : u ∈ M) :
    ∃ w p n R S Y I H, MaxLine G w p n ∧ Configuration G p n k u R S Y I H ∧
      (∀ v ∈ M.erase u, On p n v) ∧
      K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+4 ∧
      (∃ A ⊆ R, EndClique G k A ∧ u ∈ A) ∧
      (∃ q, Reach G p n q ∧ Alpha.Crossing G q n S) := by
  obtain ⟨w,p,n,hp,out,rest⟩ := a.choose hu
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece_max hp out (by omega : 0 < k) hs ht
  obtain ⟨cl,sz,eq,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  obtain ⟨A,c,au⟩ := mem_candidates.mp (a.sub hu)
  refine ⟨w,p,n,R,S,Y,I,H,hp,d,rest,cl,sz,eq,⟨A,?_,c,au⟩,
    d.cross_at_five_max hp hc hk hs ht ha⟩
  intro x hx
  rcases d.cover x with h | h | h
  · have ne : x ≠ u := fun e => Finset.disjoint_left.mp d.split.1 h (e.symm ▸ d.outside)
    exact (d.split.2 x h _ d.outside (c.clique _ hx _ au ne)).elim
  · exact (out (c.forced_max hc hk hs ht ha hx (hp.reroot (d.onPath _ h)) _ au)).elim
  exact h

end Wow199

namespace Wow199
open Alpha.Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {u v w x y : V} {p q : ℕ → V} {A B R S Y I H M : Finset V}
  {a b : Option V} {L : Finset (Option V)}

def TerminalBlock (G : SimpleGraph V) (R S M : Finset V) : Prop :=
  ∀ L : Finset (Option V), insert none ((S ∪ M).image some) ⊆ L → Disjoint L (R.image some) →
    ∀ a ∈ insert none (S.image some), ∀ b ∈ insert none (S.image some),
      Six.Route (K3.plus G) L a b → False

theorem cycle_passes (r : Six.Route (K3.plus G) L a b)
    (len : 3 ≤ L.card) (edge : (K3.plus G).Adj b a)
    (z : none ∈ L) (sub : ∀ v ∈ M, some v ∈ L) : Passes G M := by
  obtain ⟨l,hl,rfl,first,last⟩ := r
  have cycle : K3.CycleList (K3.plus G) l := by
    rw [List.toFinset_card_of_nodup hl.2.1] at len
    refine ⟨len,hl,?_⟩
    intro x y h
    rw [Option.some.inj (h.1.symm.trans first),Option.some.inj (h.2.symm.trans last)]
    exact edge
  obtain ⟨q,hq,perm⟩ := open_loop cycle (List.mem_toFinset.mp z)
  obtain ⟨p,n,line,mem⟩ := line_of_list hq
  refine ⟨p,n,line,?_⟩
  intro v hv
  apply (mem v).mpr
  simpa using perm.mem_iff.mpr (List.mem_toFinset.mp (sub v hv))

omit [Fintype V] in
private theorem extend_clique (cl : K3.Clique G R)
    (hit : ∀ s ∈ S, Hits G s R)
    (pair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      ∃ v z, G.Adj s v ∧ Six.Route G R v z ∧ G.Adj z t)
    (ha : a ∈ insert none (S.image some)) (hb : b ∈ insert none (S.image some))
    (ne : a ≠ b) :
    ∃ v z, (K3.plus G).Adj a (some v) ∧ Six.Route G R v z ∧ (K3.plus G).Adj (some z) b := by
  rcases mem_insert.mp ha with rfl | g
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp ((mem_insert.mp hb).resolve_left ne.symm)
    obtain ⟨v,hv,e⟩ := hit s hs
    obtain ⟨t,r⟩ := Arm.clique_rooted cl hv
    exact ⟨t,v,trivial,r.back,e.symm⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp g
  rcases mem_insert.mp hb with rfl | g
  · obtain ⟨v,hv,e⟩ := hit s hs
    obtain ⟨t,r⟩ := Arm.clique_rooted cl hv
    exact ⟨v,t,e,r,trivial⟩
  obtain ⟨t,ht,rfl⟩ := mem_image.mp g
  exact pair s hs t ht (fun h => ne (congrArg some h))

theorem forbidden_of_clique (no : ¬Passes G M) (cover : M ⊆ S ∪ A ∪ R)
    (cl : K3.Clique G R) (size : 2 ≤ S.card) (hit : ∀ s ∈ S, Hits G s R)
    (pair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      ∃ v z, G.Adj s v ∧ Six.Route G R v z ∧ G.Adj z t) :
    TerminalBlock G R S A := by
  intro L sub dis a ha b hb path
  have z := sub (mem_insert_self ..)
  have len : 3 ≤ L.card := by
    have h := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V)] at h
    have u := card_le_card (show S ⊆ S ∪ A from subset_union_left)
    omega
  have ne : a ≠ b := by
    obtain ⟨q,hq,rfl,first,last⟩ := path
    rw [List.toFinset_card_of_nodup hq.2.1] at len
    exact K3.shortfall_ends_ne hq.2.1 (by omega) ⟨first,last⟩
  obtain ⟨v,t,e,r,f⟩ := extend_clique cl hit pair hb ha ne.symm
  apply no
  refine cycle_passes (path.join (through r) dis e) (len.trans (card_le_card subset_union_left))
    f (mem_union_left _ z) ?_
  intro x hx
  rcases mem_union.mp (cover hx) with h | h
  · exact mem_union_left _ (sub (mem_insert_of_mem (mem_image_of_mem some h)))
  exact mem_union_right _ (mem_image_of_mem some h)

variable [DecidableRel G.Adj]

theorem MinimalMiss.cross_block (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) (hu : u ∈ M) :
    ∃ w p n R S Y I H, MaxLine G w p n ∧ Configuration G p n k u R S Y I H ∧
      (∀ v ∈ M.erase u, On p n v) ∧
      K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+4 ∧
      (∃ A ⊆ R, EndClique G k A ∧ u ∈ A) ∧
      TerminalBlock G R S (M ∩ Y) ∧
      (∃ q, Reach G p n q ∧ Alpha.Crossing G q n S) := by
  obtain ⟨w,p,n,R,S,Y,I,H,hp,d,rest,cl,sz,eq,crossA,cross⟩ :=
    a.witness hc hk hs ht ha hu
  obtain ⟨_,_,_,_,pair⟩ := d.end_at_five_max hp hc hk hs ht ha
  refine ⟨w,p,n,R,S,Y,I,H,hp,d,rest,cl,sz,eq,crossA,?_,cross⟩
  apply forbidden_of_clique a.blocked _ cl (by omega) d.hit pair
  intro x hx
  rcases d.cover x with h | h | h
  · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,h⟩))
  · exact mem_union_left _ (mem_union_left _ h)
  exact mem_union_right _ h

end Wow199

end

/- MarkCuts -/
section
/- A chord from the first position to beyond a separator divides a
   run into two intervals, each of which must contain a prescribed
   point. Only the required vertices need to be retained. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Road
namespace Wow199

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {k n i j r s t : ℕ} {p : ℕ → V} {R S Y M A B : Finset V} {x y : V}

structure MarkedOrder (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (R S M : Finset V) : Prop where
  line : Line G p n
  pass : ∀ v ∈ S ∪ M, On p n v
  avoid : ∀ v ∈ R, ¬On p n v
  forbid : TerminalBlock G R S M

namespace MarkedOrder

theorem dis (l : Line G p n) (st : s < t) (sn : s ≤ n) (jn : j ≤ n) :
    Disjoint (block p i s) (block p t j) := by
  refine Finset.disjoint_left.mpr ?_
  intro v h g
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨w,hw,e⟩ := mem_image.mp g
  obtain ⟨_,us⟩ := mem_Icc.mp hu
  obtain ⟨tw,wj⟩ := mem_Icc.mp hw
  have := l.inj (wj.trans jn) (us.trans sn) e
  omega

theorem window (d : MarkedOrder G p n R S M)
    (path : Six.Route G A x y) (xs : x ∈ S)
    (sub : ∀ v ∈ A, On p n v) (cover : S ∪ M ⊆ A) : False := by
  have lifted := (through path).after (u := none) (by simp) (by trivial)
  refine d.forbid _ (insert_subset_insert none (image_subset_image cover)) ?_
    _ (mem_insert_of_mem (mem_image_of_mem _ xs)) _ (mem_insert_self ..) lifted
  refine disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr ?_⟩
  exact Finset.disjoint_left.mpr fun v hv hr => d.avoid _ hr (sub v hv)

theorem split (d : MarkedOrder G p n R S M)
    (path : Six.Route G A x y) (xs : x ∈ S)
    (sub : ∀ v ∈ A, On p n v) (lt : i < j) (jn : j ≤ n)
    (before : A = block p 0 i) (js : p j ∈ S) (cover : S ∪ M ⊆ A ∪ block p j n) : False := by
  have cap := (through path).after (u := none) (by simp) (by trivial)
  have disj : Disjoint A (block p j n) := by rw [before]; exact dis d.line lt (lt.le.trans jn) le_rfl
  have both := cap.join (through (block_route d.line jn le_rfl).back)
    (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr disj⟩)
    (by trivial)
  rw [insert_union,← image_union] at both
  refine d.forbid _ (insert_subset_insert none (image_subset_image cover)) ?_
    _ (mem_insert_of_mem (mem_image_of_mem _ xs)) _ (mem_insert_of_mem (mem_image_of_mem _ js)) both
  refine disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr ?_⟩
  exact Finset.disjoint_left.mpr fun v hv hr =>
    d.avoid _ hr ((mem_union.mp hv).elim (sub v) (block_on le_rfl))

theorem close_arc (l : Line G p n) (ri : r < i) (hn : i ≤ n)
    (e : G.Adj (p 0) (p i)) : Six.Route G (block p 0 i) (p r) (p (r+1)) := by
  have a := (block_route l (Nat.zero_le r) (ri.le.trans hn)).back
  have b := (block_route l ri hn).back
  have split : block p 0 r ∪ block p (r+1) i = block p 0 i := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with h | h <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp h <;>
        obtain ⟨a,b⟩ := mem_Icc.mp ht <;> exact block_mem (Nat.zero_le _) (by omega)
    intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rcases le_or_gt t r with h | h
    · exact mem_union_left _ (block_mem (Nat.zero_le _) h)
    exact mem_union_right _ (block_mem h (mem_Icc.mp ht).2)
  rw [← split]
  exact a.join b (dis l (Nat.lt_succ_self _) (ri.le.trans hn) hn) e

/-- The vertex before a dropped interval either is an old root or
    can be reached as the end of a circuit containing an old root. -/
theorem initial (d : MarkedOrder G p n R S M) (hn : i ≤ n) (hi : p i ∈ insert (p t) S)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (e : G.Adj (p 0) (p t)) :
    ∃ x ∈ S, ∃ y, Six.Route G (block p 0 i) x y := by
  rcases mem_insert.mp hi with h | h
  · have eq := d.line.inj hn tn h
    subst i
    exact ⟨_,sr,_,close_arc d.line rt tn e⟩
  exact ⟨_,h,_,(block_route d.line (Nat.zero_le i) hn).back⟩

theorem between (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (e : G.Adj (p 0) (p t))
    (ij : i < j) (jn : j ≤ n)
    (hi : p i ∈ insert (p t) S) (hj : p j ∈ insert (p t) S) :
    ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M := by
  by_contra no
  have cover : S ∪ M ⊆ block p 0 i ∪ block p j n := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := d.pass _ h
    rcases le_or_gt a i with z | z
    · exact mem_union_left _ (block_mem (Nat.zero_le _) z)
    exact mem_union_right _ (block_mem (le_of_not_gt (fun hl => no ⟨a,z,hl,h⟩)) ha)
  rcases mem_insert.mp hj with h | h
  · have ji := d.line.inj jn tn h
    subst j
    have si := (mem_insert.mp hi).resolve_left (line_ne d.line (ij.le.trans tn) tn ij.ne)
    have route := (block_route d.line (Nat.zero_le i) (ij.le.trans tn)).back.join
      (block_route d.line tn le_rfl) (dis d.line ij (ij.le.trans tn) le_rfl) e
    exact d.window route si
      (fun _ hv => (mem_union.mp hv).elim (block_on (ij.le.trans tn)) (block_on le_rfl)) cover
  obtain ⟨x,hx,y,path⟩ := d.initial (ij.le.trans jn) hi rt tn sr e
  exact d.split path hx (fun _ => block_on (ij.le.trans jn)) ij jn rfl h cover

theorem earlier (d : MarkedOrder G p n R S M) (rt : r < t) (tn : t ≤ n)
    (sr : p r ∈ S) (hn : i ≤ n) (hi : p i ∈ insert (p t) S) :
    ∃ a, a < i ∧ p a ∈ S ∪ M := by
  rcases mem_insert.mp hi with h | h
  · have ir : r < i := by rw [d.line.inj hn tn h]; exact rt
    exact ⟨_,ir,mem_union_left _ sr⟩
  by_contra no
  apply d.window (block_route d.line hn le_rfl) h (fun _ => block_on le_rfl)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := d.pass _ hv
  exact block_mem (le_of_not_gt (fun h => no ⟨a,h,hv⟩)) ha

theorem later (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (e : G.Adj (p 0) (p t))
    (hn : i ≤ n) (hi : p i ∈ insert (p t) S) : ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ M := by
  obtain ⟨x,hx,y,path⟩ := d.initial hn hi rt tn sr e
  by_contra no
  apply d.window path hx (fun _ => block_on hn)
  intro v hv
  obtain ⟨a,ha,rfl⟩ := d.pass _ hv
  exact block_mem (Nat.zero_le _) (le_of_not_gt (fun h => no ⟨a,h,ha,hv⟩))

end MarkedOrder
end Wow199

namespace Wow199
open Alpha
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {k n i j r s t : ℕ} {p : ℕ → V} {R S Y M A B T : Finset V} {x y : V}

namespace MarkedOrder


variable {a b : ℕ}

theorem two_ends (d : MarkedOrder G p n R S M)
    (path : Six.Route G A x y) (xs : x ∈ S)
    (jn : j ≤ n+1) (js : j ≤ n → p j ∈ S)
    (sub : ∀ v ∈ A, ∃ i, i < j ∧ p i = v)
    (cover : ∀ i, i < j → p i ∈ S ∪ M → p i ∈ A) : False := by
  have onP : ∀ v ∈ A, On p n v := by
    intro v h
    obtain ⟨i,hi,rfl⟩ := sub _ h
    exact ⟨_,by omega,rfl⟩
  by_cases le : j ≤ n
  · have disj : Disjoint A (block p j n) := by
      refine Finset.disjoint_left.mpr ?_
      intro v ha hb
      obtain ⟨i,hi,rfl⟩ := sub _ ha
      obtain ⟨t,ht,e⟩ := mem_image.mp hb
      obtain ⟨lo,up⟩ := mem_Icc.mp ht
      have := d.line.inj up (hi.le.trans le) e
      omega
    have pass : S ∪ M ⊆ A ∪ block p j n := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := d.pass _ hv
      rcases lt_or_ge i j with h | h
      · exact mem_union_left _ (cover i h hv)
      exact mem_union_right _ (block_mem h hi)
    have cap := (through path).after (u := none) (by simp) (by trivial)
    have both := cap.join (through (block_route d.line le le_rfl).back)
      (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr disj⟩)
      (by trivial)
    rw [insert_union,← image_union] at both
    refine d.forbid _ (insert_subset_insert none (image_subset_image pass)) ?_
      _ (mem_insert_of_mem (mem_image_of_mem _ xs)) _
      (mem_insert_of_mem (mem_image_of_mem _ (js le))) both
    refine disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr ?_⟩
    exact Finset.disjoint_left.mpr fun v hv hr =>
      d.avoid _ hr ((mem_union.mp hv).elim (onP v) (block_on le_rfl))
  apply d.window path xs onP
  intro v hv
  obtain ⟨i,hi,rfl⟩ := d.pass _ hv
  exact cover i (by omega) hv

/-- Two last required points before distinct cuts are nonadjacent.
    When the earlier cut is the promoted point, return directly to
    the first position and open the resulting circuit at r. -/
theorem last_pair (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (edge : G.Adj (p 0) (p t))
    (ai : a < i) (ib : i < b) (bj : b < j) (jn : j ≤ n+1)
    (si : p i ∈ insert (p t) S) (sj : j ≤ n → p j ∈ insert (p t) S)
    (free : ∀ z, a < z → z < i → p z ∉ S ∪ M)
    (free' : ∀ z, b < z → z < j → p z ∉ S ∪ M) : ¬G.Adj (p a) (p b) := by
  intro e
  have bn : b ≤ n := by omega
  have an : a ≤ n := by omega
  have ineq : i ≤ n := by omega
  have first := block_route d.line (Nat.zero_le a) an
  have mid := block_route d.line ib.le bn
  let A := block p i b ∪ block p 0 a
  have path : Six.Route G A (p i) (p 0) :=
    mid.join first.back (dis d.line ai an bn).symm e.symm
  have sub : ∀ v ∈ A, ∃ l, l < j ∧ p l = v := by
    intro v hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨l,hl,rfl⟩ := mem_image.mp h <;>
      obtain ⟨_,up⟩ := mem_Icc.mp hl <;> exact ⟨l,by omega,rfl⟩
  have cover : ∀ l, l < j → p l ∈ S ∪ M → p l ∈ A := by
    intro l lj h
    rcases le_or_gt l a with h₀ | h₀
    · exact mem_union_right _ (block_mem (Nat.zero_le _) h₀)
    exact mem_union_left _ (block_mem (le_of_not_gt (fun z => free _ h₀ z h))
      (le_of_not_gt (fun z => free' _ z lj h)))
  by_cases same : j = t
  · subst j
    have real := (mem_insert.mp si).resolve_left (line_ne d.line ineq tn (by omega))
    have dt : Disjoint A (block p t n) :=
      disjoint_union_left.mpr ⟨dis d.line bj bn le_rfl,dis d.line (by omega) an le_rfl⟩
    refine d.window (path.join (block_route d.line tn le_rfl) dt edge) real ?_ ?_
    · intro v h
      rcases mem_union.mp h with h | h
      · obtain ⟨l,hl,rfl⟩ := sub v h
        exact ⟨_,by omega,rfl⟩
      exact block_on le_rfl h
    intro v h
    obtain ⟨l,hl,rfl⟩ := d.pass v h
    rcases lt_or_ge l t with h₁ | h₁
    · exact mem_union_left _ (cover l h₁ h)
    exact mem_union_right _ (block_mem h₁ hl)
  have real : j ≤ n → p j ∈ S :=
    fun h => (mem_insert.mp (sj h)).resolve_left (line_ne d.line h tn same)
  rcases mem_insert.mp si with h | h
  · have eq := d.line.inj ineq tn h
    subst i
    have ra : r ≤ a := le_of_not_gt fun g => free r g rt (mem_union_left _ sr)
    by_cases pos : r = 0
    · subst r
      exact d.two_ends path.back sr jn real sub cover
    have pre := block_route d.line ra an
    have start := block_route d.line (Nat.zero_le (r-1)) (by omega)
    have core := pre.join mid.back (dis d.line ai an bn) e
    have both := core.join start (disjoint_union_left.mpr
      ⟨(dis d.line (by omega : r-1 < r) (by omega) an).symm,
        (dis d.line (by omega : r-1 < t) (by omega) bn).symm⟩) edge.symm
    have all : block p r a ∪ block p t b ∪ block p 0 (r-1) = A := by
      unfold A
      rw [union_comm (block p r a),union_assoc,union_comm (block p r a)]
      congr 1
      ext v
      constructor
      · intro hv
        rcases mem_union.mp hv with h | h <;> obtain ⟨l,hl,rfl⟩ := mem_image.mp h <;>
          obtain ⟨_,up⟩ := mem_Icc.mp hl <;> exact block_mem (Nat.zero_le _) (by omega)
      intro hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
      have up := (mem_Icc.mp hl).2
      by_cases lo : l < r
      · exact mem_union_left _ (block_mem (Nat.zero_le _) (by omega))
      exact mem_union_right _ (block_mem (by omega) up)
    rw [all] at both
    exact d.two_ends both sr jn real sub cover
  exact d.two_ends path h jn real sub cover

/-- There are at least as many marked indices as intervals before,
    between and after the selected cuts. -/
theorem count_clean_slots (l : Line G p n)
    (all : ∀ v ∈ T, On p n v)
    (first : ∀ i, i ≤ n → p i ∈ T → ∃ a, a < i ∧ p a ∈ S ∪ M)
    (next : ∀ i j, i < j → j ≤ n → p i ∈ T → p j ∈ T →
      ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M)
    (last : ∀ i, i ≤ n → p i ∈ T → ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ M)
    (sub : S ⊆ T) (ne : T.Nonempty)
    (miss : ∀ {a b i j : ℕ}, a < i → i < b → b < j → j ≤ n+1 →
      p i ∈ T → (j ≤ n → p j ∈ T) → p a ∉ T →
      (∀ z, a < z → z < i → p z ∉ S ∪ M) →
      (∀ z, b < z → z < j → p z ∉ S ∪ M) → ¬G.Adj (p a) (p b)) :
    ∃ J ⊆ M \ T, Stable G J ∧ T.card + 1 ≤ J.card := by
  let L := (range (n+1)).filter fun i => p i ∈ T
  have idx {i} : i ∈ L ↔ i ≤ n ∧ p i ∈ T := by
    simp only [L,mem_filter,mem_range,Nat.lt_succ_iff]
  have eq : L.image p = T := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (idx.mp hi).2
    intro h
    obtain ⟨i,hi,rfl⟩ := all _ h
    exact mem_image_of_mem p (idx.mpr ⟨hi,h⟩)
  have pick (j : ℕ) (hj : j ∈ insert (n+1) L) :
      ∃ a, a < j ∧ p a ∈ M \ T ∧ (∀ i ∈ L, i < j → i < a) ∧
        ∀ z, a < z → z < j → p z ∉ S ∪ M := by
    have jn : j ≤ n+1 := (mem_insert.mp hj).elim (fun h => h.le)
      (fun h => (idx.mp h).1.trans (Nat.le_succ _))
    let F := L.filter fun i => i < j
    have mid : ∃ a, a < j ∧ p a ∈ S ∪ M ∧ ∀ i ∈ L, i < j → i < a := by
      by_cases fn : F.Nonempty
      · obtain ⟨i,hi,top⟩ := F.exists_max_image id fn
        obtain ⟨hi,ij⟩ := mem_filter.mp hi
        obtain ⟨low,peg⟩ := idx.mp hi
        have ex : ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M := by
          rcases mem_insert.mp hj with rfl | hj
          · obtain ⟨a,u,v,g⟩ := last i low peg
            exact ⟨_,u,Nat.lt_succ_of_le v,g⟩
          exact next i j ij (idx.mp hj).1 peg (idx.mp hj).2
        obtain ⟨a,h,g,inM⟩ := ex
        exact ⟨a,g,inM,fun k hk lt => lt_of_le_of_lt (top k (mem_filter.mpr ⟨hk,lt⟩)) h⟩
      have jm : j ∈ L := by
        apply (mem_insert.mp hj).resolve_left
        rintro rfl
        obtain ⟨v,hv⟩ := ne
        obtain ⟨i,hi,rfl⟩ := all _ hv
        exact fn ⟨i,mem_filter.mpr ⟨idx.mpr ⟨hi,hv⟩,Nat.lt_succ_of_le hi⟩⟩
      obtain ⟨a,h,g⟩ := first j (idx.mp jm).1 (idx.mp jm).2
      exact ⟨a,h,g,fun i hi ij => (fn ⟨_,mem_filter.mpr ⟨hi,ij⟩⟩).elim⟩
    obtain ⟨a,lt,g,h⟩ := mid
    let K := (range j).filter fun s => p s ∈ S ∪ M
    have ha : a ∈ K := mem_filter.mpr ⟨mem_range.mpr lt,g⟩
    obtain ⟨x,hx,great⟩ := K.exists_max_image id ⟨a,ha⟩
    have ax : a ≤ x := great _ ha
    have xj := mem_range.mp (mem_filter.mp hx).1
    have after : ∀ i ∈ L, i < j → i < x := fun i hi u => (h i hi u).trans_le ax
    have out : p x ∉ T :=
      fun z => (lt_irrefl x) (after _ (idx.mpr ⟨by omega,z⟩) xj)
    refine ⟨x,xj,mem_sdiff.mpr
      ⟨(mem_union.mp (mem_filter.mp hx).2).resolve_left (fun h => out (sub h)),out⟩,after,?_⟩
    intro z xz zj pm
    exact xz.not_ge (great z (mem_filter.mpr ⟨mem_range.mpr zj,pm⟩))
  choose! f hf mem after clean using pick
  have short : ∀ i ∈ insert (n+1) L, i ≤ n+1 :=
    fun i hi => (mem_insert.mp hi).elim (fun h => h.le)
      (fun h => (idx.mp h).1.trans (Nat.le_succ _))
  have sep {i j : ℕ} (hi : i ∈ insert (n+1) L) (hj : j ∈ insert (n+1) L)
      (lt : i < j) : f i < f j := by
    have g : i ∈ L := (mem_insert.mp hi).resolve_left
      (fun e => lt.not_ge ((short j hj).trans e.ge))
    exact (hf i hi).trans (after j hj i g lt)
  have unique : Set.InjOn (fun i => p (f i)) (↑(insert (n+1) L) : Set ℕ) := by
    intro i hi j hj e
    have lim (a) (ha : a ∈ insert (n+1) L) : f a ≤ n :=
      Nat.le_of_lt_succ (lt_of_lt_of_le (hf _ ha) (short _ ha))
    have same := l.inj (lim i hi) (lim j hj) e
    exact le_antisymm (le_of_not_gt (fun lt => (sep hj hi lt).ne same.symm))
      (le_of_not_gt (fun lt => (sep hi hj lt).ne same))
  have no : n+1 ∉ L := fun h => Nat.not_succ_le_self _ (idx.mp h).1
  have ub : T.card ≤ L.card := by rw [← eq]; exact card_image_le
  let D := insert (n+1) L
  have ordered (i : ℕ) (hi : i ∈ D) (j : ℕ) (hj : j ∈ D) (lt : i < j) :
      ¬G.Adj (p (f i)) (p (f j)) := by
    have g : i ∈ L := (mem_insert.mp hi).resolve_left
      (fun e => lt.not_ge ((short j hj).trans e.ge))
    have lastCut : j ≤ n → p j ∈ T := by
      intro h
      exact (idx.mp ((mem_insert.mp hj).resolve_left (by omega))).2
    exact miss (hf i hi) (after j hj i g lt) (hf j hj) (short j hj)
      (idx.mp g).2 lastCut (mem_sdiff.mp (mem i hi)).2 (clean i hi) (clean j hj)
  refine ⟨D.image (fun i => p (f i)),image_subset_iff.mpr (fun i h => mem i h),?_,?_⟩
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with h | rfl | h
    · exact ordered i hi j hj h e
    · exact e.ne rfl
    exact ordered j hj i hi h e.symm
  unfold D
  rw [card_image_of_injOn unique,card_insert_of_notMem no]
  exact Nat.add_le_add_right ub 1

theorem count_slots (l : Line G p n)
    (all : ∀ v ∈ T, On p n v)
    (first : ∀ i, i ≤ n → p i ∈ T → ∃ a, a < i ∧ p a ∈ S ∪ M)
    (next : ∀ i j, i < j → j ≤ n → p i ∈ T → p j ∈ T →
      ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M)
    (last : ∀ i, i ≤ n → p i ∈ T → ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ M)
    (sub : S ⊆ T) (ne : T.Nonempty)
    (miss : ∀ {a b i j : ℕ}, a < i → i < b → b < j → j ≤ n+1 →
      p i ∈ T → (j ≤ n → p j ∈ T) →
      (∀ z, a < z → z < i → p z ∉ S ∪ M) →
      (∀ z, b < z → z < j → p z ∉ S ∪ M) → ¬G.Adj (p a) (p b)) :
    ∃ J ⊆ M \ T, Stable G J ∧ T.card + 1 ≤ J.card := by
  exact count_clean_slots l all first next last sub ne
    (fun ai ib bj jn hi hj _ => miss ai ib bj jn hi hj)

theorem independent (d : MarkedOrder G p n R S M) (cross : Crossing G p n S) :
    ∃ v ∉ S, On p n v ∧ G.Adj (p 0) v ∧ ∃ J ⊆ M \ insert v S,
      Stable G J ∧ S.card+2 ≤ J.card := by
  obtain ⟨r,t,rt,tn,sr,ts,e⟩ := cross
  have all : ∀ v ∈ insert (p t) S, On p n v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨_,tn,rfl⟩
    exact d.pass _ (mem_union_left _ h)
  have h := count_slots d.line all
    (fun _ hn hi => d.earlier rt tn sr hn hi)
    (fun _ _ ij jn hi hj => d.between rt tn sr e ij jn hi hj)
    (fun _ hn hi => d.later rt tn sr e hn hi) (subset_insert _ _) (insert_nonempty ..)
  have bound := h (fun ai ib bj jn hi hj u v => d.last_pair rt tn sr e ai ib bj jn hi hj u v)
  rw [card_insert_of_notMem ts] at bound
  exact ⟨_,ts,⟨_,tn,rfl⟩,e,bound⟩

theorem many (d : MarkedOrder G p n R S M) (cross : Crossing G p n S) :
    ∃ v ∉ S, S.card+2 ≤ (M \ insert v S).card ∧ On p n v ∧ G.Adj (p 0) v := by
  obtain ⟨v,hv,hon,e,J,hJ,_,lo⟩ := d.independent cross
  exact ⟨v,hv,lo.trans (card_le_card hJ),hon,e⟩

end MarkedOrder

variable [Fintype V] [DecidableRel G.Adj]

theorem MinimalMiss.many_far (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) {u : V} (hu : u ∈ M) :
    ∃ A ⊆ M, Apart G A {u} ∧ Stable G A ∧ k+2 ≤ A.card := by
  obtain ⟨w,p,n,R,S,Y,I,H,hp,d,pass,_,sz,_,_,blocker,q,hq,cross⟩ :=
    a.cross_block hc hk hs ht ha hu
  have order : MarkedOrder G q n R S (M ∩ Y) := by
    refine ⟨hq.line hp.toLine,?_,fun _ h => mt hq.same.mp (d.missed _ h),blocker⟩
    intro v h
    apply hq.same.mpr
    rcases mem_union.mp h with h | h
    · exact d.onPath _ h
    obtain ⟨hm,hy⟩ := mem_inter.mp h
    have ne : v ≠ u := fun e => Finset.disjoint_left.mp d.split.1 hy (e.symm ▸ d.outside)
    exact pass v (mem_erase.mpr ⟨ne,hm⟩)
  obtain ⟨_,_,_,_,A,sub,st,lo⟩ := order.independent cross
  rw [sz] at lo
  have inside : A ⊆ M ∩ Y := sub.trans sdiff_subset
  have fy : A ⊆ Y := inside.trans inter_subset_right
  exact ⟨A,inside.trans inter_subset_left,⟨d.split.1.mono fy (singleton_subset_iff.mpr d.outside),
    fun _ h _ g => d.split.2 _ (fy h) _ (singleton_subset_iff.mpr d.outside g)⟩,st,lo⟩

theorem MinimalMiss.bound (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) :
    k+3 ≤ M.card ∧ (M.card = k+3 → Stable G M) := by
  have localBound (x : V) (hx : x ∈ M) :
      k+3 ≤ M.card ∧ (M.card = k+3 → ∀ y ∈ M, ¬G.Adj x y) := by
    obtain ⟨A,sub,ap,_,low⟩ := a.many_far hc hk hs ht ha hx
    have ax : x ∉ A := disjoint_singleton_right.mp ap.1
    have full := insert_subset hx sub
    have count := card_le_card full
    rw [card_insert_of_notMem ax] at count
    refine ⟨by omega,?_⟩
    intro eq y hy e
    have cov := eq_of_subset_of_card_le full (by rw [card_insert_of_notMem ax]; omega)
    rw [← cov] at hy
    rcases mem_insert.mp hy with rfl | h
    · exact e.ne rfl
    exact ap.2 y h x (mem_singleton_self _) e.symm
  obtain ⟨u,hu⟩ := a.nonempty hc
  exact ⟨(localBound u hu).1,fun h _ hx => (localBound _ hx).2 h⟩

end Wow199

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ} {u : V} {M : Finset V}

/-- Each unavoidable terminal belongs to a large independent subset of
    the selected terminals, even when other terminals may be adjacent. -/
theorem MinimalMiss.independent (a : MinimalMiss G k M)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5) (hu : u ∈ M) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k+3 ≤ J.card := by
  obtain ⟨A,sub,ap,st,low⟩ := a.many_far hc hk hs ht ha hu
  have ss : Stable G {u} := fun _ h _ g e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
  refine ⟨A ∪ {u},union_subset sub (singleton_subset_iff.mpr hu),
    mem_union_right _ (mem_singleton_self _),ap.join_stable st ss,?_⟩
  rw [card_union_of_disjoint ap.1,card_singleton]
  omega

/-- The global independence condition can be relaxed to k+5 when
    independent representatives of distinct small-boundary clique
    fragments have order at most k+2. -/
theorem trace_at_five_representatives (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (rep : ∀ J ⊆ candidates G k, Stable G J → J.card ≤ k+2) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨M,a⟩ := minimal_miss_of_no_trace hc four hs ht ha no
  obtain ⟨u,hu⟩ := a.nonempty hc
  obtain ⟨J,sub,_,st,lo⟩ := a.independent hc four hs ht ha hu
  have := rep _ (sub.trans a.sub) st
  omega

end Wow199

end

/- AllTargets -/
section
/- The set to be visited can be arbitrary. In particular the result
   applies to any selection of vertices meeting every minimal clique
   fragment. An obstruction always contains an independent subset of
   size at least k+3 in the prescribed set itself. -/
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {u v w : V} {p : ℕ → V} {A B R S Y I H M : Finset V}

theorem terminal_independent (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (fail : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k+3 ≤ J.card := by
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
  obtain ⟨cl,sz,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  obtain ⟨_,_,_,_,pair⟩ := d.end_at_five_max hp hc hk hs ht ha
  obtain ⟨q,hq,cross⟩ := d.cross_at_five_max hp hc hk hs ht ha
  have order : MarkedOrder G q n R S (M ∩ Y) := by
    refine ⟨hq.line hp.toLine,?_,fun _ h => mt hq.same.mp (d.missed _ h),
      forbidden_of_clique fail ?_ cl (by omega) d.hit pair⟩
    · intro v h
      apply hq.same.mpr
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
  obtain ⟨_,_,_,_,A,sub,st,lo⟩ := order.independent cross
  rw [sz] at lo
  have inside : A ⊆ M ∩ Y := sub.trans sdiff_subset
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

theorem passes_at_five (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (small : ∀ J ⊆ M, Stable G J → J.card ≤ k+2) : Passes G M := by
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
  obtain ⟨J,hJ,_,st,lo⟩ := terminal_independent hc four hs ht ha blocked one
  have := small _ (hJ.trans inside) st
  omega

/-- A set meeting every minimal clique of boundary size k already
    detects the trace question. A maximal path cannot miss such a
    clique without missing the prescribed representative. -/
theorem trace_iff_meeting (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (meet : ∀ A, EndClique G k A → ∃ x ∈ M, x ∈ A) :
    Trace G ↔ Passes G M := by
  constructor
  · intro tr
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨p,n,hp⟩ := Long.exists_path G v
    exact ⟨p,n,hp.toLine,fun x _ => long_spans tr hp x⟩
  intro h
  obtain ⟨w,p,n,hp,hits⟩ := h.maximal
  apply hp.toLine.ham
  intro u
  by_contra off
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece_max hp off (by omega : 0 < k) hs ht
  obtain ⟨A,sub,a,_⟩ := d.end_at_five_max hp hc hk hs ht ha
  obtain ⟨x,hx,inside⟩ := meet _ a
  exact d.missed _ (sub inside) (hits _ hx)

theorem trace_at_five_meeting (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ T : Finset V, Stable G T → T.card ≤ k+5)
    (meet : ∀ A, EndClique G k A → ∃ x ∈ M, x ∈ A)
    (small : ∀ J ⊆ M, Stable G J → J.card ≤ k+2) : Trace G := by
  by_cases four : 4 ≤ k
  · exact (trace_iff_meeting hc four hs ht ha meet).mpr (passes_at_five hc hk hs ht ha small)
  exact small_connectivity hc hk hs ht (by omega)

end Wow199

end
