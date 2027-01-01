import PrescribedPaths.K3.ClosurePaths
import PrescribedPaths.Reduction
import PrescribedPaths.Thin
import PrescribedPaths.K3.Bridge

/- CoverLine -/
section
/- A cover with a minimum number of residual cycles has a path on a
   vertex set that is closed at every possible endpoint. This uses only
   the existence of the cover, with no bound on connectivity here. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p : ℕ → V} {n : ℕ}
  {C : K3.Cover G} {q r : List V}

def BestCover (C : K3.Cover G) : Prop :=
  ∀ D : K3.Cover G, C.cycles.length ≤ D.cycles.length

theorem best_cover_exists (h : Nonempty (K3.Cover G)) :
    ∃ C : K3.Cover G, BestCover C := by
  classical
  let P := fun n => ∃ C : K3.Cover G, C.cycles.length = n
  have hex : ∃ n, P n := by obtain ⟨D⟩ := h; exact ⟨_, D, rfl⟩
  obtain ⟨D, hD⟩ := Nat.find_spec hex
  refine ⟨D, ?_⟩
  intro F
  rw [hD]
  exact Nat.find_min' hex ⟨F, rfl⟩

theorem outside_cycle (hc : q ∈ C.cycles) {x : V} (hx : x ∈ q) : x ∉ C.path := by
  intro hm
  exact (List.nodup_append.mp C.partition).2.2 x hm x (List.mem_flatten.mpr ⟨q,hc,hx⟩) rfl

theorem BestCover.no_join (h : BestCover C) (hc : q ∈ C.cycles)
    (hr : K3.PathList G r) (he : ∀ x, x ∈ r ↔ x ∈ C.path ∨ x ∈ q) : False := by
  classical
  have hperm : (q ++ (C.cycles.erase q).flatten).Perm C.cycles.flatten :=
    by simpa only [List.flatten_cons] using (List.perm_cons_erase hc).flatten.symm
  have perm : (C.path ++ q ++ (C.cycles.erase q).flatten).Perm
      (C.path ++ C.cycles.flatten) := by
    rw [List.append_assoc]
    exact hperm.append_left _
  have hnd := perm.nodup_iff.mpr C.partition
  have pr : r.Perm (C.path ++ q) :=
    (List.perm_ext_iff_of_nodup hr.2.1 (List.nodup_append.mp hnd).1).mpr
      fun x => (he x).trans List.mem_append.symm
  have hnew := (pr.append (List.Perm.refl (C.cycles.erase q).flatten)).trans perm
  let D : K3.Cover G := {
    path := r
    cycles := C.cycles.erase q
    path_valid := hr
    cycles_valid := fun a ha => C.cycles_valid a (List.mem_of_mem_erase ha)
    partition := hnew.nodup_iff.mpr C.partition
    spanning := fun x => hnew.mem_iff.mpr (C.spanning x) }
  have hlen : C.cycles.length ≤ (C.cycles.erase q).length := h D
  rw [List.length_erase_of_mem hc] at hlen
  have := List.length_pos_of_mem hc
  omega

theorem BestCover.head_on [Fintype V] [DecidableEq V] (h : BestCover C)
    (hr : K3.PathList G r) (he : ∀ x, x ∈ r ↔ x ∈ C.path)
    {x y : V} (hx : r.head? = some x) (e : G.Adj x y) : y ∈ r := by
  by_contra hn
  have hy := (List.mem_append.mp (C.spanning y)).resolve_left (mt (he y).mpr hn)
  obtain ⟨c,hc,hyc⟩ := List.mem_flatten.mp hy
  obtain ⟨d,hd,hd0,hdc⟩ := K3.cycleList_path_from (C.cycles_valid c hc) hyc
  have dis : Disjoint r.reverse.toFinset d.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact outside_cycle hc (hdc.mem_iff.mp (List.mem_toFinset.mp hz'))
      ((he _).mp (List.mem_reverse.mp (List.mem_toFinset.mp hz)))
  have hrev : r.reverse.getLast? = some x := by simpa using hx
  apply h.no_join hc (K3.pathList_append (K3.reverse_pathList hr) hd dis hrev hd0 e)
  intro z
  simp only [List.mem_append, List.mem_reverse, he, hdc.mem_iff]

theorem list_of_line (hp : Line G p n) :
    ∃ r : List V, K3.PathList G r ∧ r.head? = some (p 0) ∧
      ∀ y, y ∈ r ↔ On p n y := by
  let r := List.ofFn fun i : Fin (n+1) => p i.val
  have hchain : r.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [r, List.length_ofFn] at hi
    simp only [r, List.getElem_ofFn]
    exact hp.adj i (by omega)
  refine ⟨r,⟨by simp [r], hp.simple, hchain⟩,?_,?_⟩
  · simp [r, List.ofFn_succ]
  intro v
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, h⟩
  rintro ⟨i,hi,e⟩
  exact ⟨⟨i,by omega⟩,e⟩

theorem line_of_list (hq : K3.PathList G q) :
    ∃ p n, Line G p n ∧ ∀ y, On p n y ↔ y ∈ q := by
  obtain ⟨a,b,r,hr,hpath⟩ := K3.pathList_to_walk hq
  refine ⟨r.getVert,r.length,⟨fun _ _ i j => hpath.getVert_injOn i j,
    fun _ h => r.adj_getVert_succ h⟩,?_⟩
  intro y
  rw [← hr, Walk.mem_support_iff_exists_getVert]
  simp only [On, and_comm]

theorem cycle_of_no_path [Fintype V] [DecidableEq V] (hn : ¬Trace G)
    (C : K3.Cover G) : ∃ c, c ∈ C.cycles := by
  by_contra! h
  apply hn
  apply K3.spanning_pathList_traceable C.path_valid
  intro v
  refine (List.mem_append.mp (C.spanning v)).resolve_right ?_
  intro hh
  obtain ⟨q,hq,_⟩ := List.mem_flatten.mp hh
  exact h q hq

end Wow199

end

/- CycleWitness -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n k : ℕ} {x y u : V} {C : K3.Cover G} {c : List V}

theorem BestCover.seal (h : BestCover C) (hp : Line G p n)
    (he : ∀ y, On p n y ↔ y ∈ C.path) : Sealed G p n := by
  refine ⟨hp, ?_⟩
  intro q v hq hsame e
  obtain ⟨r,hr,hr0,hrm⟩ := list_of_line hq
  exact (hrm v).mp (h.head_on hr (fun y => (hrm y).trans ((hsame y).trans (he y))) hr0 e)

theorem open_at_cycle (h : K3.CycleList G c) {S : Set V} (sub : ∀ v ∈ c, v ∈ S)
    : ¬(G.induce S).IsAcyclic := by
  obtain ⟨a,q,hq,hmem⟩ := K3.cycleList_to_cycle h
  have hu : ∀ v ∈ q.support, v ∈ S := fun v hv => sub _ ((hmem v).mp hv)
  intro ha
  exact ha (q.induce S hu) (Walk.isCycle_induce.mpr hq)

omit [DecidableEq V] in
theorem Sealed.avoid (hp : Sealed G p n) (hx : x ∈ ends G p n) (ho : ¬On p n y) :
    ¬G.Adj x y := by
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  exact fun e => ho (hq.stays hp e)

theorem Sealed.misses (hp : Sealed G p n)
    (he : ∀ y, On p n y ↔ y ∈ C.path) (hc : c ∈ C.cycles) :
    Apart G (ends G p n) c.toFinset := by
  have hoff : ∀ y ∈ c.toFinset, ¬On p n y :=
    fun y hy hon => outside_cycle hc (List.mem_toFinset.mp hy) ((he _).mp hon)
  exact ⟨Finset.disjoint_left.mpr (fun _ hx hy => hoff _ hy (end_on hx)),
    fun _ hx _ hy => hp.avoid hx (hoff _ hy)⟩

theorem Sealed.many [DecidableRel G.Adj] (hp : Sealed G p n) (hc : G.Connected)
    (hs : CutBound G k) (ho : ¬On p n u) (hx : x ∈ ends G p n) :
    ((ends G p n).filter (G.Adj x)).card + 1 + k ≤ (ends G p n).card := by
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  let X := ends G p n
  let A := insert (q 0) (X.filter (G.Adj (q 0)))
  let I := (range n).filter fun i => G.Adj (q n) (q i)
  have hsub : A ⊆ X := insert_subset hx (filter_subset _ _)
  have hN : (G.neighborFinset (q n)).card ≤ I.card := by
    apply card_le_card_of_surjOn q
    intro y hy
    have e := Wow190.edge hy
    have e' : G.Adj (rev q n 0) y := by simpa [rev] using e
    obtain ⟨i, hi, rfl⟩ := hq.same.mpr (hq.flip.stays hp e')
    have hi' : i < n := lt_of_le_of_ne hi (fun eq => e.ne (congrArg q eq.symm))
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi', e⟩, rfl⟩
  have hq' := hq.line hp.toLine
  have he : I.card ≤ (X \ A).card := by
    apply card_le_card_of_injOn (fun i => q (i+1))
    · intro i hi
      obtain ⟨ht,e⟩ := mem_filter.mp hi
      have hi' := mem_range.mp ht
      refine mem_sdiff.mpr ⟨hq.next_mem hi'.le e, ?_⟩
      intro ha
      rcases mem_insert.mp ha with eq | ha
      · exact line_ne hq' hi' (Nat.zero_le _) (Nat.succ_ne_zero i) eq
      obtain ⟨r, hr, h0, hn⟩ := hq.roll hi'.le e
      apply hr.separate hc hp ho
      rw [h0, hn]
      exact (mem_filter.mp ha).2
    intro i hi j hj eq
    exact Nat.succ.inj (hq'.inj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) eq)
  rw [card_neighborFinset_eq_degree] at hN
  have hsum := card_sdiff_add_card_eq_card hsub
  have hcard : A.card = (X.filter (G.Adj (q 0))).card + 1 :=
    card_insert_of_notMem (by simp)
  have hdeg := hs.degree (q n)
  change (X.filter (G.Adj (q 0))).card + 1 + k ≤ X.card
  omega

theorem Sealed.size [DecidableRel G.Adj] (hp : Sealed G p n) (hc : G.Connected)
    (hs : CutBound G k) (ho : ¬On p n u) (h3 : HasThree G (ends G p n)) :
    k + 3 ≤ (ends G p n).card := by
  obtain ⟨a, ha, b, hb, t, ht, hab, hbt, hne, _⟩ := h3
  have hsub : ({a,t} : Finset V) ⊆ (ends G p n).filter (G.Adj b) :=
    insert_subset (mem_filter.mpr ⟨ha,hab.symm⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨ht,hbt⟩))
  have h := card_le_card hsub
  rw [card_pair hne] at h
  have := hp.many hc hs ho hb
  omega

omit [DecidableEq V] in
theorem Apart.order {A B : Finset V} (d : Apart G A B) (a : A.Nonempty) (b : B.Nonempty)
    (hs : CutBound G k) : A.card + B.card + k ≤ Fintype.card V := by
  classical
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  let S := (A ∪ B)ᶜ
  have hc : IsSeparator G S := by
    refine closed_cut hx (fun h => Finset.disjoint_left.mp d.1 h hy)
      (by simp [S,hx]) (by simp [S,hy]) ?_
    intro t ht v e
    by_cases hv : v ∈ A
    · exact .inl hv
    exact .inr (mem_compl.mpr (fun hm => d.2 t ht v ((mem_union.mp hm).resolve_left hv) e))
  have h1 := hs S hc
  have h2 := card_add_card_compl (A ∪ B)
  rw [card_union_of_disjoint d.1] at h2
  change k ≤ ((A ∪ B)ᶜ).card at h1
  omega

end Wow199

end

/- Stage -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u : V} {n k : ℕ} {R S Y H I : Finset V}

theorem Thin.tree_bound (h : Thin G k S Y I H) {T : Finset V} (hs : T ⊆ H)
    (ht : (G.induce (T : Set V)).IsTree) : T.card + 2 ≤ 2 * (I ∩ H).card :=
  h.upper T hs (tree_sprout ht)

theorem Configuration.real (d : Configuration G p n k u R S Y I H) :
    S = fringe G R := by
  ext x
  rw [mem_fringe]
  constructor
  · intro hx
    obtain ⟨r,hr,e⟩ := d.hit x hx
    exact ⟨fun h => Finset.disjoint_left.mp d.right h hx, r, hr, e.symm⟩
  rintro ⟨hn,r,hr,e⟩
  rcases d.cover x with h | h | h
  · exact (d.split.2 _ h _ hr e.symm).elim
  · exact h
  · exact (hn h).elim

omit [Fintype V] in
theorem Configuration.spread (d : Configuration G p n k u R S Y I H) :
    k+2 ≤ (insert u I).card ∧ Stable G (insert u I) := by
  have hu : u ∉ I := fun h => Finset.disjoint_left.mp d.split.1 (d.inner h) d.outside
  constructor
  · rw [card_insert_of_notMem hu,d.size]
    have := d.wide
    omega
  intro x hx y hy e
  rcases mem_insert.mp hx with hxu | hxi
  · subst x
    rcases mem_insert.mp hy with hyu | hyi
    · exact e.ne hyu.symm
    · exact d.split.2 y (d.inner hyi) u d.outside e.symm
  rcases mem_insert.mp hy with hyu | hyi
  · subst y
    exact d.split.2 x (d.inner hxi) u d.outside e
  exact d.stable x hxi y hyi e

/-- A possible counterexample has a deficit component with at least
    three independent path starts, entirely nonadjacent to a missed point. -/
theorem trace_when_components_small (hc : G.Connected)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k)
    (bound : ∀ u : V, ∀ H : Finset V, (G.induce (H : Set V)).Connected →
      u ∉ H → (∀ x ∈ H, ¬G.Adj x u) →
      ∀ L ⊆ H, Stable G L → L.card ≤ 2) : Trace G := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece hp ho hk hs ht
  have hh := d.thin.part
  have h2 := bound u H hh.connected
    (fun h => Finset.disjoint_left.mp d.split.1 (hh.sub h) d.outside)
    (fun x h => d.split.2 x (hh.sub h) _ d.outside)
    (I ∩ H) inter_subset_right
    (fun _ hx _ hy => d.stable _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1)
  have := d.thin.multiple
  omega

def DeficientCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    2 * k + 5 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2 * k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H → False

theorem to_deficient : Frozen → DeficientCase := by
  intro ht V _ _ _ G _ k hk hv hc hs h w p n u hB hw hd hl _ _ _ _ _ _
  exact to_long_case ht V G k hk hv hc hs h w p n u hB hw hd hl

theorem of_deficient : DeficientCase → Frozen := by
  intro ht
  apply of_long_case
  intro V _ _ _ G _ k hk hv hc hs h w p n u hB hw hd hl
  obtain ⟨R,S,Y,I,H,conf⟩ := necessary_piece hB.path hB.outside (by omega) hs h
  exact ht V G k hk hv hc hs h w p n u hB hw hd hl R S Y I H conf

theorem deficient_iff : Frozen ↔ DeficientCase := ⟨to_deficient,of_deficient⟩

end Wow199

end

/- CyclicBarrier -/
section
/- The obstruction applies to every optimal cover. It entails a cycle
   anticomplete to an induced path of order three. This extends the
   endpoint counting approach for split graphs beyond the exclusion
   of two disjoint induced edges. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ} {C : K3.Cover G} {c : List V} {A B : Finset V}

structure Shadow (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (A B : Finset V) : Prop where
  separate : Apart G A B
  triple : HasThree G A
  cyclic : ¬(G.induce (B : Set V)).IsAcyclic
  left : k+3 ≤ A.card
  right : 3 ≤ B.card
  fan : ∀ x ∈ A, (A.filter (G.Adj x)).card + 1 + k ≤ A.card
  total : A.card + B.card + k ≤ Fintype.card V

theorem BestCover.shadow (h : BestCover C) (hc : G.Connected)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k)
    (hn : ¬Trace G) :
    ∃ A ⊆ C.path.toFinset, ∀ c ∈ C.cycles, Shadow G k A c.toFinset := by
  obtain ⟨p,n,hp,he⟩ := line_of_list C.path_valid
  have hseal := h.seal hp he
  obtain ⟨u,ho⟩ : ∃ u, ¬On p n u := by
    by_contra! hspan
    exact hn (hp.ham hspan)
  have h3 := sealed_three hc hk hs ht hseal ho
  have hwidth := hseal.size hc hs ho h3
  refine ⟨ends G p n, fun x hx => List.mem_toFinset.mpr ((he x).mp (end_on hx)), ?_⟩
  intro r hr
  have hcy := C.cycles_valid r hr
  have hr3 : 3 ≤ r.toFinset.card := by
    rw [List.toFinset_card_of_nodup hcy.2.1.2.1]
    exact hcy.1
  have hdis := hseal.misses he hr
  exact ⟨hdis,h3,open_at_cycle hcy (fun _ hu => List.mem_toFinset.mpr hu),hwidth,hr3,
    fun _ hx => hseal.many hc hs ho hx,
    hdis.order (card_pos.mp (by omega)) (card_pos.mp (by omega)) hs⟩

omit [DecidableEq V] in
theorem Shadow.order (d : Shadow G k A B) : 2*k+6 ≤ Fintype.card V := by
  have := d.left
  have := d.right
  have := d.total
  omega

def Far (G : SimpleGraph V) (S : Finset V) : Set V :=
  {v | v ∉ S ∧ ∀ u ∈ S, ¬G.Adj u v}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Apart.sub_far {S : Finset V} (h : Apart G A B) (hsub : S ⊆ A) :
    (B : Set V) ⊆ Far G S :=
  fun _ hv => ⟨fun hu => Finset.disjoint_left.mp h.1 (hsub hu) hv,
    fun _ hu => h.2 _ (hsub hu) _ hv⟩

theorem Shadow.cycle_away (d : Shadow G k A B) :
    ∃ S : Finset V, S.card = 3 ∧ (G.induce (S : Set V)).IsTree ∧
      ¬(G.induce (Far G S)).IsAcyclic := by
  obtain ⟨S,hsub,h,hsize⟩ := three_tree d.triple
  refine ⟨S,hsize,h.tree,fun ha => d.cyclic ?_⟩
  let f : G.induce (B : Set V) →g G.induce (Far G S) :=
    ⟨Set.inclusion (d.separate.sub_far hsub), fun e => e⟩
  exact IsAcyclic.comap f (Set.inclusion_injective (d.separate.sub_far hsub)) ha

theorem shadow_of_cover (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hn : ¬Trace G) (hcov : Nonempty (K3.Cover G)) :
    ∃ A B, Shadow G k A B := by
  obtain ⟨C,h⟩ := best_cover_exists hcov
  obtain ⟨A,_,hA⟩ := h.shadow hc hk hs ht hn
  obtain ⟨c,hc⟩ := cycle_of_no_path hn C
  exact ⟨A,_,hA c hc⟩

end Wow199

end

/- Beyond -/
section
/- Combining the cover, rotation and longest path arguments. In particular
   the graph on the vertices away from an induced three-vertex path must
   contain a cycle for at least one such path in any counterexample. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ}

theorem small_connectivity (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hk3 : k ≤ 3) : Trace G := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact trace_at_one hc ht
  · exact trace_at_two hc hs ht
  exact trace_at_three hs ht

theorem necessary_shadow (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hn : ¬Trace G) :
    4 ≤ k ∧ ∃ A B, Shadow G k A B := by
  have hk4 : 4 ≤ k := by
    by_contra! h
    exact hn (small_connectivity hc hk hs ht (by omega))
  exact ⟨hk4, shadow_of_cover hc hk hs ht hn (path_cycles_cover (by omega) hs ht)⟩

theorem trace_through_five (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : Fintype.card V ≤ 2 * k + 5) : Trace G := by
  by_contra h
  obtain ⟨_, A, B, d⟩ := necessary_shadow hc hk hs ht h
  exact d.order.not_gt (by omega)

/-- Acyclicity is required only away from each induced tree of order three. -/
theorem trace_without_remote_cycle (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ S : Finset V, S.card = 3 → (G.induce (S : Set V)).IsTree →
      (G.induce (Far G S)).IsAcyclic) : Trace G := by
  by_contra h
  obtain ⟨_, A, B, d⟩ := necessary_shadow hc hk hs ht h
  obtain ⟨S,hS,hT,hn⟩ := d.cycle_away
  exact hn (ha S hS hT)

/-- Both endpoints of an edge in each of two anticomplete sets would
   induce a pair of disjoint edges. -/
theorem trace_without_two_edges (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (he : ∀ a b x y : V, G.Adj a b → G.Adj x y →
      G.Adj a x ∨ G.Adj a y ∨ G.Adj b x ∨ G.Adj b y) : Trace G := by
  by_contra h
  obtain ⟨_, A, B, d⟩ := necessary_shadow hc hk hs ht h
  obtain ⟨a,ha,b,hb,_,_,e,_⟩ := d.triple
  apply d.cyclic
  have hbot : G.induce (B : Set V) = ⊥ := by
    ext x y
    refine iff_of_false (fun e' => ?_) (fun e' => e')
    rcases he a b x.val y.val e e' with h | h | h | h
    · exact d.separate.2 a ha _ x.property h
    · exact d.separate.2 a ha _ y.property h
    · exact d.separate.2 b hb _ x.property h
    exact d.separate.2 b hb _ y.property h
  rw [hbot]
  exact isAcyclic_bot

def BeyondCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 6 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → False

theorem to_beyond (ht : Frozen) : BeyondCase := by
  intro V _ _ _ G _ k hk hn hc hs h w p n u d he ht' hl R S Y I H hconf _ _ _
  exact to_deficient ht V G k (by omega) (by omega) hc hs h w p n u
    d he ht' hl R S Y I H hconf

theorem of_beyond (hb : BeyondCase) : Frozen := by
  apply of_deficient
  intro V _ _ _ G _ k hk _ hc hs h w p n u d he ht hl R S Y I H hconf
  have hn : ¬Trace G := fun htr => d.outside (long_spans htr d.path u)
  obtain ⟨hk4, A, B, shadow⟩ := necessary_shadow hc (by omega) hs h hn
  exact hb V G k hk4 shadow.order hc hs h w p n u d he ht hl R S Y I H hconf A B shadow

theorem beyond_iff : Frozen ↔ BeyondCase := ⟨to_beyond,of_beyond⟩

end Wow199

end
