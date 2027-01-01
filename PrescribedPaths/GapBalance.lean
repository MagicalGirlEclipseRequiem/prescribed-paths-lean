import PrescribedPaths.RootGaps

/- Corridor -/
section
/- Keep only the condition excluding crossings in a single rotation
   family. No upper bound on independence or on the number of roots
   is part of this structure. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

structure Corridor {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : V)
    (p : ℕ → V) (n : ℕ) (R S Y : Finset V) : Prop where
  path : MaxLine G w p n
  sides : Sides G R S Y (Plus p n S)
  missed : ∀ z ∈ R, ¬On p n z
  onPath : ∀ s ∈ S, On p n s
  active : S.Nonempty
  avoid : ∀ q, Reach G p n q → ¬Crossing G q n S

namespace Corridor
variable {V : Type} [Fintype V] [DecidableEq V] {p q : ℕ → V} {n i j t : ℕ}
    {w x z a y : V} {S R Y A : Finset V} {G : SimpleGraph V}
    {b : ℕ × ℕ} {c : Finset ℕ}

omit [Fintype V] in
theorem inY (d : Corridor G w p n R S Y) (hon : On p n x) (hout : x ∉ S) : x ∈ Y :=
  (d.sides.cover x).resolve_right (fun h => d.missed _ (h.resolve_left hout) hon)

omit [Fintype V] in
theorem attach (d : Corridor G w p n R S Y) (hx : x ∈ S) : ∃ z ∈ R, G.Adj z x := by
  obtain ⟨z,hz,e⟩ := d.sides.hit x hx
  exact ⟨z,hz,e.symm⟩

omit [Fintype V] in
theorem first (d : Corridor G w p n R S Y) : p 0 ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  exact d.path.head (d.missed _ hz) e

omit [Fintype V] in
theorem last (d : Corridor G w p n R S Y) : p n ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  apply d.path.flip.head (v := z) (mt rev_on.mp (d.missed z hz))
  simpa [rev] using e

theorem pair (d : Corridor G w p n R S Y) (hij : i < j) (hj : j ≤ n)
    (ha : p i ∈ S) (hb : p j ∈ S) :
    i+2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)) ∧ ¬G.Adj (p (i+1)) (p (j+1)) :=
  exterior_pair_max d.path d.sides.connected d.missed hij hj (d.attach ha) (d.attach hb)

theorem tag_inj (d : Corridor G w p n R S Y) :
    Set.InjOn (runTag p n S) (Plus p n S : Set V) := by
  have l := d.path.toLine
  have next {i : ℕ} (hi : i < n) (si : p i ∈ S) :
      runTag p n S (p 0) ≠ runTag p n S (p (i+1)) :=
    tag_ne l (Nat.pos_of_ne_zero (by rintro rfl; exact d.first si)) (Nat.le_succ _) hi si
  intro a ha b hb eq
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · rfl
    obtain ⟨i,hi,hsi,rfl⟩ := ahead.mp hb
    exact (next hi hsi eq).elim
  obtain ⟨i,hi,si,rfl⟩ := ahead.mp ha
  rcases mem_insert.mp hb with rfl | hb
  · exact (next hi si eq.symm).elim
  obtain ⟨j,hj,sj,rfl⟩ := ahead.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (tag_ne l (show i+1 < j from (d.pair h hj.le si sj).1) (Nat.le_succ _) hj sj eq).elim
  · rfl
  exact (tag_ne l (show j+1 < i from (d.pair h hi.le sj si).1) (Nat.le_succ _) hi si eq.symm).elim

theorem end_out (d : Corridor G w p n R S Y) (ha : a ∈ ends G p n) : a ∉ S := by
  intro h
  obtain ⟨v,hv,e⟩ := d.attach h
  exact d.path.end_avoids (d.missed v hv) ha e

theorem end_in (d : Corridor G w p n R S Y) (ha : a ∈ ends G p n) : a ∈ Y :=
  d.inY (end_on ha) (d.end_out ha)

omit [Fintype V] in
theorem band (d : Corridor G w p n R S Y) {F : V → Prop} (h : Reach G p n q)
    (hf : Band p n S F) : Band q n S F := by
  induction h with
  | base => exact hf
  | flip _ ih => exact ih.flip
  | rotate h hi e ih => exact ih.rotate (d.avoid _ h) hi e

theorem tag_follows (d : Corridor G w p n R S Y)
    (ha : a ∈ ends G p n) (hy : y ∉ S) (e : G.Adj a y) :
    runTag p n S a = runTag p n S y := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp ha
  obtain ⟨j,hj,rfl⟩ := (hr.maxLine d.path).head_on e
  ext t
  rw [mem_runTag,mem_runTag]
  have he (ht : t ≤ n) (hs : p t ∈ S) :=
    (d.band hr (before_band d.path.toLine ht hs)).edge (d.avoid _ hr) hj e hy
  exact ⟨fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mpr h.2.2⟩⟩

theorem tag_same (d : Corridor G w p n R S Y) :
    ∀ a ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj a y → runTag p n S a = runTag p n S y :=
  fun _ ha _ hy e => d.tag_follows ha (d.end_out hy) e

/-- Replace run starts by an independent set of exposed endpoints,
    retaining the start of every run not visited by the set. -/
theorem complete_tags (d : Corridor G w p n R S Y)
    (sub : A ⊆ ends G p n) (hi : Stable G A) :
    ∃ B ⊆ Y, Stable G B ∧ A.card + (S.card+1) ≤ B.card + (labels A (runTag p n S)).card := by
  let L := labels A (runTag p n S)
  let U := Plus p n S
  let J := U.filter fun v => runTag p n S v ∉ L
  have hJ : J ⊆ U := filter_subset _ _
  have off {v : V} (hv : v ∈ J) := (mem_filter.mp hv).2
  have ap : Apart G A J := by
    refine ⟨Finset.disjoint_left.mpr (fun _ ha hj => off hj (mem_image_of_mem _ ha)),?_⟩
    intro v hv t ht e
    have hS := Finset.disjoint_left.mp d.sides.left (d.sides.inner (hJ ht))
    exact off ht (mem_image.mpr ⟨v,hv,d.tag_follows (sub hv) hS e⟩)
  have sj : Stable G J := fun _ hv _ ht => d.sides.stable _ (hJ hv) _ (hJ ht)
  refine ⟨A ∪ J,union_subset (fun _ hv => d.end_in (sub hv))
    (hJ.trans d.sides.inner),ap.join_stable hi sj,?_⟩
  have bound : (U \ J).card ≤ L.card := by
    have h : (U \ J).image (runTag p n S) ⊆ L := by
      intro l hl
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
      obtain ⟨hu,hj⟩ := mem_sdiff.mp hv
      exact Classical.byContradiction (fun hn => hj (mem_filter.mpr ⟨hu,hn⟩))
    rw [← card_image_of_injOn (f := runTag p n S)
      (s := U \ J) (fun _ ha _ hb => d.tag_inj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1)]
    exact card_le_card h
  rw [card_union_of_disjoint ap.1]
  have eq : U.card = S.card+1 := d.sides.size
  rw [card_sdiff_of_subset hJ,eq] at bound
  change _ ≤ _ + L.card
  omega

theorem tag_flanks (d : Corridor G w p n R S Y) (g : Gap p n (ends G p n) b)
    (no : b ∉ rootGaps p n (ends G p n) S) :
    ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ S ∧
      runTag p n S (p (b.1-1)) = runTag p n S (p j) := by
  have a := g.pos
  have noS : ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ S := by
    intro j hj hj'
    by_cases e : j = b.1-1
    · rw [e]
      exact d.end_out g.prev
    by_cases f : j = b.2+1
    · rw [f]
      exact d.end_out g.next
    exact fun h => no (mem_rootGaps.mpr ⟨g,j,by omega,by omega,h⟩)
  intro j hj hj'
  exact ⟨noS j hj hj',tag_eq d.path.toLine hj (hj'.trans g.lt)
    (fun i hi hi' => noS _ hi.le (hi'.trans hj'))⟩

variable [DecidableRel G.Adj]

theorem hit_flanks (d : Corridor G w p n R S Y) (g : Gap p n (ends G p n) b)
    (no : b ∉ rootGaps p n (ends G p n) S)
    (hm : c ∈ marks G p (ends G p n) (runTag p n S) b) :
    runTag p n S (p (b.1-1)) = c ∧ runTag p n S (p (b.2+1)) = c := by
  have all := d.tag_flanks g no
  have pos := g.pos
  have ord := g.ord
  have at_edge (j : ℕ) (hj : b.1 ≤ j) (hj' : j ≤ b.2)
      {a : V} (ha : Part (ends G p n) (runTag p n S) c a)
      (e : G.Adj a (p j)) : runTag p n S (p (b.1-1)) = c := by
    obtain ⟨out,eq⟩ := all j (by omega) (by omega)
    exact eq.trans ((d.tag_follows ha.1 out e).symm.trans ha.2)
  obtain ⟨a,ha,e⟩ := mem_marks.mp hm
  have left : runTag p n S (p (b.1-1)) = c :=
    e.elim (at_edge _ le_rfl ord ha) (at_edge _ ord le_rfl ha)
  exact ⟨left,(all (b.2+1) (by omega) le_rfl).2.symm.trans left⟩

/-- Even an arbitrary exceptional label occurs at a gap with a separator. -/
theorem tag_incident (d : Corridor G w p n R S Y)
    (mem : c ∈ labels (ends G p n) (runTag p n S)) :
    ∃ b ∈ rootGaps p n (ends G p n) S,
      c ∈ marks G p (ends G p n) (runTag p n S) b := by
  have home : Reach G p n p := .base
  have l := d.path.toLine
  by_cases hc : c = runTag p n S (p n)
  · obtain ⟨s,hs⟩ := d.active
    obtain ⟨i,hi,rfl⟩ := d.onPath _ hs
    let J := (range (n+1)).filter fun j => p j ∈ S
    obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩⟩
    obtain ⟨hj,hsj⟩ := mem_filter.mp hj
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    have off : p j ∉ ends G p n := fun h => d.end_out h hsj
    obtain ⟨b,hb,lo,hi⟩ := index_gap home.first home.last hjn off
    have g := mem_gaps.mp hb
    have eq : runTag p n S (p (b.2+1)) = c := by
      rw [hc]
      apply tag_eq l g.lt le_rfl
      intro t ht ht' hst
      have : t ≤ j := hmax t (mem_filter.mpr ⟨mem_range.mpr (by omega),hst⟩)
      omega
    exact ⟨b,mem_rootGaps.mpr ⟨g,j,lo,hi,hsj⟩,
      mem_marks.mpr ⟨_,⟨g.next,eq⟩,.inr (l.adj b.2 g.lt).symm⟩⟩
  obtain ⟨a,ha,ea⟩ := mem_labels.mp mem
  obtain ⟨i,hi,rfl⟩ := end_on ha
  let J := (range (n+1)).filter fun j => p j ∈ ends G p n ∧ runTag p n S (p j) = c
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,ea⟩⟩
  obtain ⟨hj,hE,eq⟩ := mem_filter.mp hj
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have lt : j < n := lt_of_le_of_ne hjn (by rintro rfl; exact hc eq.symm)
  have off : p (j+1) ∉ ends G p n := by
    intro h
    have e := (d.tag_same _ hE _ h (l.adj j lt)).symm.trans eq
    have : j+1 ≤ j := hmax (j+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),h,e⟩)
    omega
  obtain ⟨b,hb,lo,hi⟩ := index_gap home.first home.last lt off
  have g := mem_gaps.mp hb
  have le : b.1 = j+1 := by
    by_contra ne
    exact g.off j (by omega) (by omega) hE
  refine ⟨b,?_,mem_marks.mpr ⟨_,⟨hE,eq⟩,.inl (by rw [le]; exact l.adj j lt)⟩⟩
  by_contra no
  have e := (d.tag_flanks g no (b.2+1) (by omega) le_rfl).2
  rw [le,Nat.add_sub_cancel,eq] at e
  have := g.lt
  have : b.2+1 ≤ j := hmax (b.2+1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),g.next,e.symm⟩)
  omega

end Corridor
end Wow199.Alpha

end

/- RunContacts -/
section
/- At a free end cut the path at the nearest separator. On this
   shorter path a suitable initial set has a small boundary. Every
   further neighbor lies at the first point of a distinct marked gap. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha.Corridor
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q r : ℕ → V} {n i j t k l : ℕ} {w x y : V} {S R Y C : Finset V}
    {b : ℕ × ℕ} {c : Finset ℕ}

theorem first_root (d : Corridor G w p n R S Y) (h : Reach G p n q) :
    ∃ t, 0 < t ∧ t ≤ n ∧ q t ∈ S ∧ ∀ i, i < t → q i ∉ S := by
  obtain ⟨s,hs⟩ := d.active
  obtain ⟨i,hi,rfl⟩ := h.same.mpr (d.onPath _ hs)
  let J := (range (n+1)).filter fun j => q j ∈ S
  obtain ⟨j,hj,hmin⟩ := J.exists_min_image id
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩⟩
  obtain ⟨hr,hS⟩ := mem_filter.mp hj
  have bound := Nat.le_of_lt_succ (mem_range.mp hr)
  refine ⟨j,Nat.pos_of_ne_zero (by rintro rfl; exact d.end_out h.first hS),bound,hS,?_⟩
  intro m hm hsm
  exact hm.not_ge (hmin m (mem_filter.mpr ⟨mem_range.mpr (by omega),hsm⟩))

omit [Fintype V] in
theorem own_tag (d : Corridor G w p n R S Y) (h : Reach G p n q) (ht : t ≤ n)
    (off : ∀ i, i < t → q i ∉ S) (hi : i < t) :
    runTag p n S (q i) = runTag p n S (q 0) := by
  ext j
  rw [mem_runTag,mem_runTag]
  have e (hj : j ≤ n) (hs : p j ∈ S) :=
    (d.band h (before_band d.path.toLine hj hs)).along (hi.le.trans ht)
      (fun _ hu => off _ (hu.trans_lt hi))
  exact ⟨fun a => ⟨a.1,a.2.1,(e a.1 a.2.1).mpr a.2.2⟩,
    fun a => ⟨a.1,a.2.1,(e a.1 a.2.1).mp a.2.2⟩⟩

theorem local_tag (d : Corridor G w p n R S Y) (h : Reach G p n q)
    (pos : 0 < t) (ht : t ≤ n) (off : ∀ i, i < t → q i ∉ S)
    (hx : x ∈ moving G q t) :
    Part (ends G p n) (runTag p n S) (runTag p n S (q 0)) x := by
  have he := moving_sub h ((LeftReach.lift_moving .base ht) hx)
  obtain ⟨j,hj,rfl⟩ := ShortHead.mem_front.mp
    (ShortHead.moving_front (ShortHead.line_part (h.line d.path.toLine) ht) pos hx)
  exact ⟨he,d.own_tag h ht off hj⟩

theorem later_root (d : Corridor G w p n R S Y) (h : Reach G p n q)
    (ht : t ≤ n) (hs : q t ∈ S)
    (hx : x ∈ moving G q t) (e : G.Adj x y) (out : ¬On q t y) :
    ∃ j, t < j ∧ j ≤ n ∧ q j = y ∧ y ∈ S ∧ q (j-1) ∈ ends G p n := by
  obtain ⟨a,ha,rfl⟩ := mem_moving.mp hx
  have hr := (ha.extend ht .base).reach h
  obtain ⟨j,hj,rfl⟩ := h.same.mpr (hr.stays (d.path.toSealed) e)
  have lt : t < j := lt_of_not_ge (fun hjt => out ⟨j,hjt,rfl⟩)
  have edge : G.Adj (a 0) (a j) := by rwa [ha.fixed lt.le]
  have pre := hr.prev_mem hj edge
  rw [ha.fixed (by omega : t ≤ j-1)] at pre
  refine ⟨j,lt,hj,rfl,?_,pre⟩
  by_contra no
  exact d.avoid _ hr ⟨t,j,lt,hj,by rwa [ha.last],by rwa [ha.fixed lt.le],edge⟩

theorem outside_cut (d : Corridor G w p n R S Y) (hs : CutBound G k)
    (sub : C ⊆ ends G p n) (ne : C.Nonempty) : k ≤ (fringe G C).card := by
  obtain ⟨u,hu⟩ := d.sides.exterior
  obtain ⟨v,hv⟩ := ne
  have out := d.missed _ hu
  have off : u ∉ fringe G C := by
    intro hm
    obtain ⟨_,a,ha,e⟩ := mem_fringe.mp hm
    exact d.path.end_avoids out (sub ha) e.symm
  apply hs
  refine closed_cut hv (fun hx => out (end_on (sub hx)))
    (fun h => (mem_fringe.mp h).1 hv) off ?_
  intro a ha b e
  by_cases hb : b ∈ C
  · exact .inl hb
  exact .inr (mem_fringe.mpr ⟨hb,a,ha,e⟩)

/-- In the chosen orientation a later neighbor of a locally exposable
    point is the first vertex of its entire gap. -/
theorem later_front (d : Corridor G w p n R S Y) (h : Reach G p n q)
    (ht : t ≤ n) (hs : q t ∈ S) (hx : x ∈ moving G q t)
    (e : G.Adj x y) (out : ¬On q t y)
    {a z : ℕ} (view : GapView p q n (ends G p n) b a z)
    (port : y ∈ portals p b) : q a = y ∧ t < a := by
  obtain ⟨j,lt,hj,rfl,_,he⟩ := d.later_root h ht hs hx e out
  have le := view.le
  have ord := view.ord
  have eq : a = j ∨ z = j := by
    rcases view.endpoints with hdir | hdir <;> rcases mem_portals.mp port with h' | h'
    · exact .inl ((h.line d.path.toLine).inj (ord.trans le) hj (hdir.1.trans h'.symm))
    · exact .inr ((h.line d.path.toLine).inj le hj (hdir.2.trans h'.symm))
    · exact .inr ((h.line d.path.toLine).inj le hj (hdir.2.trans h'.symm))
    exact .inl ((h.line d.path.toLine).inj (ord.trans le) hj (hdir.1.trans h'.symm))
  have : a = j := by
    by_contra ne
    have := eq.resolve_left ne
    exact view.off (j-1) (by omega) (by omega) he
  rw [this]
  exact ⟨rfl,lt⟩


variable [DecidableRel G.Adj]

/-- The cost within one group is an actual stable set in that group.
    Every remaining contact is charged to a separate gap containing a root. -/
theorem local_payment (d : Corridor G w p n R S Y) (hs : CutBound G k)
    (mem : c ∈ labels (ends G p n) (runTag p n S)) :
    ∃ A : Finset V, (∀ x ∈ A, Part (ends G p n) (runTag p n S) c x) ∧ Stable G A ∧
      k ≤ A.card + ((rootGaps p n (ends G p n) S).filter
        (fun b => c ∈ marks G p (ends G p n) (runTag p n S) b)).card := by
  classical
  obtain ⟨a,ha,rfl⟩ := mem_labels.mp mem
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp ha
  obtain ⟨t,pos,tn,sep,off⟩ := d.first_root hq
  obtain ⟨r,l,v⟩ := ShortHead.choose (ShortHead.line_part (hq.line d.path.toLine) tn) pos
  have same := fun x (hx : x ∈ moving G q t) => d.local_tag hq pos tn off hx
  have lb := d.outside_cut hs (C := v.D) (fun _ hv => (same _ (v.sub_D hv)).1)
    ⟨_,v.first_D⟩
  refine ⟨v.P,fun _ hp => same _ (v.sub_P hp),v.stable_P,?_⟩
  rw [v.card_P]
  let U := fringe G v.D \ v.M
  have le : (fringe G v.D).card ≤ v.M.card + U.card := by
    have sub : fringe G v.D ⊆ v.M ∪ U := by
      intro y hy
      by_cases h : y ∈ v.M
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  apply lb.trans
  apply le.trans
  apply Nat.add_le_add_left
  choose! first last view using fun b (hb : b ∈ gaps p n (ends G p n)) =>
    (mem_gaps.mp hb).orientation hq
  apply card_le_card_of_surjOn (fun b => q (first b))
  intro y hy
  obtain ⟨hf,hm⟩ := mem_sdiff.mp hy
  obtain ⟨ny,x,hx,e⟩ := mem_fringe.mp hf
  have out : ¬On q t y := fun h => hm (v.mem_M.mpr ⟨ny,h,_,hx,e.symm⟩)
  obtain ⟨_,_,_,_,hS,_⟩ := d.later_root hq tn sep (v.sub_D hx) e out
  have hx' := same _ (v.sub_D hx)
  obtain ⟨b,hb,port⟩ := at_port (d.path.toSealed) hx'.1 e
    (fun he => d.end_out he hS)
  have g := mem_gaps.mp hb
  have mark : b ∈ rootGaps p n (ends G p n) S := by
    apply mem_rootGaps.mpr
    refine ⟨g,?_⟩
    rcases mem_portals.mp port with eq | eq
    · exact ⟨_,le_rfl,g.ord,eq ▸ hS⟩
    exact ⟨_,g.ord,le_rfl,eq ▸ hS⟩
  refine ⟨b,mem_filter.mpr ⟨mark,mem_marks.mpr ⟨x,hx',?_⟩⟩,
    (d.later_front hq tn sep (v.sub_D hx) e out (view b hb) port).1⟩
  rcases mem_portals.mp port with eq | eq
  · exact .inl (eq ▸ e)
  exact .inr (eq ▸ e)

end Wow199.Alpha.Corridor

end

/- WeightedGap -/
section
/- One label can pay twice when it has two independent contacts or
   a contact with a non-contact neighbour in the same label. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

/-- Every member of this label lies on an induced three-vertex path
    contained in the label. -/
def RichLabel {V I : Type} (G : SimpleGraph V) (E : Finset V) (f : V → I) (c : I) : Prop :=
  ∀ x, Part E f c x → ∃ a b z, Part E f c a ∧ Part E f c b ∧ Part E f c z ∧
    a ≠ b ∧ ¬G.Adj a b ∧ G.Adj a z ∧ G.Adj z b ∧ (x = a ∨ x = b ∨ x = z)

namespace WeightedGap

variable {V I : Type} {G : SimpleGraph V} {E C Q : Finset V}
    {f : V → I} {c : I} {x : V}

/-- On the three-vertex path either both leaves touch the spine, or
    some edge has precisely one vertex touching it. -/
private theorem pair (hx : Part E f c x) (hit : x ∈ C)
    (bonus : RichLabel G E f c ∨ ∃ a b, Part E f c a ∧ Part E f c b ∧
      a ≠ b ∧ ¬G.Adj a b ∧ a ∈ C ∧ b ∈ C) :
    ∃ v y, Part E f c v ∧ Part E f c y ∧ v ∈ C ∧ y ≠ v ∧
      ((y ∈ C ∧ ¬G.Adj y v) ∨ (y ∉ C ∧ G.Adj y v)) := by
  rcases bonus with rich | ⟨a,b,ha,hb,ne,no,ca,cb⟩
  · obtain ⟨a,b,z,ha,hb,hz,ne,no,az,zb,which⟩ := rich x hx
    by_cases ca : a ∈ C
    · by_cases cb : b ∈ C
      · exact ⟨a,b,ha,hb,ca,ne.symm,.inl ⟨cb,fun e => no e.symm⟩⟩
      by_cases cz : z ∈ C
      · exact ⟨z,b,hz,hb,cz,zb.ne.symm,.inr ⟨cb,zb.symm⟩⟩
      exact ⟨a,z,ha,hz,ca,az.ne.symm,.inr ⟨cz,az.symm⟩⟩
    by_cases cz : z ∈ C
    · exact ⟨z,a,hz,ha,cz,az.ne,.inr ⟨ca,az⟩⟩
    have cb : b ∈ C := by
      rcases which with rfl | rfl | rfl
      · exact (ca hit).elim
      · exact hit
      exact (cz hit).elim
    exact ⟨b,z,hb,hz,cb,zb.ne,.inr ⟨cz,zb⟩⟩
  exact ⟨a,b,ha,hb,ca,ne.symm,.inl ⟨cb,fun e => no e.symm⟩⟩

variable [DecidableEq V] [DecidableEq I]

/-- Build one induced tree over the common spine Q. The induction
    remembers the labels already used, hence all vertices of a new
    label miss the vertices added at earlier steps. -/
private theorem grow (tree : Sprout G Q) (off : Disjoint Q E) (sub : C ⊆ E)
    (attach : ∀ x ∈ E, x ∈ C ↔ Hits G x Q)
    (unique : ∀ x ∈ E, ∀ v ∈ Q, ∀ w ∈ Q, G.Adj x v → G.Adj x w → v = w)
    (same : ∀ x ∈ E, ∀ y ∈ E, G.Adj x y → f x = f y)
    (D : Finset I) (hd : ∀ c ∈ D, RichLabel G E f c ∨ ∃ a b,
      Part E f c a ∧ Part E f c b ∧ a ≠ b ∧ ¬G.Adj a b ∧ a ∈ C ∧ b ∈ C)
    (A : Finset I) (ha : A ⊆ C.image f) :
    ∃ L : Finset V, (∀ v ∈ L, v ∈ E ∧ f v ∈ A) ∧ Sprout G (Q ∪ L) ∧
      L.card = A.card + (D ∩ A).card := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simpa using tree,by simp⟩
  | @insert c A out ih =>
    obtain ⟨L,labels,old,size⟩ := ih ((subset_insert _ _).trans ha)
    obtain ⟨v,hv,eq⟩ := mem_image.mp (ha (mem_insert_self c A))
    have pv : Part E f c v := ⟨sub hv,eq⟩
    have pick : ∃ x, Part E f c x ∧ x ∈ C ∧
        (c ∈ D → ∃ y, Part E f c y ∧ y ≠ x ∧
          ((y ∈ C ∧ ¬G.Adj y x) ∨ (y ∉ C ∧ G.Adj y x))) := by
      by_cases h : c ∈ D
      · obtain ⟨x,y,hx,hy,cx,ne,both⟩ := pair pv hv (hd c h)
        exact ⟨x,hx,cx,fun _ => ⟨y,hy,ne,both⟩⟩
      exact ⟨v,pv,hv,fun hc => (h hc).elim⟩
    obtain ⟨x,hx,cx,extra⟩ := pick
    have fresh {u : V} (hu : Part E f c u) : u ∉ Q ∪ L := by
      intro h
      rcases mem_union.mp h with hq | hl
      · exact Finset.disjoint_left.mp off hq hu.1
      exact out (hu.2 ▸ (labels _ hl).2)
    have miss {u : V} (hu : Part E f c u) (z : V) (hz : z ∈ L) : ¬G.Adj u z := by
      intro e
      have tag := (same u hu.1 z (labels _ hz).1 e).symm.trans hu.2
      exact out (tag ▸ (labels _ hz).2)
    have one {u : V} (hu : Part E f c u) (cu : u ∈ C) :
        ∃! t, t ∈ Q ∪ L ∧ G.Adj u t := by
      obtain ⟨t,ht,e⟩ := (attach u hu.1).mp cu
      refine ⟨t,⟨mem_union_left _ ht,e⟩,?_⟩
      rintro z ⟨hz,ez⟩
      rcases mem_union.mp hz with hq | hl
      · exact unique _ hu.1 z hq t ht ez e
      exact (miss hu z hl ez).elim
    obtain ⟨t,⟨ht,e⟩,only⟩ := one hx cx
    have first := old.grow x t (fresh hx) ht e (fun z hz ez => only _ ⟨hz,ez⟩)
    have freshx : x ∉ L := fun h => fresh hx (mem_union_right _ h)
    have tagx (z : V) (hz : z ∈ insert x L) : z ∈ E ∧ f z ∈ insert c A := by
      rcases mem_insert.mp hz with rfl | hl
      · exact ⟨hx.1,mem_insert.mpr (.inl hx.2)⟩
      exact ⟨(labels _ hl).1,mem_insert_of_mem (labels _ hl).2⟩
    by_cases bonus : c ∈ D
    · obtain ⟨y,hy,ne,kind⟩ := extra bonus
      have freshy : y ∉ insert x (Q ∪ L) := fun h => fresh hy ((mem_insert.mp h).resolve_left ne)
      have second : Sprout G (insert y (insert x (Q ∪ L))) := by
        rcases kind with ⟨cy,no⟩ | ⟨cy,edge⟩
        · obtain ⟨w,⟨hw,ew⟩,onlyw⟩ := one hy cy
          refine first.grow y w freshy (mem_insert_of_mem hw) ew ?_
          intro z hz ez
          rcases mem_insert.mp hz with rfl | hz'
          · exact (no ez).elim
          exact onlyw z ⟨hz',ez⟩
        refine first.grow y x freshy (mem_insert_self ..) edge ?_
        intro z hz ez
        rcases mem_insert.mp hz with rfl | hz'
        · rfl
        rcases mem_union.mp hz' with hq | hl
        · exact (cy ((attach _ hy.1).mpr ⟨z,hq,ez⟩)).elim
        exact (miss hy _ hl ez).elim
      refine ⟨insert y (insert x L),?_,by rwa [union_insert,union_insert],?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact ⟨hy.1,mem_insert.mpr (.inl hy.2)⟩
        exact tagx z hz'
      have fy : y ∉ insert x L := fun h =>
        fresh hy (mem_union_right _ ((mem_insert.mp h).resolve_left ne))
      have nc : c ∉ D ∩ A := fun h => out (mem_inter.mp h).2
      rw [card_insert_of_notMem fy,card_insert_of_notMem freshx,card_insert_of_notMem out,
        inter_insert_of_mem bonus,card_insert_of_notMem nc,size]
      omega
    refine ⟨insert x L,tagx,by rwa [union_insert],?_⟩
    rw [card_insert_of_notMem freshx,card_insert_of_notMem out,inter_insert_of_notMem bonus,size]
    omega

end WeightedGap

/-- Each marked label contributes one vertex, and each marked label
    in D contributes a second. A gap containing a separator pays for
    two more vertices, using an exterior neighbour if it is a singleton. -/
theorem Gap.weighted_mark_bound {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V}
    {R S Y J : Finset V} {w : V} {f : V → I} {b : ℕ × ℕ}
    (h : Gap p n (ends G p n) b) (hp : MaxLine G w p n) (hm : ∀ z ∈ R, ¬On p n z)
    (d : Sides G R S Y J) (hin : ends G p n ⊆ Y) (ht : TreeBound G k)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (hs : ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S)
    (D : Finset I) (hd : ∀ c ∈ D, RichLabel G (ends G p n) f c ∨ ∃ a b',
      Part (ends G p n) f c a ∧ Part (ends G p n) f c b' ∧ a ≠ b' ∧ ¬G.Adj a b' ∧
      a ∈ contacts G p (ends G p n) b ∧ b' ∈ contacts G p (ends G p n) b) :
    (marks G p (ends G p n) f b).card + (D ∩ marks G p (ends G p n) f b).card ≤ k := by
  obtain ⟨Q,hQ,inside,left,right⟩ := h.spine hp.toLine
  have off := h.off_block.mono_left inside
  have attach (x : V) (hx : x ∈ ends G p n) :
      x ∈ contacts G p (ends G p n) b ↔ Hits G x Q := by
    constructor
    · intro hc
      rcases (mem_contacts.mp hc).2 with e | e
      · exact ⟨_,left,e⟩
      exact ⟨_,right,e⟩
    rintro ⟨z,hz,ez⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (inside hz)
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    refine mem_contacts.mpr ⟨hx,?_⟩
    rcases h.portal hp.toLine hx lo up ez with he | he
    · exact .inl (he ▸ ez)
    exact .inr (he ▸ ez)
  have unique (x : V) (hx : x ∈ ends G p n) (v : V) (hv : v ∈ Q) (z : V) (hz : z ∈ Q)
      (ev : G.Adj x v) (ez : G.Adj x z) : v = z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (inside hv)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (inside hz)
    exact congrArg p (h.unique_contact hp.toLine hx (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 ev ez)
  obtain ⟨L,labels,tree,count⟩ := WeightedGap.grow hQ off contacts_sub attach unique hcl D hd
    (marks G p (ends G p n) f b) Subset.rfl
  have sub : L ⊆ ends G p n := fun _ hv => (labels _ hv).1
  have dis := off.mono_right sub
  rw [← count]
  by_cases he : b.1 = b.2
  · obtain ⟨i,li,ri,si⟩ := hs
    have ie : i = b.1 := by omega
    subst i
    obtain ⟨z,hz,edge⟩ := d.hit _ si
    have fresh : z ∉ Q ∪ L := by
      intro mem
      rcases mem_union.mp mem with hq | hl
      · exact hm z hz (block_on h.lt.le (inside hq))
      exact Finset.disjoint_left.mp d.split.1 (hin (sub hl)) hz
    have only : ∀ x ∈ Q ∪ L, G.Adj z x → x = p b.1 := by
      intro x hx e
      rcases mem_union.mp hx with hq | hl
      · have hb := inside hq
        simpa [block,← he] using hb
      exact (d.split.2 _ (hin (sub hl)) z hz e.symm).elim
    have bound := ht _ (tree.grow z _ fresh (mem_union_left _ left) edge.symm only).tree
    rw [card_insert_of_notMem fresh,card_union_of_disjoint dis] at bound
    have := card_pos.mpr hQ.inhabited
    omega
  have ne := hp.ne (h.ord.trans h.lt.le) h.lt.le he
  have two := card_le_card (insert_subset left (singleton_subset_iff.mpr right))
  rw [card_pair ne] at two
  have bound := ht _ tree.tree
  rw [card_union_of_disjoint dis] at bound
  omega

end Wow199

end

/- SplitCell -/
section
/- A vertex that lies on no induced three-vertex path of its cell
   splits the cell into its closed neighborhood and the remainder.
   Under the three-vertex hypothesis these are disjoint cliques. -/

open SimpleGraph Finset Wow190
namespace Wow199
namespace SplitCell

variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {f : V → I} {c : I}
  {v x : V} {p : ℕ → V} {n k : ℕ}

theorem refine_cell
    (hcl : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x = f y)
    (two : ∀ a b z, Part X f c a → Part X f c b → Part X f c z →
      a ≠ b → a ≠ z → b ≠ z → ¬G.Adj a b → ¬G.Adj a z → G.Adj b z)
    (hv : Part X f c v)
    (clean : ¬∃ a b z, Part X f c a ∧ Part X f c b ∧ Part X f c z ∧
      a ≠ b ∧ ¬G.Adj a b ∧ G.Adj a z ∧ G.Adj z b ∧ (v = a ∨ v = b ∨ v = z)) :
    ∃ t : V → Bool, t v = true ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → (f x,t x) = (f y,t y)) ∧
      ∀ d : Bool, ∀ x, Part X (fun a => (f a,t a)) (c,d) x →
        ∀ y, Part X (fun a => (f a,t a)) (c,d) y → x ≠ y → G.Adj x y := by
  classical
  let near := fun a => a = v ∨ G.Adj v a
  let t := fun a => decide (near a)
  have step : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → near x → near y := by
    intro x hx y hy e nx
    rcases nx with rfl | vx
    · exact .inr e
    by_contra ny
    have cx : Part X f c x := ⟨hx,(hcl _ hv.1 _ hx vx).symm.trans hv.2⟩
    have cy : Part X f c y := ⟨hy,(hcl _ hx _ hy e).symm.trans cx.2⟩
    exact clean ⟨v,y,x,hv,cy,cx,fun eq => ny (.inl eq.symm),fun vy => ny (.inr vy),
      vx,e,.inl rfl⟩
  refine ⟨t,decide_eq_true (.inl rfl),?_,?_⟩
  · intro x hx y hy e
    have iff : near x ↔ near y := ⟨step _ hx _ hy e,step _ hy _ hx e.symm⟩
    exact Prod.ext (hcl _ hx _ hy e) (by simp [t,iff])
  intro d x hx y hy ne
  have cx : Part X f c x := ⟨hx.1,congrArg Prod.fst hx.2⟩
  have cy : Part X f c y := ⟨hy.1,congrArg Prod.fst hy.2⟩
  have tx : t x = d := congrArg Prod.snd hx.2
  have ty : t y = d := congrArg Prod.snd hy.2
  cases d with
  | false =>
    have nx : ¬near x := of_decide_eq_false tx
    have ny : ¬near y := of_decide_eq_false ty
    exact two _ _ _ hv cx cy (fun eq => nx (.inl eq.symm)) (fun eq => ny (.inl eq.symm))
      ne (fun vx => nx (.inr vx)) (fun vy => ny (.inr vy))
  | true =>
    have nx : near x := of_decide_eq_true tx
    have ny : near y := of_decide_eq_true ty
    rcases nx with rfl | vx
    · exact ny.resolve_left ne.symm
    rcases ny with rfl | vy
    · exact vx.symm
    exact by_contra fun miss => clean ⟨x,y,v,cx,cy,hv,ne,miss,vx.symm,vy,.inr (.inr rfl)⟩

/-- A gap flanked by the original label separates the two refined
    labels. A second such gap would have the same refined label on
    both flanks, since its two flanks both follow the first gap. -/
theorem missing [DecidableEq I] (B : Finset (ℕ × ℕ)) (t : V → Bool)
    (runs : ∀ d : Bool, Run X (fun x => (f x,t x)) (c,d) p n)
    (flanks : ∀ b ∈ B, Gap p n X b ∧ Part X f c (p (b.1-1)) ∧ Part X f c (p (b.2+1))) :
    B.card ≤ 1 ∧ (B.Nonempty → (c,false) ∈ labels X (fun x => (f x,t x))) := by
  have diff {b : ℕ × ℕ} (hb : b ∈ B) {i : ℕ} (bi : b.1 ≤ i) (hn : i ≤ n)
      (hi : Part X f c (p i)) : t (p (b.1-1)) ≠ t (p i) := by
    intro eq
    obtain ⟨g,a,_⟩ := flanks _ hb
    have run := runs (t (p i)) (b.1-1) b.1 i (by omega) bi hn
      ⟨a.1,Prod.ext a.2 eq⟩ ⟨hi.1,Prod.ext hi.2 rfl⟩
    exact g.off _ le_rfl g.ord run.1
  have ordered {a b : ℕ × ℕ} (ha : a ∈ B) (hb : b ∈ B) (lt : a.1 < b.1) : False := by
    obtain ⟨g,left,right⟩ := flanks _ hb
    have ord := g.ord
    have le := g.lt
    have ab := diff ha (by omega) (by omega) left
    have ac := diff ha (by omega) g.lt right
    have bc := diff hb (by omega) g.lt right
    cases e : t (p (a.1-1)) <;> cases f' : t (p (b.1-1)) <;>
      cases g' : t (p (b.2+1)) <;> simp_all only [ne_eq,not_true_eq_false]
  constructor
  · apply card_le_one.mpr
    intro a ha b hb
    rcases lt_trichotomy a.1 b.1 with lt | eq | lt
    · exact (ordered ha hb lt).elim
    · have ga := (flanks _ ha).1
      have gb := (flanks _ hb).1
      exact ga.eq_of_meet gb le_rfl ga.ord eq.ge (eq.le.trans gb.ord)
    exact (ordered hb ha lt).elim
  rintro ⟨b,hb⟩
  obtain ⟨g,left,right⟩ := flanks _ hb
  have ne := diff hb (Nat.le_succ_of_le g.ord) g.lt right
  apply mem_labels.mpr
  cases e : t (p (b.1-1)) with
  | false => exact ⟨_,left.1,Prod.ext left.2 e⟩
  | true =>
    have eq : t (p (b.2+1)) = false := by
      cases e' : t (p (b.2+1)) with
      | false => rfl
      | true => exact (ne (e.trans e'.symm)).elim
    exact ⟨_,right.1,Prod.ext right.2 eq⟩

/-- The two incidence counts add. A repeated gap is paid for either
    by a nonadjacent pair on a root gap or by the unique omitted gap. -/
theorem count {A : Type} [DecidableEq A] {L R B C D : Finset A}
    (hk : 4 ≤ k) (left : k ≤ L.card) (right : B.Nonempty → k ≤ R.card)
    (one : B.card ≤ 1) (cover : L ∪ R ⊆ C ∪ B) (repeatHit : L ∩ R ⊆ D ∪ B) :
    k ≤ C.card + D.card := by
  have bound := (card_le_card cover).trans (card_union_le ..)
  rcases B.eq_empty_or_nonempty with empty | nonempty
  · have le : L.card ≤ (L ∪ R).card := card_le_card subset_union_left
    rw [empty,card_empty] at bound
    omega
  have r := right nonempty
  have extra := (card_le_card repeatHit).trans (card_union_le ..)
  have eq := card_union_add_card_inter L R
  omega

end SplitCell

open scoped Classical in
/-- A cell containing a vertex on no induced three-vertex path
    contributes at least k root-gap incidences when a second charge
    is allowed for two mutually nonadjacent contacts of that cell. -/
theorem split_cell_degree {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {f : V → I}
    {c : I} {u : V} {S : Finset V}
    (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u) (hs : CutBound G k)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (flanks : ∀ b, Gap p n (ends G p n) b → b ∉ Alpha.rootGaps p n (ends G p n) S →
      c ∈ marks G p (ends G p n) f b →
      f (p (b.1-1)) = c ∧ f (p (b.2+1)) = c)
    (two : ∀ a b z, Part (ends G p n) f c a → Part (ends G p n) f c b →
      Part (ends G p n) f c z → a ≠ b → a ≠ z → b ≠ z →
      ¬G.Adj a b → ¬G.Adj a z → G.Adj b z)
    (split : ∃ v, Part (ends G p n) f c v ∧
      ¬∃ a b z, Part (ends G p n) f c a ∧ Part (ends G p n) f c b ∧
        Part (ends G p n) f c z ∧ a ≠ b ∧ ¬G.Adj a b ∧ G.Adj a z ∧ G.Adj z b ∧
        (v=a ∨ v=b ∨ v=z)) (hk : 4 ≤ k) :
    k ≤ ((Alpha.rootGaps p n (ends G p n) S).filter
          (fun b => c ∈ marks G p (ends G p n) f b)).card +
      ((Alpha.rootGaps p n (ends G p n) S).filter
        (fun b => ∃ a b', Part (ends G p n) f c a ∧ Part (ends G p n) f c b' ∧
          a ≠ b' ∧ ¬G.Adj a b' ∧ a ∈ contacts G p (ends G p n) b ∧
          b' ∈ contacts G p (ends G p n) b)).card := by
  obtain ⟨v,hv,clean⟩ := split
  obtain ⟨t,tv,closed,clique⟩ := SplitCell.refine_cell hcl two hv clean
  let X := ends G p n
  let g := fun x => (f x,t x)
  let F := Alpha.rootGaps p n X S
  let B := (gaps p n X).filter (fun b => b ∉ F ∧ c ∈ marks G p X f b)
  let row := fun d : Bool => (gaps p n X).filter (fun b => (c,d) ∈ marks G p X g b)
  have runs : ∀ d : Bool, Run X g (c,d) p n :=
    fun d => local_label_run hp.toLine closed (clique d)
  have degree (d : Bool) (mem : (c,d) ∈ labels X g) : k ≤ (row d).card :=
    local_label_degree hc hp ho hs closed (clique d) mem
  have left : (c,true) ∈ labels X g := mem_labels.mpr ⟨v,hv.1,Prod.ext hv.2 tv⟩
  have sides : ∀ b ∈ B, Gap p n X b ∧ Part X f c (p (b.1-1)) ∧ Part X f c (p (b.2+1)) := by
    intro b hb
    obtain ⟨hg,out,mark⟩ := mem_filter.mp hb
    have gap := mem_gaps.mp hg
    obtain ⟨l,r⟩ := flanks b gap out mark
    exact ⟨gap,⟨gap.prev,l⟩,gap.next,r⟩
  obtain ⟨one,right⟩ := SplitCell.missing B t runs sides
  have witness {d : Bool} {b : ℕ × ℕ} (hb : b ∈ row d) :
      ∃ x, Part X f c x ∧ t x = d ∧ x ∈ contacts G p X b := by
    obtain ⟨x,hx,e⟩ := mem_marks.mp (mem_filter.mp hb).2
    exact ⟨x,⟨hx.1,congrArg Prod.fst hx.2⟩,congrArg Prod.snd hx.2,
      mem_contacts.mpr ⟨hx.1,e⟩⟩
  have transfer {d : Bool} {b : ℕ × ℕ} (hb : b ∈ row d) :
      b ∈ F.filter (fun a => c ∈ marks G p X f a) ∪ B := by
    obtain ⟨x,hx,_,hit⟩ := witness hb
    have mark : c ∈ marks G p X f b := mem_image.mpr ⟨x,hit,hx.2⟩
    by_cases root : b ∈ F
    · exact mem_union_left _ (mem_filter.mpr ⟨root,mark⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hb).1,root,mark⟩)
  refine SplitCell.count hk (degree true left) (fun h => degree false (right h)) one ?_ ?_
  · intro b hb
    exact (mem_union.mp hb).elim (fun h => transfer h) (fun h => transfer h)
  intro b hb
  obtain ⟨a,h⟩ := mem_inter.mp hb
  rcases mem_union.mp (transfer a) with root | off
  · obtain ⟨y,hy,ty,ey⟩ := witness a
    obtain ⟨z,hz,tz,ez⟩ := witness h
    have ne : t y ≠ t z := by rw [ty,tz]; decide
    have miss : ¬G.Adj y z := fun e => ne (congrArg Prod.snd (closed _ hy.1 _ hz.1 e))
    exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp root).1,y,z,hy,hz,
      fun eq => ne (congrArg t eq),miss,ey,ez⟩)
  exact mem_union_right _ off

end Wow199

end

/- GapBalance -/
section
/- Two distinct labels must contribute strictly less than k. A label
   containing no independent triple always pays its full share. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

def bills {I B : Type} [DecidableEq I] (F : Finset B) (M D : B → Finset I) (c : I) : ℕ :=
  (F.filter (fun b => c ∈ M b)).card + (F.filter (fun b => c ∈ D b)).card

theorem bill_sum {I B : Type} [DecidableEq I] (X : Finset I)
    (F : Finset B) (M : B → Finset I) :
    ∑ c ∈ X, (F.filter fun b => c ∈ M b).card ≤ ∑ b ∈ F, (M b).card := by
  calc
    _ = ∑ b ∈ F, (X.filter fun c => c ∈ M b).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c b => c ∈ M b)
        (s := X) (t := F)
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      rw [filter_mem_eq_inter]
      exact card_le_card inter_subset_right

theorem two_short {I B : Type} [DecidableEq I] (X : Finset I)
    (F : Finset B) (M D : B → Finset I) {k : ℕ}
    (size : F.card < X.card) (hit : ∀ c ∈ X, ∃ b ∈ F, c ∈ M b)
    (cap : ∀ b ∈ F, (M b).card + (D b).card ≤ k) :
    ∃ c ∈ X, ∃ d ∈ X, c ≠ d ∧ bills F M D c < k ∧ bills F M D d < k := by
  have ub : ∑ c ∈ X, bills F M D c ≤ F.card * k := by
    unfold bills
    rw [sum_add_distrib]
    apply (Nat.add_le_add (bill_sum X F M) (bill_sum X F D)).trans
    rw [← sum_add_distrib,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum cap
  have each (e : I) (he : e ∈ X) : ∃ d ∈ X, e ≠ d ∧ bills F M D d < k := by
    by_contra! high
    have lower : (X.erase e).card * k ≤ ∑ c ∈ X.erase e, bills F M D c := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun c hc => high c (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
    obtain ⟨b,hb,h⟩ := hit e he
    have pos : 0 < bills F M D e := (card_pos.mpr
      (show (F.filter fun b => e ∈ M b).Nonempty from ⟨b,mem_filter.mpr ⟨hb,h⟩⟩)).trans_le
        (Nat.le_add_right ..)
    have eq := card_erase_add_one he
    have le : F.card * k ≤ (X.erase e).card * k := Nat.mul_le_mul_right _ (by omega)
    rw [← sum_erase_add _ _ he] at ub
    omega
  obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt size)
  obtain ⟨c,hc,_,small⟩ := each e he
  obtain ⟨d,hd,ne,short⟩ := each c hc
  exact ⟨c,hc,d,hd,ne,small,short⟩

variable {V I : Type} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ → V} {n k : ℕ} {w : V} {E S R Y : Finset V}
  {c : I} {b : ℕ × ℕ} {f : V → I}

def Bonus (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (E : Finset V) (f : V → I) (b : ℕ × ℕ) (c : I) : Prop :=
  RichLabel G E f c ∨ ∃ a z, Part E f c a ∧ Part E f c z ∧ a ≠ z ∧ ¬G.Adj a z ∧
    a ∈ contacts G p E b ∧ z ∈ contacts G p E b

noncomputable def twice (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (E : Finset V) (f : V → I) (b : ℕ × ℕ) : Finset I := by
  classical
  exact (marks G p E f b).filter (Bonus G p E f b)

omit [DecidableEq V] in
theorem mem_twice : c ∈ twice G p E f b ↔ c ∈ marks G p E f b ∧ Bonus G p E f b c := by
  classical
  exact mem_filter

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem three_in_class (lim : ∀ A : Finset V, (∀ x ∈ A, Part E f c x) →
    Stable G A → A.card ≤ 2) :
    ∀ a b z, Part E f c a → Part E f c b → Part E f c z → a ≠ b → a ≠ z → b ≠ z →
      ¬G.Adj a b → ¬G.Adj a z → G.Adj b z := by
  classical
  intro a b z ha hb hz ab az bz nab naz
  by_contra nbz
  have same : ∀ v ∈ ({a,b,z} : Finset V), Part E f c v := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hi : Stable G {a,b,z} := by
    intro v hv u hu e
    simp only [mem_insert,mem_singleton] at hv hu
    rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
    · exact e.ne rfl
    · exact nab e
    · exact naz e
    · exact nab e.symm
    · exact e.ne rfl
    · exact nbz e
    · exact naz e.symm
    · exact nbz e.symm
    exact e.ne rfl
  have h := lim _ same hi
  have out : a ∉ ({b,z} : Finset V) := by simp [ab,az]
  rw [card_insert_of_notMem out,card_pair bz] at h
  omega

end Wow199.Alpha


namespace Wow199.Alpha.Corridor

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ → V} {n k : ℕ} {w : V}
  {S R Y : Finset V} {c : Finset ℕ}

theorem pay_or_three (d : Corridor G w p n R S Y)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (mem : c ∈ labels (ends G p n) (runTag p n S))
    (low : bills (rootGaps p n (ends G p n) S) (marks G p (ends G p n) (runTag p n S))
        (twice G p (ends G p n) (runTag p n S)) c < k) :
    ∃ A : Finset V, (∀ x ∈ A, Part (ends G p n) (runTag p n S) c x) ∧
      Stable G A ∧ 3 ≤ A.card := by
  classical
  by_contra! fail
  have lim : ∀ A : Finset V, (∀ x ∈ A, Part (ends G p n) (runTag p n S) c x) →
      Stable G A → A.card ≤ 2 := fun _ h hi => Nat.le_of_lt_succ (fail _ h hi)
  let F := rootGaps p n (ends G p n) S
  let M := marks G p (ends G p n) (runTag p n S)
  let D := twice G p (ends G p n) (runTag p n S)
  change (F.filter fun b => c ∈ M b).card + (F.filter fun b => c ∈ D b).card < k at low
  by_cases rich : RichLabel G (ends G p n) (runTag p n S) c
  · obtain ⟨A,sub,hi,sz⟩ := d.local_payment hs mem
    have bound := lim A sub hi
    have enough : (F.filter fun b => c ∈ M b).card ≤ (F.filter fun b => c ∈ D b).card := by
      apply card_le_card
      intro b hb
      obtain ⟨h,hh⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h,mem_twice.mpr ⟨hh,.inl rich⟩⟩
    change k ≤ A.card + (F.filter fun b => c ∈ M b).card at sz
    omega
  unfold RichLabel at rich
  obtain ⟨v,hv⟩ := not_forall.mp rich
  obtain ⟨inside,no⟩ := not_imp.mp hv
  obtain ⟨u,hu⟩ := d.sides.exterior
  have h := split_cell_degree hc (d.path.toSealed) (d.missed _ hu) hs d.tag_same
    (fun _ g => d.hit_flanks g) (three_in_class lim) ⟨v,inside,no⟩ hk
  apply low.not_ge
  apply h.trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro b hb
  obtain ⟨hf,a,z,ha,hz,diff,no,ma,mz⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hf,mem_twice.mpr ⟨mem_image.mpr ⟨a,ma,ha.2⟩,
    .inr ⟨a,z,ha,hz,diff,no,ma,mz⟩⟩⟩

/-- Two distinct runs each have an independent triple of endpoints.
    Starts from every other run are retained. -/
theorem five_extra (d : Corridor G w p n R S Y)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ A ⊆ Y, Stable G A ∧ S.card+5 ≤ A.card := by
  let E := ends G p n
  let f := runTag p n S
  let F := rootGaps p n E S
  let M := marks G p E f
  let D := twice G p E f
  have cap : ∀ b ∈ F, (M b).card + (D b).card ≤ k := by
    intro b hb
    obtain ⟨g,h⟩ := mem_rootGaps.mp hb
    have hd : D b ⊆ M b := fun _ hi => (mem_twice.mp hi).1
    have bound := g.weighted_mark_bound d.path d.missed d.sides (fun _ he => d.end_in he)
      ht d.tag_same h (D b) (fun _ hi => (mem_twice.mp hi).2)
    rw [inter_eq_left.mpr hd] at bound
    exact bound
  obtain ⟨c,hc',e,he,ne,lo,lo'⟩ := two_short (labels E f) F M D
    (rootGaps_lt d.path.toLine (Reach.last .base)) (fun _ h => d.tag_incident h) cap
  obtain ⟨A,ha,ia,la⟩ := d.pay_or_three hc hk hs hc' lo
  obtain ⟨B,hb,ib,lb⟩ := d.pay_or_three hc hk hs he lo'
  have ap : Apart G A B := by
    refine ⟨Finset.disjoint_left.mpr (fun x h g => ne ((ha x h).2.symm.trans (hb x g).2)),?_⟩
    intro a h b g edge
    exact ne ((ha a h).2.symm.trans ((d.tag_same _ (ha a h).1 _ (hb b g).1 edge).trans (hb b g).2))
  have sub : A ∪ B ⊆ E := union_subset (fun _ h => (ha _ h).1) (fun _ h => (hb _ h).1)
  have few : labels (A ∪ B) f ⊆ {c,e} := by
    intro a h
    obtain ⟨x,hx,rfl⟩ := mem_labels.mp h
    rcases mem_union.mp hx with h | h
    · exact mem_insert.mpr (.inl (ha x h).2)
    exact mem_insert_of_mem (mem_singleton.mpr (hb x h).2)
  have upper := card_le_card few
  rw [card_pair ne] at upper
  obtain ⟨Z,hz,iz,sz⟩ := d.complete_tags sub (ap.join_stable ia ib)
  rw [card_union_of_disjoint ap.1] at sz
  change _ ≤ Z.card + (labels (A ∪ B) f).card at sz
  exact ⟨Z,hz,iz,by omega⟩

end Wow199.Alpha.Corridor


namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ → V} {n k : ℕ} {w u : V} {S R Y I H : Finset V}

theorem Configuration.cross_or_five_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    (∃ q, Reach G p n q ∧ Alpha.Crossing G q n S) ∨
    ∃ A ⊆ Y, Stable G A ∧ S.card+5 ≤ A.card := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  have b : Alpha.Corridor G w p n R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath,
      card_pos.mp ((show 0 < k by omega).trans_le d.wide),fun q h e => no ⟨q,h,e⟩⟩
  exact b.five_extra hc hk hs ht

theorem Configuration.cross_or_five (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    (∃ q, Reach G p n q ∧ Alpha.Crossing G q n S) ∨
    ∃ A ⊆ Y, Stable G A ∧ S.card+5 ≤ A.card :=
  Configuration.cross_or_five_max d (MaxLine.ofLong hp) hc hk hs ht

theorem Configuration.cross_at_five_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    ∃ q, Reach G p n q ∧ Alpha.Crossing G q n S := by
  refine (d.cross_or_five_max hp hc hk hs ht).resolve_right ?_
  rintro ⟨A,hA,hi,h⟩
  have ap : Apart G A {u} := by
    refine ⟨d.split.1.mono hA (singleton_subset_iff.mpr d.outside),?_⟩
    intro x hx v hv
    rw [mem_singleton.mp hv]
    exact d.split.2 x (hA hx) u d.outside
  have stable : Stable G {u} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have upper := ha _ (ap.join_stable hi stable)
  rw [card_union_of_disjoint ap.1,card_singleton] at upper
  have := d.wide
  omega

theorem Configuration.cross_at_five (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    ∃ q, Reach G p n q ∧ Alpha.Crossing G q n S :=
  Configuration.cross_at_five_max d (MaxLine.ofLong hp) hc hk hs ht ha

end Wow199

end
