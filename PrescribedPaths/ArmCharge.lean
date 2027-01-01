import PrescribedPaths.GapBalance
import PrescribedPaths.Road
import PrescribedPaths.ArmBase

/- WeightedSpine -/
section
/- The weighted gap construction works over an arbitrary induced tree.
   Only vertices actually attached to the spine need a unique contact.
   In the second form one distinguished label may intersect the spine. -/
open SimpleGraph Finset WowRadius84
namespace Wow199

namespace SpineCharge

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
    (unique : ∀ x ∈ C, ∀ v ∈ Q, ∀ w ∈ Q, G.Adj x v → G.Adj x w → v = w)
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
      · exact unique _ cu z hq t ht ez e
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

end SpineCharge

variable {V I : Type} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {E C Q : Finset V} {f : V → I} {k : ℕ}

/-- Each marked label extends the spine by a vertex. A marked label
    in D can supply two independent leaves or a two-vertex branch. -/
theorem weighted_spine (ht : TreeBound G k) (sub : C ⊆ E)
    (hcl : ∀ x ∈ E, ∀ y ∈ E, G.Adj x y → f x = f y)
    (tree : Sprout G Q) (off : Disjoint Q E)
    (attach : ∀ x ∈ E, x ∈ C ↔ Hits G x Q)
    (only : ∀ x ∈ C, ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj x z → y = z)
    (D : Finset I) (hd : ∀ c ∈ D, RichLabel G E f c ∨ ∃ a b,
      Part E f c a ∧ Part E f c b ∧ a ≠ b ∧ ¬G.Adj a b ∧ a ∈ C ∧ b ∈ C) :
    Q.card + (C.image f).card + (D ∩ C.image f).card ≤ k+2 := by
  obtain ⟨L,tags,grown,size⟩ :=
    SpineCharge.grow tree off sub attach only hcl D hd (C.image f) Subset.rfl
  have dis : Disjoint Q L := off.mono_right (fun _ hv => (tags _ hv).1)
  have bound := ht _ grown.tree
  rwa [card_union_of_disjoint dis,size,← Nat.add_assoc] at bound

/-- Ignore the label e throughout the construction. Labels in D keep
    their witnesses from the full set because D does not contain e. -/
theorem weighted_spine_except (e : I) (ht : TreeBound G k) (sub : C ⊆ E)
    (hcl : ∀ x ∈ E, f x ≠ e → ∀ y ∈ E, f y ≠ e → G.Adj x y → f x = f y)
    (tree : Sprout G Q) (off : Disjoint Q (E.filter fun x => f x ≠ e))
    (attach : ∀ x ∈ E, f x ≠ e → (x ∈ C ↔ Hits G x Q))
    (only : ∀ x ∈ C, f x ≠ e → ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj x z → y = z)
    (D : Finset I) (out : e ∉ D) (hd : ∀ c ∈ D, RichLabel G E f c ∨ ∃ a b,
      Part E f c a ∧ Part E f c b ∧ a ≠ b ∧ ¬G.Adj a b ∧ a ∈ C ∧ b ∈ C) :
    Q.card + ((C.image f).erase e).card + (D ∩ C.image f).card ≤ k+2 := by
  let E' := E.filter fun x => f x ≠ e
  let C' := C.filter fun x => f x ≠ e
  have sub' : C' ⊆ E' := fun _ hx =>
    mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have cl' : ∀ x ∈ E', ∀ y ∈ E', G.Adj x y → f x = f y := fun x hx y hy =>
    hcl x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have attach' : ∀ x ∈ E', x ∈ C' ↔ Hits G x Q := by
    intro x hx
    obtain ⟨hx,ne⟩ := mem_filter.mp hx
    simpa only [C',mem_filter,and_iff_left ne] using attach x hx ne
  have only' : ∀ x ∈ C', ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj x z → y = z :=
    fun x hx => only x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hd' : ∀ c ∈ D, RichLabel G E' f c ∨ ∃ a b,
      Part E' f c a ∧ Part E' f c b ∧ a ≠ b ∧ ¬G.Adj a b ∧ a ∈ C' ∧ b ∈ C' := by
    intro c hc
    have keep {x : V} (hx : Part E f c x) : f x ≠ e :=
      fun h => out ((hx.2.symm.trans h) ▸ hc)
    have part {x : V} (hx : Part E f c x) : Part E' f c x :=
      ⟨mem_filter.mpr ⟨hx.1,keep hx⟩,hx.2⟩
    rcases hd c hc with rich | ⟨a,b,ha,hb,ne,no,ca,cb⟩
    · left
      intro x hx
      obtain ⟨a,b,z,ha,hb,hz,rest⟩ := rich x ⟨(mem_filter.mp hx.1).1,hx.2⟩
      exact ⟨a,b,z,part ha,part hb,part hz,rest⟩
    exact .inr ⟨a,b,part ha,part hb,ne,no,
      mem_filter.mpr ⟨ca,keep ha⟩,mem_filter.mpr ⟨cb,keep hb⟩⟩
  have image : C'.image f = (C.image f).erase e := by
    ext c
    rw [mem_image,mem_erase,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(mem_filter.mp hx).2,x,(mem_filter.mp hx).1,rfl⟩
    rintro ⟨ne,x,hx,rfl⟩
    exact ⟨x,mem_filter.mpr ⟨hx,ne⟩,rfl⟩
  have inter : D ∩ (C.image f).erase e = D ∩ C.image f := by
    ext c
    rw [mem_inter,mem_erase,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun he => out (he ▸ h.1),h.2⟩⟩
  have bound := weighted_spine ht sub' cl' tree off attach' only' D hd'
  rwa [image,inter] at bound

end Wow199

end

/- RelativeLabel -/
section
/- A gap count only needs a boundary bound on subsets of the cell in
   question. The construction below produces the particular nonempty
   subset whose boundary can be charged to the marked gaps. -/

open SimpleGraph Finset Wow190
namespace Wow199
section

variable {V I : Type} [Fintype V] {G : SimpleGraph V} {p q : ℕ → V}
  {f : V → I} {n j : ℕ}

/-- The clique containing the free end occupies an initial interval.
    Separation of the two ends keeps the interval proper. -/
theorem relative_head_run (hn : 0 < n) (l : Line G p n) (hq : Reach G p n q)
    (far : ¬G.Adj (q 0) (q n))
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f (f (q 0)) x → ∀ y,
      Part (ends G p n) f (f (q 0)) y → x ≠ y → G.Adj x y) :
    ∃ j, HeadRun G p q n f j := by
  classical
  have line := hq.line l
  have first : Part (ends G p n) f (f (q 0)) (q 0) := ⟨hq.first,rfl⟩
  let A := (range (n+1)).filter (fun i => Part (ends G p n) f (f (q 0)) (q i))
  obtain ⟨j,hj,top⟩ := A.exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),first⟩⟩
  obtain ⟨hj,last⟩ := mem_filter.mp hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  have lt : j < n := by
    apply lt_of_le_of_ne le
    rintro rfl
    exact far (clique _ first _ last (line_ne line (Nat.zero_le _) le_rfl hn.ne))
  have early (i : ℕ) (ij : i ≤ j) : Part (ends G p n) f (f (q 0)) (q i) := by
    induction ij using Nat.decreasingInduction with
    | self => exact last
    | of_succ i hi ih =>
      have e := clique _ first _ ih (line_ne line (Nat.zero_le _) (by omega) (by omega))
      have prev : q i ∈ ends G p n := hq.prev_mem (by omega) e
      exact ⟨prev,(hcl _ prev _ ih.1 (line.adj i (by omega))).trans ih.2⟩
  have cover (i) (hi : i ≤ n) : Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j :=
    ⟨fun h => top i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩),early i⟩
  refine ⟨j,lt,cover,fun h => ?_⟩
  have next := (hcl _ last.1 _ h (line.adj j lt)).symm.trans last.2
  exact Nat.not_succ_le_self _ ((cover _ lt).mp ⟨h,next⟩)

variable [DecidableEq V] [DecidableEq I]

/-- The movable part of the initial interval has at most one boundary
    vertex per pivot. If its last vertex cannot be exposed then it
    replaces the nearest pivot, which the movable part cannot see. -/
theorem HeadRun.fringe_pivots (h : HeadRun G p q n f j) (hp : Sealed G p n)
    (hq : Reach G p n q)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f (f (q 0)) x → ∀ y,
      Part (ends G p n) f (f (q 0)) y → x ≠ y → G.Adj x y) :
    (∀ x ∈ moving G q (j+1), Part (ends G p n) f (f (q 0)) x) ∧
      (fringe G (moving G q (j+1))).card ≤ (pivots G p q n f).card := by
  classical
  let J := moving G q (j+1)
  let target := fun i => if i = j+1 ∧ q j ∉ J then q j else q i
  have line := hq.line hp.toLine
  have front : J ⊆ ShortHead.front q (j+1) :=
    ShortHead.moving_front (ShortHead.line_part line h.lt) (Nat.zero_lt_succ _)
  have sub (x : V) (hx : x ∈ J) : Part (ends G p n) f (f (q 0)) x := by
    obtain ⟨i,hi,rfl⟩ := ShortHead.mem_front.mp (front hx)
    exact (h.cover i (hi.le.trans h.lt)).mpr (Nat.le_of_lt_succ hi)
  have first : q 0 ∈ J := LeftReach.first .base
  have early (i : ℕ) (hi : i < j) : LeftReach G q (j+1) (turn q (i+1)) := by
    have lim : i+1 ≤ n := hi.trans_le h.lt.le
    exact .rotate .base (by omega) (clique _ (sub _ first) _ ((h.cover _ lim).mpr hi)
      (line_ne line (Nat.zero_le _) lim (by omega)))
  have near := mem_pivots.mpr (h.near hp.toLine hq)
  refine ⟨sub,le_trans (card_le_card (t := (pivots G p q n f).image target) ?_) card_image_le⟩
  intro y hy
  obtain ⟨out,x,hx,e⟩ := mem_fringe.mp hy
  have px := sub x hx
  obtain ⟨v,hv,h0⟩ := mem_moving.mp hx
  have ex : Expose G q n j x :=
    ⟨v,hv.extend h.lt .base,h0,fun _ ht => hv.fixed ht⟩
  have on := ((hv.extend h.lt .base).reach hq).stays hp (show G.Adj (v 0) y by rwa [h0])
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr on
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (out (by simpa [turn] using (early i hij).first)).elim
  · have miss : q i ∉ J := out
    exact mem_image.mpr ⟨_,near,by simp [target,miss]⟩
  have off : q i ∉ ends G p n := by
    intro hi'
    have tag := (hcl _ px.1 _ hi' e).symm.trans px.2
    exact hji.not_ge ((h.cover i hi).mp ⟨hi',tag⟩)
  by_cases step : i = j+1
  · subst i
    have last : q j ∈ J := by
      obtain ⟨t,ht,rfl⟩ := ShortHead.mem_front.mp (front hx)
      rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl | lt
      · exact hx
      have edge : G.Adj (turn q (t+1) 0) (turn q (t+1) (j+1)) := by
        simpa [turn,show ¬j+1 < t+1 by omega] using e
      have hm := ((early t lt).rotate le_rfl edge).first
      simpa [turn,show ¬j < t+1 by omega] using hm
    exact mem_image.mpr ⟨_,near,by simp [target,last]⟩
  exact mem_image.mpr ⟨i,mem_pivots.mpr (h.pivot hq px ex (by omega) hi off e),
    by simp [target,step]⟩

end

/-- There is a nonempty subset of the specified cell, separated from
    the omitted vertex, with boundary bounded by the marked gaps. -/
theorem local_label_boundary {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V}
    {u : V} {f : V → I} {c : I}
    (hn : 0 < n) (far : ∀ q, Reach G p n q → ¬G.Adj (q 0) (q n))
    (hp : Sealed G p n) (ho : ¬On p n u)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f c x → ∀ y,
      Part (ends G p n) f c y → x ≠ y → G.Adj x y)
    (mem : c ∈ labels (ends G p n) f) :
    ∃ J : Finset V, J.Nonempty ∧ (∀ x ∈ J, Part (ends G p n) f c x) ∧
      u ∉ J ∪ fringe G J ∧
      (fringe G J).card ≤ ((gaps p n (ends G p n)).filter
        (fun b => c ∈ marks G p (ends G p n) f b)).card := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp mem
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  obtain ⟨j,hj⟩ := relative_head_run hn hp.toLine hq (far _ hq) hcl clique
  obtain ⟨sub,count⟩ := hj.fringe_pivots hp hq hcl clique
  refine ⟨moving G q (j+1),⟨q 0,LeftReach.first .base⟩,sub,?_,count.trans ?_⟩
  · intro h
    rcases mem_union.mp h with m | m
    · exact ho (end_on (sub _ m).1)
    obtain ⟨_,a,ha,e⟩ := mem_fringe.mp m
    exact hp.end_avoids ho (sub _ ha).1 e.symm
  choose! first last view using fun b (hb : b ∈ gaps p n (ends G p n)) =>
    (mem_gaps.mp hb).orientation hq
  apply card_le_card_of_surjOn first
  intro i hi
  have pivot := mem_pivots.mp hi
  obtain ⟨x,hx,e⟩ := pivot.hit
  obtain ⟨b,hb,port⟩ := at_port hp hx.1 e pivot.off
  have h := mem_portals.mp port
  refine ⟨b,mem_filter.mpr ⟨hb,mem_marks.mpr ⟨x,hx,?_⟩⟩,
    pivot.starts hp.toLine hq (view b hb) h⟩
  rcases h with he | he
  · exact .inl (he ▸ e)
  exact .inr (he ▸ e)

/-- A lower bound on the boundary inside a single endpoint label is
    sufficient. No cut hypothesis on the rest of the graph is needed. -/
theorem local_relative_degree {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V}
    {u : V} {f : V → I} {c : I}
    (hn : 0 < n) (far : ∀ q, Reach G p n q → ¬G.Adj (q 0) (q n))
    (hp : Sealed G p n) (ho : ¬On p n u)
    (hs : ∀ J : Finset V, J.Nonempty → (∀ x ∈ J, Part (ends G p n) f c x) →
      k ≤ (fringe G J).card)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f c x → ∀ y,
      Part (ends G p n) f c y → x ≠ y → G.Adj x y)
    (mem : c ∈ labels (ends G p n) f) :
    k ≤ ((gaps p n (ends G p n)).filter
      (fun b => c ∈ marks G p (ends G p n) f b)).card := by
  obtain ⟨J,nonempty,sub,_,le⟩ := local_label_boundary hn far hp ho hcl clique mem
  exact (hs J nonempty sub).trans le

open scoped Classical in
/-- A cell containing a vertex on no induced three-vertex path
    contributes at least k root-gap incidences when a second charge
    is allowed for two mutually nonadjacent contacts of that cell. -/
theorem split_relative_degree {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {f : V → I}
    {c : I} {u : V} {S : Finset V}
    (hn : 0 < n) (far : ∀ q, Reach G p n q → ¬G.Adj (q 0) (q n))
    (hp : Sealed G p n) (ho : ¬On p n u)
    (hs : ∀ J : Finset V, J.Nonempty → (∀ x ∈ J, Part (ends G p n) f c x) →
      k ≤ (fringe G J).card)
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
  have degree (d : Bool) (mem : (c,d) ∈ labels X g) : k ≤ (row d).card := by
    apply local_relative_degree hn far hp ho _ closed (clique d) mem
    intro J ne sub
    apply hs J ne
    intro x hx
    have part := sub x hx
    exact ⟨part.1,congrArg Prod.fst part.2⟩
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

/- FirstSpine -/
section
/- Two nonadjacent neighbors of the first separator, one in the old
   first run and one outside the road, anchor the initial spine. -/
open SimpleGraph Finset Wow190 WowRadius84
open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n r : ℕ} {R S Y : Finset V}

private theorem three_points {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (ne : a ≠ c) (miss : ¬G.Adj a c) :
    Sprout G {a,b,c} ∧ ({a,b,c} : Finset V).card = 3 := by
  have pair : Sprout G {b,c} := .grow (.start c) b c
    (fun h => bc.ne (mem_singleton.mp h)) (mem_singleton_self _) bc
    (fun _ h _ => mem_singleton.mp h)
  have out : a ∉ ({b,c} : Finset V) := by simp [ab.ne,ne]
  exact ⟨pair.grow a b out (mem_insert_self ..) ab (fun _ hz e =>
    (mem_insert.mp hz).resolve_right (fun h => miss ((mem_singleton.mp h) ▸ e))),
    by rw [card_insert_of_notMem out,card_pair bc.ne]⟩

/-- A three-vertex induced path through p i. If it misses one of the
    anchors, use its first neighbor in the interval and the preceding
    vertex, taking the missed anchor as predecessor at the left boundary. -/
private theorem first_triple (d : Road G w p n R S Y) (f : First p n S r) {i : ℕ}
    (ri : r ≤ i) (hi : i ≤ n) :
    ∃ Q : Finset V, Sprout G Q ∧ Q.card = 3 ∧ p i ∈ Q ∧
      Q ⊆ (block p r i ∪ run p r) ∪ R := by
  classical
  let B := (block p r i ∪ run p r) ∪ R
  have inside {j : ℕ} (lo : r ≤ j) (up : j ≤ i) : p j ∈ B :=
    mem_union_left _ (mem_union_left _ (block_mem lo up))
  have pos := f.pos
  obtain ⟨z,hz,edge⟩ := d.attach f.sep
  have zB : z ∈ B := mem_union_right _ hz
  have za : z ≠ p i := fun e => d.missed _ hz ⟨i,hi,e.symm⟩
  have prev := f.mem (show r-1 < r by omega)
  have prevB : p (r-1) ∈ B := mem_union_left _ (mem_union_right _ prev)
  have prevEdge : G.Adj (p (r-1)) (p r) := by
    have h := d.path.adj (r-1) (by omega)
    rwa [Nat.sub_add_cancel pos] at h
  have prevNe := d.path.ne (i := r-1) (j := i) (by omega) hi (by omega)
  by_cases both : G.Adj (p i) (p (r-1)) ∧ G.Adj (p i) z
  · have sep := d.sides.split
    have hY := d.part_sub f prev
    have ne : p (r-1) ≠ z := fun e => Finset.disjoint_left.mp sep.1 hY (e.symm ▸ hz)
    obtain ⟨tree,size⟩ := three_points both.1.symm both.2 ne (sep.2 _ hY _ hz)
    exact ⟨_,tree,size,mem_insert_of_mem (mem_insert_self ..),
      insert_subset prevB (insert_subset (inside ri le_rfl) (singleton_subset_iff.mpr zB))⟩
  obtain ⟨u,hu,ur,ui,miss⟩ :
      ∃ u ∈ B, G.Adj u (p r) ∧ u ≠ p i ∧ ¬G.Adj (p i) u := by
    by_cases e : G.Adj (p i) (p (r-1))
    · exact ⟨z,zB,edge,za,fun e' => both ⟨e,e'⟩⟩
    exact ⟨_,prevB,prevEdge,prevNe,e⟩
  have lt : r < i := lt_of_le_of_ne ri (fun e => miss (e ▸ ur.symm))
  have ex : ∃ j, r ≤ j ∧ j < i ∧ G.Adj (p i) (p j) := by
    refine ⟨i-1,by omega,by omega,?_⟩
    have h := (d.path.adj (i-1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  let j := Nat.find ex
  obtain ⟨lo,up,adj⟩ : r ≤ j ∧ j < i ∧ G.Adj (p i) (p j) := Nat.find_spec ex
  have mid := inside lo up.le
  obtain ⟨a,ha,aj,ai,no⟩ : ∃ a ∈ B, G.Adj a (p j) ∧ a ≠ p i ∧ ¬G.Adj (p i) a := by
    by_cases eq : j = r
    · exact ⟨u,hu,by rwa [eq],ui,miss⟩
    have e := d.path.adj (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
    refine ⟨_,inside (by omega : r ≤ j-1) (by omega),e,d.path.ne (by omega) hi (by omega),?_⟩
    exact fun h => Nat.find_min ex (show j-1 < j by omega) ⟨by omega,by omega,h⟩
  obtain ⟨tree,size⟩ := three_points adj aj.symm ai.symm no
  exact ⟨_,tree,size,mem_insert_self ..,
    insert_subset (inside ri le_rfl) (insert_subset mid (singleton_subset_iff.mpr ha))⟩

/-- Only the last point of the first interval can meet E. The first
    run and the missed component supply the remaining spine vertices
    even when the interval is a singleton. -/
theorem first_spine (d : Road G w p n R S Y) (f : First p n S r) {i : ℕ}
    (ri : r ≤ i) (hi : i ≤ n) {E : Finset V} (sub : E ⊆ Y)
    (ap : Apart G E (run p r)) (off : Disjoint E (block p r i))
    (miss : ∀ x ∈ E, ∀ j, r ≤ j → j < i → ¬G.Adj x (p j)) :
    ∃ Q : Finset V, Sprout G Q ∧ 3 ≤ Q.card ∧ p i ∈ Q ∧ Disjoint Q E ∧
      ∀ x ∈ E, ∀ y ∈ Q, G.Adj x y → y = p i := by
  obtain ⟨Q,tree,size,mem,inside⟩ := first_triple d f ri hi
  have dis := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨off,ap.1⟩,
    d.sides.split.1.mono_left sub⟩
  refine ⟨Q,tree,size.ge,mem,(dis.mono_right inside).symm,?_⟩
  intro x hx y hy e
  rcases mem_union.mp (inside hy) with h | h
  · rcases mem_union.mp h with hb | hq
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨lo,up⟩ := mem_Icc.mp hj
      exact congrArg p (up.eq_or_lt.resolve_right (fun h => miss x hx j lo h e))
    exact (ap.2 _ hx _ hq e).elim
  exact (d.sides.split.2 _ (sub hx) _ h e).elim

end Wow199.Alpha.Road

end

/- IdleArm -/
section
/- Run labels for a graph in which no reachable path has a crossing.
   The prescribed roots are on the path and none is a reachable end.
   No condition on the vertices outside the path is imposed here. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

structure Idle {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (w : V)
    (p : ℕ → V) (n : ℕ) (T : Finset V) : Prop where
  path : MaxLine F w p n
  active : T.Nonempty
  onPath : ∀ v ∈ T, On p n v
  end_out : ∀ {x}, x ∈ ends F p n → x ∉ T
  avoid : ∀ q, Reach F p n q → ¬Crossing F q n T

namespace Idle
variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {p q : ℕ → V} {n i t k : ℕ} {w x y a : V} {T : Finset V}
    {b : ℕ × ℕ} {c : Finset ℕ}

theorem band (d : Idle F w p n T) {P : V → Prop} (h : Reach F p n q)
    (hf : Band p n T P) : Band q n T P := by
  induction h with
  | base => exact hf
  | flip _ ih => exact ih.flip
  | rotate h hi e ih => exact ih.rotate (d.avoid _ h) hi e

theorem tag_follows (d : Idle F w p n T)
    (ha : a ∈ ends F p n) (hy : y ∉ T) (e : F.Adj a y) :
    runTag p n T a = runTag p n T y := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp ha
  obtain ⟨j,hj,rfl⟩ := (hr.maxLine d.path).head_on e
  ext t
  rw [mem_runTag,mem_runTag]
  have he (ht : t ≤ n) (hs : p t ∈ T) :=
    (d.band hr (before_band d.path.toLine ht hs)).edge (d.avoid _ hr) hj e hy
  exact ⟨fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mpr h.2.2⟩⟩

theorem tag_same (d : Idle F w p n T) :
    ∀ a ∈ ends F p n, ∀ y ∈ ends F p n, F.Adj a y → runTag p n T a = runTag p n T y :=
  fun _ ha _ hy e => d.tag_follows ha (d.end_out hy) e

theorem tag_flanks (d : Idle F w p n T) (g : Gap p n (ends F p n) b)
    (no : b ∉ rootGaps p n (ends F p n) T) :
    ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ T ∧
      runTag p n T (p (b.1-1)) = runTag p n T (p j) := by
  have a := g.pos
  have noS : ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ T := by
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

section

variable [DecidableRel F.Adj]

theorem hit_flanks (d : Idle F w p n T) (g : Gap p n (ends F p n) b)
    (no : b ∉ rootGaps p n (ends F p n) T)
    (hm : c ∈ marks F p (ends F p n) (runTag p n T) b) :
    runTag p n T (p (b.1-1)) = c ∧ runTag p n T (p (b.2+1)) = c := by
  have all := d.tag_flanks g no
  have pos := g.pos
  have ord := g.ord
  have at_edge (j : ℕ) (hj : b.1 ≤ j) (hj' : j ≤ b.2)
      {a : V} (ha : Part (ends F p n) (runTag p n T) c a)
      (e : F.Adj a (p j)) : runTag p n T (p (b.1-1)) = c := by
    obtain ⟨out,eq⟩ := all j (by omega) (by omega)
    exact eq.trans ((d.tag_follows ha.1 out e).symm.trans ha.2)
  obtain ⟨a,ha,e⟩ := mem_marks.mp hm
  have left : runTag p n T (p (b.1-1)) = c :=
    e.elim (at_edge _ le_rfl ord ha) (at_edge _ ord le_rfl ha)
  exact ⟨left,(all (b.2+1) (by omega) le_rfl).2.symm.trans left⟩

/-- Even an arbitrary exceptional label occurs at a gap with a separator. -/
theorem tag_incident (d : Idle F w p n T)
    (mem : c ∈ labels (ends F p n) (runTag p n T)) :
    ∃ b ∈ rootGaps p n (ends F p n) T,
      c ∈ marks F p (ends F p n) (runTag p n T) b := by
  have home : Reach F p n p := .base
  have l := d.path.toLine
  by_cases hc : c = runTag p n T (p n)
  · obtain ⟨s,hs⟩ := d.active
    obtain ⟨i,hi,rfl⟩ := d.onPath _ hs
    let J := (range (n+1)).filter fun j => p j ∈ T
    obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩⟩
    obtain ⟨hj,hsj⟩ := mem_filter.mp hj
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    have off : p j ∉ ends F p n := fun h => d.end_out h hsj
    obtain ⟨b,hb,lo,hi⟩ := index_gap home.first home.last hjn off
    have g := mem_gaps.mp hb
    have eq : runTag p n T (p (b.2+1)) = c := by
      rw [hc]
      apply tag_eq l g.lt le_rfl
      intro t ht ht' hst
      have : t ≤ j := hmax t (mem_filter.mpr ⟨mem_range.mpr (by omega),hst⟩)
      omega
    exact ⟨b,mem_rootGaps.mpr ⟨g,j,lo,hi,hsj⟩,
      mem_marks.mpr ⟨_,⟨g.next,eq⟩,.inr (l.adj b.2 g.lt).symm⟩⟩
  obtain ⟨a,ha,ea⟩ := mem_labels.mp mem
  obtain ⟨i,hi,rfl⟩ := end_on ha
  let J := (range (n+1)).filter fun j => p j ∈ ends F p n ∧ runTag p n T (p j) = c
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,ea⟩⟩
  obtain ⟨hj,hE,eq⟩ := mem_filter.mp hj
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have lt : j < n := lt_of_le_of_ne hjn (by rintro rfl; exact hc eq.symm)
  have off : p (j+1) ∉ ends F p n := by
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

end

theorem first_root (d : Idle F w p n T) (h : Reach F p n q) :
    ∃ t, 0 < t ∧ t ≤ n ∧ q t ∈ T ∧ ∀ i, i < t → q i ∉ T := by
  obtain ⟨s,hs⟩ := d.active
  obtain ⟨i,hi,rfl⟩ := h.same.mpr (d.onPath _ hs)
  let J := (range (n+1)).filter fun j => q j ∈ T
  obtain ⟨j,hj,hmin⟩ := J.exists_min_image id
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩⟩
  obtain ⟨hr,hS⟩ := mem_filter.mp hj
  have bound := Nat.le_of_lt_succ (mem_range.mp hr)
  refine ⟨j,Nat.pos_of_ne_zero (by rintro rfl; exact d.end_out h.first hS),bound,hS,?_⟩
  intro m hm hsm
  exact hm.not_ge (hmin m (mem_filter.mpr ⟨mem_range.mpr (by omega),hsm⟩))

theorem own_tag (d : Idle F w p n T) (h : Reach F p n q) (ht : t ≤ n)
    (off : ∀ i, i < t → q i ∉ T) (hi : i < t) :
    runTag p n T (q i) = runTag p n T (q 0) := by
  ext j
  rw [mem_runTag,mem_runTag]
  have e (hj : j ≤ n) (hs : p j ∈ T) :=
    (d.band h (before_band d.path.toLine hj hs)).along (hi.le.trans ht)
      (fun _ hu => off _ (hu.trans_lt hi))
  exact ⟨fun a => ⟨a.1,a.2.1,(e a.1 a.2.1).mpr a.2.2⟩,
    fun a => ⟨a.1,a.2.1,(e a.1 a.2.1).mp a.2.2⟩⟩

theorem local_tag (d : Idle F w p n T) (h : Reach F p n q)
    (pos : 0 < t) (ht : t ≤ n) (off : ∀ i, i < t → q i ∉ T)
    (hx : x ∈ moving F q t) :
    Part (ends F p n) (runTag p n T) (runTag p n T (q 0)) x := by
  have he := moving_sub h ((LeftReach.lift_moving .base ht) hx)
  obtain ⟨j,hj,rfl⟩ := ShortHead.mem_front.mp
    (ShortHead.moving_front (ShortHead.line_part (h.line d.path.toLine) ht) pos hx)
  exact ⟨he,d.own_tag h ht off hj⟩

theorem later_root (d : Idle F w p n T) (h : Reach F p n q)
    (ht : t ≤ n) (hs : q t ∈ T)
    (hx : x ∈ moving F q t) (e : F.Adj x y) (out : ¬On q t y) :
    ∃ j, t < j ∧ j ≤ n ∧ q j = y ∧ y ∈ T ∧ q (j-1) ∈ ends F p n := by
  obtain ⟨a,ha,rfl⟩ := mem_moving.mp hx
  have hr := (ha.extend ht .base).reach h
  obtain ⟨j,hj,rfl⟩ := h.same.mpr (hr.stays (d.path.toSealed) e)
  have lt : t < j := lt_of_not_ge (fun hjt => out ⟨j,hjt,rfl⟩)
  have edge : F.Adj (a 0) (a j) := by rwa [ha.fixed lt.le]
  have pre := hr.prev_mem hj edge
  rw [ha.fixed (by omega : t ≤ j-1)] at pre
  refine ⟨j,lt,hj,rfl,?_,pre⟩
  by_contra no
  exact d.avoid _ hr ⟨t,j,lt,hj,by rwa [ha.last],by rwa [ha.fixed lt.le],edge⟩

/-- In the chosen orientation a later neighbor of a locally exposable
    point is the first vertex of its entire gap. -/
theorem later_front (d : Idle F w p n T) (h : Reach F p n q)
    (ht : t ≤ n) (hs : q t ∈ T) (hx : x ∈ moving F q t)
    (e : F.Adj x y) (out : ¬On q t y)
    {a z : ℕ} (view : GapView p q n (ends F p n) b a z)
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

variable [DecidableRel F.Adj]

/-- The cost within one group is an actual stable set in that group.
    Every remaining contact is charged to a separate gap containing a root. -/
theorem local_payment (d : Idle F w p n T)
    (cut : ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) c x) → k ≤ (fringe F J).card)
    (mem : c ∈ labels (ends F p n) (runTag p n T)) :
    ∃ A : Finset V, (∀ x ∈ A, Part (ends F p n) (runTag p n T) c x) ∧ Stable F A ∧
      k ≤ A.card + ((rootGaps p n (ends F p n) T).filter
        (fun b => c ∈ marks F p (ends F p n) (runTag p n T) b)).card := by
  classical
  obtain ⟨a,ha,rfl⟩ := mem_labels.mp mem
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp ha
  obtain ⟨t,pos,tn,sep,off⟩ := d.first_root hq
  obtain ⟨r,l,v⟩ := ShortHead.choose (ShortHead.line_part (hq.line d.path.toLine) tn) pos
  have same := fun x (hx : x ∈ moving F q t) => d.local_tag hq pos tn off hx
  have lb := cut v.D ⟨_,v.first_D⟩ (fun _ hv => same _ (v.sub_D hv))
  refine ⟨v.P,fun _ hp => same _ (v.sub_P hp),v.stable_P,?_⟩
  rw [v.card_P]
  let U := fringe F v.D \ v.M
  have le : (fringe F v.D).card ≤ v.M.card + U.card := by
    have sub : fringe F v.D ⊆ v.M ∪ U := by
      intro y hy
      by_cases h : y ∈ v.M
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,h⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  apply lb.trans
  apply le.trans
  apply Nat.add_le_add_left
  choose! first last view using fun b (hb : b ∈ gaps p n (ends F p n)) =>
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
  have mark : b ∈ rootGaps p n (ends F p n) T := by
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

theorem pay_or_three (d : Idle F w p n T)
    (hn : 0 < n) (far : ∀ q, Reach F p n q → ¬F.Adj (q 0) (q n))
    {u : V} (ho : ¬On p n u) (hk : 4 ≤ k)
    (cut : ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) c x) → k ≤ (fringe F J).card)
    (mem : c ∈ labels (ends F p n) (runTag p n T))
    (low : bills (rootGaps p n (ends F p n) T) (marks F p (ends F p n) (runTag p n T))
        (twice F p (ends F p n) (runTag p n T)) c < k) :
    ∃ A : Finset V, (∀ x ∈ A, Part (ends F p n) (runTag p n T) c x) ∧
      Stable F A ∧ 3 ≤ A.card := by
  classical
  by_contra! fail
  have lim : ∀ A : Finset V, (∀ x ∈ A, Part (ends F p n) (runTag p n T) c x) →
      Stable F A → A.card ≤ 2 := fun _ h hi => Nat.le_of_lt_succ (fail _ h hi)
  let B := rootGaps p n (ends F p n) T
  let M := marks F p (ends F p n) (runTag p n T)
  let D := twice F p (ends F p n) (runTag p n T)
  change (B.filter fun b => c ∈ M b).card + (B.filter fun b => c ∈ D b).card < k at low
  by_cases rich : RichLabel F (ends F p n) (runTag p n T) c
  · obtain ⟨A,sub,hi,sz⟩ := d.local_payment cut mem
    have bound := lim A sub hi
    have enough : (B.filter fun b => c ∈ M b).card ≤ (B.filter fun b => c ∈ D b).card := by
      apply card_le_card
      intro b hb
      obtain ⟨h,hh⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h,mem_twice.mpr ⟨hh,.inl rich⟩⟩
    change k ≤ A.card + (B.filter fun b => c ∈ M b).card at sz
    omega
  unfold RichLabel at rich
  obtain ⟨v,hv⟩ := not_forall.mp rich
  obtain ⟨inside,no⟩ := not_imp.mp hv
  have h := split_relative_degree hn far (d.path.toSealed) ho cut d.tag_same
    (fun _ g => d.hit_flanks g) (three_in_class lim) ⟨v,inside,no⟩ hk
  apply low.not_ge
  apply h.trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro b hb
  obtain ⟨hf,a,z,ha,hz,diff,no,ma,mz⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hf,mem_twice.mpr ⟨mem_image.mpr ⟨a,ma,ha.2⟩,
    .inr ⟨a,z,ha,hz,diff,no,ma,mz⟩⟩⟩

/-- Discount the bonus for a single exceptional label. Of the two
    labels whose total contribution is short, at least one has the
    full local boundary guarantee and so contains a stable triple. -/
theorem two_in_one (d : Idle F w p n T)
    (hn : 0 < n) (far : ∀ q, Reach F p n q → ¬F.Adj (q 0) (q n))
    {u : V} (ho : ¬On p n u) (hk : 4 ≤ k) (e : Finset ℕ)
    (cut : ∀ c, c ≠ e → ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) c x) → k ≤ (fringe F J).card)
    (cap : ∀ b ∈ rootGaps p n (ends F p n) T,
      (marks F p (ends F p n) (runTag p n T) b).card +
        ((twice F p (ends F p n) (runTag p n T) b).erase e).card ≤ k) :
    ∃ c, c ≠ e ∧ ∃ A : Finset V, (∀ x ∈ A, Part (ends F p n) (runTag p n T) c x) ∧
      Stable F A ∧ 3 ≤ A.card := by
  let E := ends F p n
  let f := runTag p n T
  let B := rootGaps p n E T
  let M := marks F p E f
  let D := twice F p E f
  let reduced := fun b => (D b).erase e
  obtain ⟨c,hc,c',hc',diff,lo,lo'⟩ := two_short (labels E f) B M reduced
    (rootGaps_lt d.path.toLine (Reach.last .base)) (fun _ h => d.tag_incident h) cap
  have pick : ∃ a ∈ labels E f, a ≠ e ∧ bills B M reduced a < k := by
    by_cases he : c = e
    · exact ⟨c',hc',fun eq => diff (he.trans eq.symm),lo'⟩
    exact ⟨c,hc,he,lo⟩
  obtain ⟨a,ha,ne,low⟩ := pick
  have sub : (B.filter fun b => a ∈ D b) ⊆ B.filter fun b => a ∈ reduced b := by
    intro b hb
    obtain ⟨hb,mem⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,mem_erase.mpr ⟨ne,mem⟩⟩
  have full : bills B M D a < k :=
    lt_of_le_of_lt (Nat.add_le_add_left (card_le_card sub) _) low
  exact ⟨a,ne,d.pay_or_three hn far ho hk (cut a ne) ha full⟩

end Idle
end Wow199.Alpha

end

/- ArmSpine -/
section
/- Keep contacts computed in the restricted graph, while building the
   witnessing tree in the original graph. -/
open SimpleGraph Finset Wow190 WowRadius84 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x : V}
    {p : ℕ → V} {n r j : ℕ} {R S Y U : Finset V} {b : ℕ × ℕ}

/-- The initial marked gap has just one possible contact point for
    active endpoints. When it starts at the door, exposing an active
    endpoint places the entire initial run immediately after the door. -/
private theorem far_contact (d : Lock G w p n r R S Y U)
    (g : Gap p n (ends (shelter G p r) p n) b) (early : b.1 ≤ r)
    (hx : x ∈ ends (shelter G p r) p n \ run p r)
    (lo : b.1 ≤ j) (up : j ≤ b.2) (e : G.Adj x (p j)) : j = b.2 := by
  obtain ⟨he,out⟩ := mem_sdiff.mp hx
  have kept := d.keep he out e
  rcases g.portal d.path.toLine he lo up kept with hj | hj
  · subst j
    have eq : b.1 = r := early.eq_or_lt.resolve_right
      (fun lt => d.off_initial he out ⟨_,d.first.mem lt,e⟩)
    obtain ⟨q,hq,rfl⟩ := mem_ends.mp he
    obtain ⟨s,t,view⟩ := g.orientation hq
    obtain ⟨front,door,_⟩ := (d.road.arm_shape d.first hq).resolve_left
      (fun h => out (h.1 _ d.first.pos))
    have atDoor := view.front hq le_rfl up kept
    rw [eq] at atDoor
    have line := hq.line d.path.toLine
    have pos : s = n-r := line.inj (view.ord.trans view.le) (Nat.sub_le n r)
      (atDoor.trans door.symm)
    obtain ⟨i,si,it,hi⟩ := view.covers g.ord le_rfl
    rcases si.eq_or_lt with rfl | lt
    · exact d.path.inj (g.ord.trans g.lt.le) g.lt.le
        (by rw [eq]; exact atDoor.symm.trans hi)
    have bound := it.trans view.le
    have mem := front (n-i) (by omega)
    rw [rev,Nat.sub_sub_self bound,hi] at mem
    have := (d.road.run_index d.first g.lt.le).mp mem
    omega
  exact hj

/-- A singleton genuine root has a neighbor in R. A singleton extra
    root has one in the initial run. Neither neighbor can meet an
    active endpoint. -/
private theorem marked_tree (d : Lock G w p n r R S Y U)
    (g : Gap p n (ends (shelter G p r) p n) b)
    (mark : ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S ∪ U) :
    ∃ Q : Finset V, Sprout G Q ∧ p b.1 ∈ Q ∧ p b.2 ∈ Q ∧ 2 ≤ Q.card ∧
      Q ⊆ block p b.1 b.2 ∪ (R ∪ run p r) := by
  by_cases same : b.1 = b.2
  · obtain ⟨i,lo,up,h⟩ := mark
    have eq : i = b.1 := by omega
    subst i
    obtain ⟨z,hz,e⟩ : Hits G (p b.1) (R ∪ run p r) := by
      rcases mem_union.mp h with hs | hu
      · obtain ⟨z,hz,e⟩ := d.road.sides.hit _ hs
        exact ⟨z,mem_union_left _ hz,e⟩
      obtain ⟨z,hz,e⟩ := d.hit _ hu
      exact ⟨z,mem_union_right _ (d.road.move_inside d.first hz),e⟩
    have tree : Sprout G {p b.1,z} := .grow (.start z) _ _
      (fun h => e.ne (mem_singleton.mp h)) (mem_singleton_self _) e
      (fun _ h _ => mem_singleton.mp h)
    refine ⟨_,tree,mem_insert_self ..,by rw [← same]; exact mem_insert_self ..,
      by rw [card_pair e.ne],?_⟩
    exact insert_subset (mem_union_left _ (block_mem le_rfl g.ord))
      (singleton_subset_iff.mpr (mem_union_right _ hz))
  obtain ⟨Q,tree,sub,h1,h2⟩ := inside_sprout (d.road.path.block_con g.ord g.lt.le)
    (block_mem le_rfl g.ord) (block_mem g.ord le_rfl)
  have ne := d.road.path.ne (g.ord.trans g.lt.le) g.lt.le same
  have two : 1 < Q.card := one_lt_card.mpr ⟨_,h1,_,h2,ne⟩
  exact ⟨Q,tree,h1,h2,two,sub.trans subset_union_left⟩

variable [DecidableRel (shelter G p r).Adj]

/-- Every marked gap carries a spine with exactly its prescribed active
    contacts. A gap meeting the start of the unfrozen portion carries
    at least three vertices, including in the singleton case. -/
theorem mark_spine (d : Lock G w p n r R S Y U)
    (g : Gap p n (ends (shelter G p r) p n) b)
    (mark : ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S ∪ U) :
    ∃ Q : Finset V, Sprout G Q ∧ Disjoint Q (ends (shelter G p r) p n \ run p r) ∧
      (∀ x ∈ ends (shelter G p r) p n \ run p r,
        x ∈ contacts (shelter G p r) p (ends (shelter G p r) p n) b ↔ Hits G x Q) ∧
      (∀ x ∈ ends (shelter G p r) p n \ run p r,
        x ∈ contacts (shelter G p r) p (ends (shelter G p r) p n) b →
        ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj x z → y = z) ∧
      2 ≤ Q.card ∧ (b.1 ≤ r → 3 ≤ Q.card) := by
  let F := shelter G p r
  let E := ends F p n
  let A := E \ run p r
  have sub : A ⊆ Y := fun _ hx => d.end_in (mem_sdiff.mp hx).1
  have ap : Apart G A (run p r) := by
    refine ⟨sdiff_disjoint,?_⟩
    intro x hx y hy e
    exact d.off_initial (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 ⟨y,hy,e⟩
  have dis : Disjoint (block p b.1 b.2) A := g.off_block.mono_right sdiff_subset
  by_cases early : b.1 ≤ r
  · obtain ⟨i,_,up,h⟩ := mark
    have ri := ((d.extra.first d.first).ge h).trans up
    have off : Disjoint A (block p r b.2) := by
      apply dis.symm.mono_right
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      exact block_mem (early.trans lo) hi
    have miss : ∀ x ∈ A, ∀ j, r ≤ j → j < b.2 → ¬G.Adj x (p j) :=
      fun _ hx _ lo lt e => lt.ne (d.far_contact g early hx (early.trans lo) lt.le e)
    obtain ⟨Q,tree,size,mem,sep,only⟩ := d.road.first_spine d.first ri g.lt.le sub ap off miss
    refine ⟨Q,tree,sep,?_,?_,by omega,fun _ => size⟩
    · intro x hx
      obtain ⟨he,out⟩ := mem_sdiff.mp hx
      constructor
      · intro hc
        rcases (mem_contacts.mp hc).2 with e | e
        · have eq := d.far_contact g early hx le_rfl g.ord e.1
          exact ⟨_,mem,eq ▸ e.1⟩
        exact ⟨_,mem,e.1⟩
      rintro ⟨y,hy,e⟩
      rw [only x hx y hy e] at e
      exact mem_contacts.mpr ⟨he,.inr (d.keep he out e)⟩
    exact fun x hx _ y hy z hz ey ez => (only x hx y hy ey).trans (only x hx z hz ez).symm
  obtain ⟨Q,tree,left,right,two,inside⟩ := d.marked_tree g mark
  have out : Disjoint (R ∪ run p r) A :=
    disjoint_union_left.mpr ⟨(d.road.sides.split.1.mono_left sub).symm,ap.1.symm⟩
  have sep : Disjoint Q A := (disjoint_union_left.mpr ⟨dis,out⟩).mono_left inside
  have locate {x y : V} (hx : x ∈ A) (hy : y ∈ Q) (e : G.Adj x y) :
      ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i = y := by
    have h : y ∈ block p b.1 b.2 := by
      refine (mem_union.mp (inside hy)).resolve_right ?_
      intro bad
      rcases mem_union.mp bad with hr | hq
      · exact d.road.sides.split.2 x (sub hx) y hr e
      exact ap.2 x hx y hq e
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,eq⟩
  refine ⟨Q,tree,sep,?_,?_,two,fun h => (early h).elim⟩
  · intro x hx
    obtain ⟨he,ne⟩ := mem_sdiff.mp hx
    constructor
    · intro hc
      rcases (mem_contacts.mp hc).2 with e | e
      · exact ⟨_,left,e.1⟩
      exact ⟨_,right,e.1⟩
    rintro ⟨y,hy,e⟩
    obtain ⟨i,lo,up,rfl⟩ := locate hx hy e
    have kept := d.keep he ne e
    refine mem_contacts.mpr ⟨he,?_⟩
    rcases g.portal d.path.toLine he lo up kept with eq | eq
    · exact .inl (eq ▸ kept)
    exact .inr (eq ▸ kept)
  intro x hx _ y hy z hz ey ez
  obtain ⟨he,ne⟩ := mem_sdiff.mp hx
  obtain ⟨i,li,ui,rfl⟩ := locate hx hy ey
  obtain ⟨j,lj,uj,rfl⟩ := locate hx hz ez
  exact congrArg p (g.unique_contact d.path.toLine he li ui lj uj
    (d.keep he ne ey) (d.keep he ne ez))

end Wow199.Alpha.Road.Lock

end

/- ArmCharge -/
section
/- All contacts except the first-run class are evaluated in the
   original graph. An interval seen from the frozen run carries
   an additional vertex on its spine. -/
open SimpleGraph Finset Wow190 WowRadius84 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x y : V}
  {p : ℕ → V} {n r k : ℕ} {R S Y U : Finset V} {c : Finset ℕ}
  {b : ℕ × ℕ}

theorem tag_out (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n)
    (ne : runTag p n (S ∪ U) x ≠ runTag p n (S ∪ U) (p 0)) :
    x ∉ run p r := fun h => ne ((d.tag_first (end_on hx)).mpr h)

theorem convert_rich (d : Lock G w p n r R S Y U)
    (ne : c ≠ runTag p n (S ∪ U) (p 0))
    (h : RichLabel (shelter G p r) (ends (shelter G p r) p n) (runTag p n (S ∪ U)) c) :
    RichLabel G (ends (shelter G p r) p n) (runTag p n (S ∪ U)) c := by
  intro x hx
  obtain ⟨a,b,z,ha,hb,hz,ab,no,az,zb,atx⟩ := h x hx
  have out := d.tag_out ha.1 (fun eq => ne (ha.2.symm.trans eq))
  exact ⟨a,b,z,ha,hb,hz,ab,fun e => no (d.keep ha.1 out e),az.1,zb.1,atx⟩

variable [DecidableRel (shelter G p r).Adj]

theorem first_cost (d : Lock G w p n r R S Y U)
    (g : Gap p n (ends (shelter G p r) p n) b)
    (hit : runTag p n (S ∪ U) (p 0) ∈
      marks (shelter G p r) p (ends (shelter G p r) p n) (runTag p n (S ∪ U)) b) :
    b.1 ≤ r := by
  obtain ⟨x,hx,e⟩ := mem_marks.mp hit
  have inside := (d.tag_first (end_on hx.1)).mp hx.2
  have before (i : ℕ) (hi : i ≤ n) (e : (shelter G p r).Adj x (p i)) : i ≤ r := by
    rcases e.2.1 inside with h | h
    · exact ((d.road.run_index d.first hi).mp h).le
    exact (d.path.inj hi d.first.le h).le
  exact e.elim (before _ (g.ord.trans g.lt.le)) (fun h => g.ord.trans (before _ g.lt.le h))

theorem cover_cost (d : Lock G w p n r R S Y U)
    (idle : Idle (shelter G p r) w p n (S ∪ U)) (ht : TreeBound G k)
    (g : Gap p n (ends (shelter G p r) p n) b) {Q : Finset V}
    (tree : Sprout G Q) (sep : Disjoint Q (ends (shelter G p r) p n \ run p r))
    (attach : ∀ x ∈ ends (shelter G p r) p n \ run p r,
      x ∈ contacts (shelter G p r) p (ends (shelter G p r) p n) b ↔ Hits G x Q)
    (only : ∀ x ∈ ends (shelter G p r) p n \ run p r,
      x ∈ contacts (shelter G p r) p (ends (shelter G p r) p n) b →
      ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj x z → y = z)
    (two : 2 ≤ Q.card) (more : b.1 ≤ r → 3 ≤ Q.card) :
    (marks (shelter G p r) p (ends (shelter G p r) p n) (runTag p n (S ∪ U)) b).card +
      ((twice (shelter G p r) p (ends (shelter G p r) p n) (runTag p n (S ∪ U)) b).erase
        (runTag p n (S ∪ U) (p 0))).card ≤ k := by
  let F := shelter G p r
  let E := ends F p n
  let f := runTag p n (S ∪ U)
  let e := f (p 0)
  let C := contacts F p E b
  let D := (twice F p E f b).erase e
  have sub : C ⊆ E := contacts_sub
  have rest {x : V} (h : x ∈ E) (ne : f x ≠ e) : x ∈ E \ run p r :=
    mem_sdiff.mpr ⟨h,d.tag_out h ne⟩
  have ds : D ⊆ C.image f := fun _ h => (mem_twice.mp (mem_erase.mp h).2).1
  have bound : Q.card + ((C.image f).erase e).card + (D ∩ C.image f).card ≤ k+2 := by
    apply weighted_spine_except e ht sub _ tree _ _ _ D (notMem_erase _ _)
    · intro c hc
      obtain ⟨ne,hh⟩ := mem_erase.mp hc
      rcases (mem_twice.mp hh).2 with rich | ⟨a,z,ha,hz,az,no,hca,hcz⟩
      · exact .inl (d.convert_rich ne rich)
      have out := d.tag_out ha.1 (fun eq => ne (ha.2.symm.trans eq))
      exact .inr ⟨a,z,ha,hz,az,fun ed => no (d.keep ha.1 out ed),hca,hcz⟩
    · exact fun _ hx ne _ hy _ ed => idle.tag_same _ hx _ hy (d.keep hx (d.tag_out hx ne) ed)
    · exact sep.mono_right (fun _ hx => rest (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    · exact fun x hx ne => attach x (rest hx ne)
    · exact fun x hx ne => only x (rest (sub hx) ne) hx
  rw [inter_eq_left.mpr ds] at bound
  change (C.image f).card + D.card ≤ k
  by_cases he : e ∈ C.image f
  · have := more (d.first_cost g he)
    have eq := card_erase_add_one he
    omega
  rw [erase_eq_of_notMem he] at bound
  omega

end Wow199.Alpha.Road.Lock


namespace Wow199.Alpha.Road.Lock
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x y : V}
    {p : ℕ → V} {n r k : ℕ} {R S Y U A : Finset V} {c : Finset ℕ}

theorem starts_sub (d : Lock G w p n r R S Y U) :
    Ahead p n (S ∪ U) ⊆ Y \ (run p r ∪ U) := by
  rw [← d.extra.starts d.road d.first]
  exact inter_subset_right

theorem starts_stable (d : Lock G w p n r R S Y U) : Stable G (Ahead p n (S ∪ U)) := by
  have g := d.extra.chamber d.road d.first
    (fun cover allow x y h => d.min.blocked d.road d.first d.extra d.hit cover allow x y h)
  have stable := g.independent
  rw [openers_rise,d.extra.starts d.road d.first] at stable
  have off {v : V} (hv : v ∈ Ahead p n (S ∪ U)) : some v ∉ (run p r).image some := by
    intro h
    exact (mem_sdiff.mp (d.starts_sub hv)).2 (mem_union_left _ (by simpa using h))
  intro v hv x hx e
  exact stable _ (mem_image_of_mem some hv) _ (mem_image_of_mem some hx)
    (mask_out (off hv) (off hx) e)

theorem starts_inj (d : Lock G w p n r R S Y U) :
    Set.InjOn (runTag p n (S ∪ U)) (Ahead p n (S ∪ U) : Set V) := by
  have diff {i j : ℕ} (hi : i < n) (hj : j < n) (si : p i ∈ S ∪ U)
      (sj : p j ∈ S ∪ U) (lt : i < j) :
      runTag p n (S ∪ U) (p (i+1)) ≠ runTag p n (S ∪ U) (p (j+1)) := by
    have ne : i+1 ≠ j := by rintro rfl; exact d.extra.gap _ hi si sj
    exact tag_ne d.path.toLine (by omega : i+1 < j) (Nat.le_succ _) hj sj
  intro a ha b hb eq
  obtain ⟨i,hi,si,rfl⟩ := ahead.mp ha
  obtain ⟨j,hj,sj,rfl⟩ := ahead.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (diff hi hj si sj h eq).elim
  · rfl
  exact (diff hj hi sj si h eq.symm).elim

/-- A stable triple on a single active run improves the initial
    independent set of the active side by two. -/
theorem complete_three (d : Lock G w p n r R S Y U)
    (idle : Idle (shelter G p r) w p n (S ∪ U))
    (hc : c ≠ runTag p n (S ∪ U) (p 0))
    (sub : ∀ x ∈ A, Part (ends (shelter G p r) p n) (runTag p n (S ∪ U)) c x)
    (hi : Stable (shelter G p r) A) (three : 3 ≤ A.card) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ (S ∪ U).card+2 ≤ B.card := by
  let J := Ahead p n (S ∪ U)
  let B := J.filter fun v => runTag p n (S ∪ U) v ≠ c
  have inc : B ⊆ J := filter_subset _ _
  have eq := d.path.ahead_size (fun _ h => d.extra.label_on d.road h)
    (d.extra.not_last d.road)
  have lim : (J \ B).card ≤ 1 := by
    have own {x : V} (h : x ∈ J \ B) : runTag p n (S ∪ U) x = c := by
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      exact Classical.byContradiction (fun e => hn (mem_filter.mpr ⟨hx,e⟩))
    exact card_le_one.mpr (fun _ ha _ hb => d.starts_inj (mem_sdiff.mp ha).1
      (mem_sdiff.mp hb).1 ((own ha).trans (own hb).symm))
  rw [card_sdiff_of_subset inc,show J.card = _ from eq] at lim
  have out {a : V} (ha : a ∈ A) : runTag p n (S ∪ U) a ≠ runTag p n (S ∪ U) (p 0) :=
    fun e => hc ((sub a ha).2.symm.trans e)
  have aw : A ⊆ Y \ (run p r ∪ U) := fun _ h => d.active_tag (sub _ h).1 (out h)
  have real {a y : V} (ha : a ∈ A) (e : G.Adj a y) :=
    d.keep (sub a ha).1 (d.tag_out (sub a ha).1 (out ha)) e
  have sa : Stable G A := fun _ h _ g e => hi _ h _ g (real h e)
  have sb : Stable G B := fun _ h _ g => d.starts_stable _ (inc h) _ (inc g)
  have ap : Apart G A B := by
    refine ⟨Finset.disjoint_left.mpr (fun _ h g => (mem_filter.mp g).2 (sub _ h).2),?_⟩
    intro a ha y hy e
    have hy' := d.starts_sub (inc hy)
    have bad : y ∉ S ∪ U := fun h => Finset.disjoint_left.mp (d.extra.region_out d.road)
      (mem_image_of_mem some hy') (mem_insert_of_mem (mem_image_of_mem _ h))
    exact (mem_filter.mp hy).2 ((idle.tag_follows (sub a ha).1 bad (real ha e)).symm.trans
      (sub a ha).2)
  exact ⟨A ∪ B,union_subset aw (inc.trans d.starts_sub),ap.join_stable sa sb,by
    rw [card_union_of_disjoint ap.1]; omega⟩

end Wow199.Alpha.Road.Lock

end
