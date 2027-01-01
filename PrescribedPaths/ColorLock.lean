import PrescribedPaths.ColorCost

/- A fixed initial interval has just one exceptional color. In the
   remaining part, charge every component separately and count the
   first marked gap before using the other contacts of the orbit. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V}
  {p : ℕ → V} {n r k : ℕ} {R S Y U A : Finset V} {c : Finset ℕ}

theorem complete_four (d : Lock G w p n r R S Y U)
    (idle : Idle (shelter G p r) w p n (S ∪ U))
    (hc : c ≠ runTag p n (S ∪ U) (p 0))
    (sub : ∀ x ∈ A, Part (ends (shelter G p r) p n) (runTag p n (S ∪ U)) c x)
    (hi : Stable (shelter G p r) A) (four : 4 ≤ A.card) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ (S ∪ U).card+3 ≤ B.card := by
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


section
variable {C : Type} [DecidableEq C] [DecidableRel (shelter G p r).Adj]

theorem color_limit (d : Lock G w p n r R S Y U)
    (ht : TreeBound G k) (g : V → Option C) (wide : Option C → Prop) [DecidablePred wide]
    (blank : ∀ x ∈ ends (shelter G p r) p n,
      g x = none ↔ runTag p n (S ∪ U) x = runTag p n (S ∪ U) (p 0))
    (same : ∀ x ∈ ends (shelter G p r) p n, ∀ y ∈ ends (shelter G p r) p n,
      (shelter G p r).Adj x y → g x = g y)
    (bonus : ∀ z, wide z → z ≠ none ∧
      RichLabel (shelter G p r) (ends (shelter G p r) p n) g z)
    (b : ℕ × ℕ) (hb : b ∈ rootGaps p n (ends (shelter G p r) p n) (S ∪ U)) :
    (marks (shelter G p r) p (ends (shelter G p r) p n) g b).card +
      ((marks (shelter G p r) p (ends (shelter G p r) p n) g b).filter wide).card ≤ k := by
  let F := shelter G p r
  let E := ends F p n
  let D := contacts F p E b
  let J := (D.image g).filter wide
  obtain ⟨gap,mark⟩ := mem_rootGaps.mp hb
  obtain ⟨Q,tree,sep,attach,only,two,more⟩ := d.mark_spine gap mark
  have sub : D ⊆ E := contacts_sub
  have out {x : V} (hx : x ∈ E) (ne : g x ≠ none) : x ∉ run p r :=
    d.tag_out hx (fun eq => ne ((blank x hx).mpr eq))
  have rest {x : V} (hx : x ∈ E) (ne : g x ≠ none) : x ∈ E \ run p r :=
    mem_sdiff.mpr ⟨hx,out hx ne⟩
  have cut : none ∉ J := fun h => (bonus _ (mem_filter.mp h).2).1 rfl
  have bound : Q.card + ((D.image g).erase none).card + (J ∩ D.image g).card ≤ k+2 := by
    apply weighted_spine_except none ht sub _ tree _ _ _ J cut
    · intro z hz
      obtain ⟨ne,h⟩ := bonus z (mem_filter.mp hz).2
      left
      intro x hx
      obtain ⟨a,b,z',ha,hb',hz',ab,no,az,zb,atx⟩ := h x hx
      have outside := out ha.1 (fun e => ne (ha.2.symm.trans e))
      exact ⟨a,b,z',ha,hb',hz',ab,fun e => no (d.keep ha.1 outside e),az.1,zb.1,atx⟩
    · exact fun x hx ne y hy _ e => same x hx y hy (d.keep hx (out hx ne) e)
    · exact sep.mono_right (fun _ hx => rest (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    · exact fun x hx ne => attach x (rest hx ne)
    · exact fun x hx ne => only x (rest (sub hx) ne) hx
  rw [inter_eq_left.mpr (show J ⊆ D.image g from filter_subset ..)] at bound
  change (D.image g).card + J.card ≤ k
  by_cases he : none ∈ D.image g
  · obtain ⟨x,hx,eq⟩ := mem_image.mp he
    have hit : runTag p n (S ∪ U) (p 0) ∈ marks F p E (runTag p n (S ∪ U)) b :=
      mem_image.mpr ⟨x,hx,(blank _ (sub hx)).mp eq⟩
    have := more (d.first_cost gap hit)
    have eq' := card_erase_add_one he
    omega
  rw [erase_eq_of_notMem he] at bound
  omega

end

theorem idle_four (d : Lock G w p n r R S Y U)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (avoid : ∀ q, Reach (shelter G p r) p n q → ¬Crossing (shelter G p r) q n (S ∪ U)) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ (S ∪ U).card + 3 ≤ B.card := by
  classical
  let F := shelter G p r
  let T := S ∪ U
  let E := ends F p n
  let f := runTag p n T
  let e := f (p 0)
  have idle : Idle F w p n T :=
    ⟨d.path,⟨_,mem_union_left _ d.first.sep⟩,fun _ h => d.extra.label_on d.road h,
      fun h => d.end_out h,avoid⟩
  have cut : ∀ c, c ≠ e → ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part E f c x) → k ≤ (fringe F J).card := by
    intro c ne J hJ sub
    exact d.active_cut hs hJ (fun a ha =>
      ⟨(sub a ha).1,d.tag_out (sub a ha).1 (fun eq => ne ((sub a ha).2.symm.trans eq))⟩)
  obtain ⟨g,ag,refineG,clique⟩ := split_color idle.tag_same
  let C := Finset ℕ × Finset V
  let h : V → Option C := fun x => if f x = e then none else some (f x,g x)
  let parent := fun z : Option C => z.elim e Prod.fst
  let wide := fun z => z ≠ none ∧ RichLabel F E h z
  have blank : ∀ x ∈ E, h x = none ↔ f x = e := by
    intro x _
    by_cases eq : f x = e <;> simp [h,eq]
  have par : ∀ x ∈ E, parent (h x) = f x := by
    intro x _
    by_cases eq : f x = e <;> simp [parent,h,eq]
  have same : ∀ v ∈ E, ∀ y ∈ E, F.Adj v y → h v = h y := by
    intro v hv y hy adj
    have fe : f v = f y := idle.tag_same _ hv _ hy adj
    have ge := ag _ hv _ hy adj
    simp only [h,fe,ge]
  have tie {x y : V} (hx : x ∈ E) (hy : y ∈ E) (eq : g x = g y) : h x = h y := by
    have fe : f x = f y := refineG _ hx _ hy eq
    simp only [h,eq,fe]
  have exactG {x y : V} (eq : h x = h y) (ne : h x ≠ none) : g x = g y := by
    have nx : f x ≠ e := fun z => ne (by simp [h,z])
    have ny : f y ≠ e := fun z => ne (eq.trans (by simp [h,z]))
    simp only [h,ite_eq_right nx,ite_eq_right ny,Option.some.injEq] at eq
    exact congrArg Prod.snd eq
  let rows := marks F p E h
  let B := rootGaps p n E T
  have cap : ∀ b ∈ B, (rows b).card + ((rows b).filter wide).card ≤ k :=
    d.color_limit ht h wide blank same (fun _ a => a)
  have he : e ∈ labels E f := mem_labels.mpr ⟨p 0,(Reach.base : Reach F p n p).first,rfl⟩
  obtain ⟨i,hi,m⟩ := idle.tag_incident he
  obtain ⟨v,hv,adj⟩ := mem_marks.mp m
  have ha : h v ∈ rows i := mem_marks.mpr ⟨v,⟨hv.1,rfl⟩,adj⟩
  have few : B.card < (labels E f).card :=
    rootGaps_lt d.path.toLine (Reach.last .base) (S := T)
  obtain ⟨c,mem,notE,low⟩ :=
    cheap_tag rows parent wide few he cap ⟨_,hi,_,ha,(par _ hv.1).trans hv.2⟩
  have plain : ∀ z, ¬wide z → ∀ x, Part E f c x → ∀ y, Part E f c y →
      h x = z → h y = z → x ≠ y → F.Adj x y := by
    intro z light x hx y hy xz yz diff
    have nz : h x ≠ none := fun eq => notE (hx.2.symm.trans ((blank _ hx.1).mp eq))
    have no : ¬RichLabel F E g (g x) := by
      intro rich
      apply light
      rw [← xz]
      refine ⟨nz,?_⟩
      intro u hu
      obtain ⟨a,b,w,ha,hb,hw,rest⟩ :=
        rich u ⟨hu.1,(exactG hu.2.symm nz).symm⟩
      exact ⟨a,b,w,⟨ha.1,tie ha.1 hx.1 ha.2⟩,⟨hb.1,tie hb.1 hx.1 hb.2⟩,
        ⟨hw.1,tie hw.1 hx.1 hw.2⟩,rest⟩
    exact clique _ no x hx.1 y hy.1 rfl (exactG (xz.trans yz.symm) nz).symm diff
  obtain ⟨A,sub,st,sz⟩ := idle.four_of_cheap hk parent wide par same plain (cut _ notE) mem low
  exact d.complete_four idle notE sub st sz

theorem active_cross_two (d : Lock G w p n r R S Y U)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (lim : ∀ B ⊆ Y \ (run p r ∪ U), Stable G B → B.card ≤ (S ∪ U).card+2) :
    ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ U) := by
  by_contra no
  obtain ⟨B,hb,st,sz⟩ := d.idle_four hk hs ht (fun q h e => no ⟨q,h,e⟩)
  have := lim B hb st
  omega

end Wow199.Alpha.Road.Lock
