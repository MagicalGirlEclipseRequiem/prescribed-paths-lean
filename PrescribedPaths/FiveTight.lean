import PrescribedPaths.WideStars
import PrescribedPaths.FreePay
import PrescribedPaths.TwinFinish

/- WideFinish -/
section
/- Combine the two tests. The size of the original separator is
   unrestricted. At f the extra unit is a contact with A, a leaf,
   or the first slot of the reverse strip. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j b k : ℕ} {R S Y U : Finset V}

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

theorem wide_finish (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (ht : TreeBound G k) (four : 4 ≤ k) (hk : U.card + 3 ≤ k)
    (cx : K3.Clique G (run p r)) (cq : K3.Clique G (run q t))
    (orig : advance G p n Y r = U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (book : Ledger (shield G p q r t) ((middle p q r t j Y U).image some)
      ((insert (q j) (S ∪ U)).image some) b)
    (hb : (S ∪ U).card = b) (skip : ∀ i, book.f i 0 ≠ some (q t))
    (bf : book.f = l.f) (bm : book.m = m)
    (sub : ∀ d, book.C d ⊆ l.top m d)
    (marks : ∀ i a, a ∈ book.D i → ∃ j, Hits (shield G p q r t) (l.f i a) (l.top m j)) : False := by
  let X := run p r
  let Q := run q t
  let J := insert (q j) (S ∪ U)
  let Z := middle p q r t j Y U
  let A := moving G p r
  let B := moving (shelter G p r) q t
  have zxq : Disjoint Z (X ∪ Q) := Finset.disjoint_left.mpr fun _ hv => a.mid_out hv
  have jxq : Disjoint J (X ∪ Q) := a.root_disjoint
  have zy : Z ⊆ Y := sdiff_subset.trans sdiff_subset
  have qs : Q ⊆ Y \ (X ∪ U) := a.run_sub
  have az' : Apart G A (Y \ (X ∪ U)) := a.left_apart_rest orig
  have bz : Apart G B Z := by
    unfold Z middle region
    rw [← singleton_union,union_comm {q j}]
    exact a.right_apart_rest uni
  have az : Apart G A Z := ⟨az'.1.mono_right sdiff_subset,fun _ h _ g =>
    az'.2 _ h _ (mem_region.mp g).1⟩
  have bsub : B ⊆ Y \ (X ∪ U) := a.right_sub.trans qs
  have ab : Apart G A B := ⟨az'.1.mono_right bsub,fun _ h _ g => az'.2 _ h _ (bsub g)⟩
  have aj : Disjoint A J := jxq.symm.mono_left (a.left_sub.trans subset_union_left)
  have bj : Disjoint B J := jxq.symm.mono_left (a.right_sub.trans subset_union_right)
  choose C hC ce _ using fun i => take_some (book.classes.1 i)
  have top : ∀ i, ∀ v ∈ C i, some v ∈ l.top m i := by
    intro i v hv
    apply sub i
    rw [ce i]
    exact mem_image_of_mem _ hv
  have miss : ∀ i, ∀ x ∈ X, ¬Hits G x (C i) := by
    rintro i x hx ⟨v,hv,e⟩
    obtain ⟨L,H,o⟩ := a.rep_open eq ready labels door (hC i hv) (top i v hv)
    have m := a.clear_left (hC i hv) (labels i).1 o
    rw [a.guard.road.loose_all a.guard.first cx] at m
    exact m ⟨x,hx,e.symm⟩
  have sole : ∀ i, ∀ x ∈ Q, Hits G x (C i) → x = q (t-1) := by
    rintro i x hx ⟨v,hv,e⟩
    by_contra ne
    exact bz.2 _ (a.right_nonfinal cq hx ne) _ (hC i hv) e
  have lower : ∃ (bonus : ℕ) (pay : V → ℕ),
      Budget.Classes G Z C ∧ (Hits G (p r) A ∨ 0 < bonus) ∧
      (∀ z ∈ J.erase (q t), pay z ≤ capacity G z Z ∨
        (z = p r ∧ ¬ Hits G (p r) A ∧ pay z ≤ capacity G (p r) (insert (p (r-1)) Z))) ∧
      k*(S ∪ U).card + bonus ≤ (∑ z ∈ J.erase (q t), pay z) +
        (tags G C (q t)).card + (tags G C (q (t-1))).card := by
    by_cases hit : Hits G (p r) A
    · obtain ⟨classes,low⟩ := twin_ledger a.guard.road.sides hs zy a.mid_dis.symm jxq zxq
        a.covers (mem_insert_of_mem a.first.sep) book hb skip C (fun i => (ce i).symm) miss sole
      exact ⟨0,fun z => capacity G z Z,classes,.inl hit,fun _ _ => .inl le_rfl,low⟩
    let pay (z : V) :=
      if z = p r then capacity G (p r) (insert (p (r-1)) Z) else capacity G z Z
    have cap (z : V) (hz : z ∈ J) :
        capacity (shield G p q r t) (some z) (Z.image some) ≤ pay z := by
      apply (twin_capacity (Finset.disjoint_left.mp jxq hz) zxq).trans
      by_cases he : z = p r
      · subst z
        rw [show pay (p r) = _ from ite_eq_left rfl]
        exact capacity_mono (subset_insert _ _)
      exact (ite_eq_right he).symm.le
    obtain ⟨base',strip⟩ := a.clean_pay cx eq ready inj labels door book bf bm sub marks
    have atF : pay (p r) = capacity G (p r) (insert (p (r-1)) Z) := ite_eq_left rfl
    obtain ⟨classes,low⟩ := strict_ledger a.guard.road.sides hs zy a.mid_dis.symm jxq zxq
      a.covers (mem_insert_of_mem a.first.sep) book hb skip C (fun i => (ce i).symm) miss sole
      a.guard.first.sep a.distinct_roots (bonus := 1) pay cap (by rw [atF]; exact base')
      (by rw [atF]; exact strip)
    refine ⟨1,pay,classes,.inr (by decide),?_,low⟩
    intro z _
    by_cases he : z = p r
    · subst z
      exact .inr ⟨rfl,hit,atF.le⟩
    exact .inl (ite_eq_right he).le
  obtain ⟨bonus,pay,classes,save,ple,low⟩ := lower
  have c := a.first.last
  have cw := qs c
  have c₀ := a.guard.first.last
  have miss₀ : ¬Hits G (p (r-1)) B := by
    rintro ⟨x,hx,e⟩
    exact a.right_apart_left.2 _ hx _ c₀ e.symm
  refine wide_rows a.guard.road.sides ht four hk (a.guard.extra.disjoint a.guard.road)
    a.first.sep a.outside a.guard.first.sep a.distinct_roots
    (a.left_sub.trans (a.guard.road.part_sub a.guard.first)) (bsub.trans sdiff_subset) zy
    ab az bz aj bj a.mid_dis (a.left_column hs cx orig) (a.right_column hs cq uni)
    (mem_sdiff.mp cw).1 (Finset.disjoint_right.mp jxq (mem_union_right _ c))
    (Finset.disjoint_right.mp zxq (mem_union_right _ c)) (Finset.disjoint_right.mp az'.1 cw)
    ?_ a.second_link.1.symm classes (a.guard.road.part_sub a.guard.first c₀)
    (Finset.disjoint_right.mp a.right_apart_left.1 c₀) miss₀ ple low
    (a.wide_few ht cq orig uni eq ready inj labels door classes top) save
  rintro ⟨v,hv,ev⟩
  exact az'.2 _ hv _ cw ev.symm

/-- Tightness after the second turn forces a contradiction if the first
    run promoted at most k−3 vertices, irrespective of the size of S. -/
theorem wide_impossible (a : Strike G w p q n r t j R S Y U)
    (hs : CutBound G k) (ht : TreeBound G k) (four : 4 ≤ k) (hk : U.card + 3 ≤ k)
    (cx : K3.Clique G (run p r)) (cq : K3.Clique G (run q t))
    (orig : advance G p n Y r = U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (size : 2 ≤ (S ∪ U).card)
    (bound : K3.independenceNumber G ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j})) ≤
      (S ∪ U).card) : False := by
  let _ : NeZero (S ∪ U).card := ⟨by omega⟩
  obtain ⟨l,eq,skip,f,inj,labels,door⟩ := a.twin_loom size rfl
  have tight : l.tight := by
    have lim : ∀ A ⊆ middle p q r t j Y U, Stable G A → A.card ≤ (S ∪ U).card := by
      intro T hT st
      unfold middle region at hT
      rw [← singleton_union,union_comm {q j}] at hT
      exact (stable_le_independence hT st).trans bound
    intro J hJ st
    apply lift_indep lim J hJ
    intro x hx y hy e
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hJ hx)
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hJ hy)
    exact st _ hx _ hy (twin_edge (a.mid_out hv) (a.mid_out hs) e)
  obtain ⟨m,ready,minimal⟩ := l.best tight
  obtain ⟨book,bf,bm,sub,marks⟩ := ready.recorded minimal
  exact a.wide_finish hs ht four hk cx cq orig uni eq ready inj labels door
    book rfl (by rw [bf]; exact skip) bf bm sub marks

end Wow199.Alpha.Road.Strike

end

/- WideGain -/
section
/- A relative bound in the complement of a missed component. The
   initial separator need not be minimum. The stronger bound retaining
   the number of new contacts also records the residual equality case. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {w : V} {n r j k : ℕ} {R S Y : Finset V}

omit [DecidableEq V] in
theorem move_one (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) :
    1 ≤ K3.independenceNumber G (moving G p r) := by
  have st : Stable G {p 0} := fun _ h _ g e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
  have mv : p 0 ∈ moving G p r := LeftReach.first .base
  simpa only [card_singleton] using stable_le_independence (singleton_subset_iff.mpr mv) st

theorem first_contact (h : Contact G p n Y r j (p 0)) :
    p j ∈ advance G p n Y r :=
  mem_advance.mpr ⟨j,mem_chances.mpr
    ⟨h.later,h.le,h.mem,_,LeftReach.first .base,h.edge.symm⟩,rfl⟩

/-- For at most k−3 promotions, equality in the two lower bounds from
    the movable set and the rest would give the forbidden tight pair. -/
theorem Minimal.wide_gain (mn : Minimal G w p n R S Y r)
    (d : Road G w p n R S Y) (f : First p n S r)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (wide : k ≤ S.card) (small : (advance G p n Y r).card + 3 ≤ k) :
    S.card + (advance G p n Y r).card + 3 ≤ K3.independenceNumber G Y := by
  let U := advance G p n Y r
  let W := Y \ (run p r ∪ U)
  let T := S ∪ U
  have guard := mn.lock d f
  have size : T.card = S.card + U.card := card_union_of_disjoint (guard.extra.disjoint d)
  have count : 2 ≤ T.card := by omega
  change S.card + U.card + 3 ≤ K3.independenceNumber G Y
  by_contra! fail
  have limit : ∀ B ⊆ W, Stable G B → B.card ≤ T.card + 1 := by
    intro B sub st
    have := d.advance_surplus f sub st
    have pos := move_one G p r
    omega
  obtain ⟨q,t,i,a⟩ := guard.select_strike (guard.active_cross hc hk hs ht limit)
  have low : K3.independenceNumber G W ≤ T.card + 1 := by
    obtain ⟨B,sub,st,eq⟩ := maximum_stable G W
    exact eq ▸ limit B sub st
  have cx := a.first_clique (by
    intro J sub st
    have := stable_le_independence sub st
    change J.card ≤ T.card + 2
    omega)
  exact a.wide_impossible hs ht hk small cx (a.second_clique low) rfl
    (a.tight low).1 count (a.exact_rest low).le

/-- Keeping the number of contacts gives a second useful lower bound
    when there are many promotions. -/
theorem Minimal.contact_gain (mn : Minimal G w p n R S Y r)
    (d : Road G w p n R S Y) (f : First p n S r) (hit : Contact G p n Y r j (p 0))
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (wide : k ≤ S.card) :
    S.card + 4 ≤ K3.independenceNumber G Y ∧
    S.card + min ((advance G p n Y r).card + 3) k ≤ K3.independenceNumber G Y := by
  have lo := mn.all_gain d f hc hk hs ht
  have pos := move_one G p r
  have non := card_pos.mpr ⟨_,first_contact hit⟩
  by_cases small : (advance G p n Y r).card + 3 ≤ k
  · have := mn.wide_gain d f hc hk hs ht wide small
    omega
  omega

end Wow199.Alpha.Road

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

/-- For every omitted component with m neighbours the other side
    contains an independent set of size at least m+4. -/
theorem Configuration.gain_four_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ A ⊆ Y, Stable G A ∧ S.card+4 ≤ A.card := by
  rcases d.cross_or_five_max hp hc hk hs ht with ⟨v,hv,cv⟩ | ⟨A,hA,st,sz⟩
  · have road : Alpha.Road G w p n R S Y :=
      ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath⟩
    obtain ⟨q,r,j,dq,f,mn,hit⟩ := (road.reach hv).select_cross cv
    have bound := (mn.contact_gain dq f hit hc hk hs ht d.wide).1
    obtain ⟨A,hA,st,sz⟩ := maximum_stable G Y
    exact ⟨A,hA,st,sz.symm ▸ bound⟩
  exact ⟨A,hA,st,by omega⟩

theorem Configuration.gain_four (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ A ⊆ Y, Stable G A ∧ S.card+4 ≤ A.card :=
  Configuration.gain_four_max d (MaxLine.ofLong hp) hc hk hs ht

theorem Configuration.gain_four_with_omitted_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    S.card + 4 + K3.independenceNumber G R ≤ K3.independenceNumber G univ := by
  obtain ⟨A,hA,hi,sz⟩ := d.gain_four_max hp hc hk hs ht
  obtain ⟨B,hB,hb,eq⟩ := maximum_stable G R
  have ap : Apart G A B := ⟨d.split.1.mono hA hB,fun _ a _ b => d.split.2 _ (hA a) _ (hB b)⟩
  have h := stable_le_independence (subset_univ _) (ap.join_stable hi hb)
  rw [card_union_of_disjoint ap.1,eq] at h
  omega

theorem Configuration.gain_four_with_omitted (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    S.card + 4 + K3.independenceNumber G R ≤ K3.independenceNumber G univ :=
  Configuration.gain_four_with_omitted_max d (MaxLine.ofLong hp) hc hk hs ht

/-- It suffices to bound the independence number of the common
    non-neighbours of each connected set in terms of its own fringe. -/
theorem trace_of_relative_three (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (h : ∀ R : Finset V, (G.induce (R : Set V)).Connected →
      ∀ A, Apart G A R → Stable G A → A.card ≤ (fringe G R).card+3) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,b⟩ := barrier_at hc hk hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside hk hs ht
  obtain ⟨A,sub,hi,sz⟩ := d.gain_four b.path hc four hs ht
  have ap : Apart G A R := ⟨d.split.1.mono_left sub,fun _ ha => d.split.2 _ (sub ha)⟩
  have := h R d.connected A ap hi
  rw [← d.real] at this
  omega

end Wow199

end

/- FiveTight -/
section
/- Equality at independence number k+5. Every omitted component is
   a clique with exactly k neighbours outside it. The first shortest
   crossing has one later contact, apart from a possible pair at k=4. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem Configuration.tight_at_five_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+4 ∧
      K3.independenceNumber G univ = k+5 ∧ K3.independenceNumber G (univ \ block p 0 n) ≤ 4 := by
  have step := d.gain_four_with_omitted_max hp hc hk hs ht
  obtain ⟨A,hA,st,sz⟩ := d.gain_four_max hp hc hk hs ht
  have low := sz.trans (stable_le_independence hA st)
  have s : Stable G {u} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have r := stable_le_independence (singleton_subset_iff.mpr d.outside) s
  rw [card_singleton] at r
  obtain ⟨B,sub,stable,size⟩ := maximum_stable G Y
  have ap : Apart G B {u} := by
    refine ⟨d.split.1.mono sub (singleton_subset_iff.mpr d.outside),?_⟩
    intro x hx v hv
    rw [mem_singleton.mp hv]
    exact d.split.2 _ (sub hx) _ d.outside
  have lim := ha _ (ap.join_stable stable s)
  rw [card_union_of_disjoint ap.1,card_singleton,size] at lim
  obtain ⟨C,_,hi,eq⟩ := maximum_stable G univ
  have total := ha _ hi
  have wide := d.wide
  have mov := hp.toSealed.moving_independence (d.missed _ d.outside) hs
  have sum := hp.toSealed.moving_total hc (d.missed _ d.outside)
  exact ⟨K3.clique_of_independence_le_one (by omega),by omega,by omega,by omega,by omega⟩

theorem Configuration.tight_at_five (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+4 ∧
      K3.independenceNumber G univ = k+5 ∧ K3.independenceNumber G (univ \ block p 0 n) ≤ 4 :=
  Configuration.tight_at_five_max d (MaxLine.ofLong hp) hc hk hs ht ha

theorem Configuration.first_at_five_max (d : Configuration G p n k u R S Y I H)
    (hp : MaxLine G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    ∃ q r j, Alpha.Road G w q n R S Y ∧ First q n S r ∧
      Alpha.Road.Minimal G w q n R S Y r ∧ Contact G q n Y r j (q 0) ∧
      (Alpha.Road.advance G q n Y r = {q j} ∨
        (k = 4 ∧ (Alpha.Road.advance G q n Y r).card = 2)) ∧
      (Alpha.Road.advance G q n Y r).card + K3.independenceNumber G (moving G q r) ≤ 3 := by
  obtain ⟨_,sz,inside,_⟩ := d.tight_at_five_max hp hc hk hs ht ha
  obtain ⟨v,hv,cv⟩ := d.cross_at_five_max hp hc hk hs ht ha
  have road : Alpha.Road G w p n R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath⟩
  obtain ⟨q,r,j,dq,f,mn,hit⟩ := (road.reach hv).select_cross cv
  have lo := mn.all_gain dq f hc hk hs ht
  have more := (mn.contact_gain dq f hit hc hk hs ht d.wide).2
  have pos := Alpha.Road.move_one G q r
  refine ⟨q,r,j,dq,f,mn,hit,?_,by omega⟩
  by_cases small : (Alpha.Road.advance G q n Y r).card ≤ 1
  · exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr (Alpha.Road.first_contact hit))
      (by rw [card_singleton]; exact small)).symm
  exact .inr ⟨by omega,by omega⟩

theorem Configuration.first_at_five (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+5) :
    ∃ q r j, Alpha.Road G w q n R S Y ∧ First q n S r ∧
      Alpha.Road.Minimal G w q n R S Y r ∧ Contact G q n Y r j (q 0) ∧
      (Alpha.Road.advance G q n Y r = {q j} ∨
        (k = 4 ∧ (Alpha.Road.advance G q n Y r).card = 2)) ∧
      (Alpha.Road.advance G q n Y r).card + K3.independenceNumber G (moving G q r) ≤ 3 :=
  Configuration.first_at_five_max d (MaxLine.ofLong hp) hc hk hs ht ha

/-- Even at independence number k+5 it suffices to have a single
    vertex belonging to every nonempty clique with k neighbours outside it. -/
theorem trace_at_five_cliques (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ A : Finset V, Stable G A → A.card ≤ k+5)
    (w : V) (hit : ∀ R, R.Nonempty → K3.Clique G R → (fringe G R).card = k → w ∈ R) :
    Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨p,n,u,b⟩ := barrier_at hc hk hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside hk hs ht
  obtain ⟨cl,sz,_⟩ := d.tight_at_five b.path hc four hs ht ha
  rw [d.real] at sz
  exact d.missed w (hit R d.exterior cl sz) b.path.root

end Wow199

end
