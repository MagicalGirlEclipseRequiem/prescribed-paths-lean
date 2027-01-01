import PrescribedPaths.ArmCharge
import PrescribedPaths.ArmBase

/- SecondCross -/
section
/- A crossing can be sought again while the first arm is frozen.
   Every group other than that arm retains its original neighborhood. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x y : V}
    {p q : ℕ → V} {n r i j k : ℕ} {R S Y U : Finset V}

theorem idle_gain (d : Lock G w p n r R S Y U)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (avoid : ∀ q, Reach (shelter G p r) p n q → ¬Crossing (shelter G p r) q n (S ∪ U)) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ (S ∪ U).card + 2 ≤ B.card := by
  classical
  let F := shelter G p r
  let T := S ∪ U
  have idle : Idle F w p n T :=
    ⟨d.path,⟨_,mem_union_left _ d.first.sep⟩,fun _ h => d.extra.label_on d.road h,
      fun h => d.end_out h,avoid⟩
  obtain ⟨u,hu⟩ := d.road.sides.exterior
  let e := runTag p n T (p 0)
  have cut : ∀ c, c ≠ e → ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) c x) → k ≤ (fringe F J).card := by
    intro c ne J hJ sub
    exact d.active_cut hs hJ (fun a ha =>
      ⟨(sub a ha).1,d.tag_out (sub a ha).1 (fun eq => ne ((sub a ha).2.symm.trans eq))⟩)
  have cap : ∀ b ∈ rootGaps p n (ends F p n) T,
      (marks F p (ends F p n) (runTag p n T) b).card +
        ((twice F p (ends F p n) (runTag p n T) b).erase e).card ≤ k := by
    intro b hb
    obtain ⟨g,mark⟩ := mem_rootGaps.mp hb
    obtain ⟨Q,tree,sep,attach,only,two,more⟩ := d.mark_spine g mark
    exact d.cover_cost idle ht g tree sep attach only two more
  obtain ⟨c,ne,A,sub,hi,sz⟩ := idle.two_in_one (d.first.pos.trans_le d.first.le)
    (d.road.arm_far d.first hc) (d.road.missed _ hu) hk e cut cap
  exact d.complete_three idle ne sub hi sz

theorem gain (d : Lock G w p n r R S Y U)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ (S ∪ U).card + 1 ≤ B.card := by
  by_cases cross : ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ U)
  · obtain ⟨q,h,hit⟩ := cross
    exact d.cross_gain h hit
  obtain ⟨B,hb,hi,sz⟩ := d.idle_gain hc hk hs ht (fun q h e => cross ⟨q,h,e⟩)
  exact ⟨B,hb,hi,by omega⟩

theorem active_cross (d : Lock G w p n r R S Y U)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (lim : ∀ B ⊆ Y \ (run p r ∪ U), Stable G B → B.card ≤ (S ∪ U).card+1) :
    ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ U) := by
  by_contra no
  obtain ⟨B,hb,hi,sz⟩ := d.idle_gain hc hk hs ht (fun q h e => no ⟨q,h,e⟩)
  have := lim B hb hi
  omega

end Wow199.Alpha.Road.Lock

namespace Wow199.Alpha.Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem Minimal.lock (mn : Minimal G w p n R S Y r)
    (d : Road G w p n R S Y) (f : First p n S r) :
    Lock G w p n r R S Y (advance G p n Y r) :=
  ⟨d,f,mn,mn.promote d f,fun _ h => advance_hit h⟩

theorem Minimal.all_gain (mn : Minimal G w p n R S Y r)
    (d : Road G w p n R S Y) (f : First p n S r)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    S.card + (advance G p n Y r).card + 1 + K3.independenceNumber G (moving G p r) ≤
      K3.independenceNumber G Y := by
  obtain ⟨B,hb,st,sz⟩ := (mn.lock d f).gain hc hk hs ht
  rw [card_union_of_disjoint ((mn.promote d f).disjoint d)] at sz
  exact (Nat.add_le_add_right sz _).trans (d.advance_surplus f hb st)

end Wow199.Alpha.Road

namespace Wow199.Alpha.OneContact
open Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem second (d : OneContact G w p n k R S Y r j)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k) :
    K3.independenceNumber G (Y \ (run p r ∪ {p j})) = k+2 ∧ K3.Clique G (moving G p r) ∧
    ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ {p j}) := by
  obtain ⟨B,hb,hi,sz⟩ := d.lock.gain hc d.four hs ht
  rw [d.count] at sz
  have low := sz.trans (stable_le_independence hb hi)
  obtain ⟨eq,cl⟩ := d.alternatives.resolve_left (fun h => by have := h.1; omega)
  refine ⟨eq,cl,d.lock.active_cross hc d.four hs ht ?_⟩
  intro A ha st
  rw [d.count]
  exact (stable_le_independence ha st).trans (by omega)

end Wow199.Alpha.OneContact

end

/- ArmStrike -/
section
/- Minimize the initial crossing run after the other arm has been
   frozen. Both rotation families keep the same length parameter. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

def Least {V : Type} (F : SimpleGraph V) (p : ℕ → V) (n : ℕ) (T : Finset V) (t : ℕ) : Prop :=
  ∀ q, Reach F p n q → ∀ i j, i < j → j ≤ n → q i ∈ T → q j ∉ T →
    F.Adj (q 0) (q j) → t ≤ i

structure Strike {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V) (p q : ℕ → V) (n r t j : ℕ) (R S Y U : Finset V) : Prop where
  guard : Lock G w p n r R S Y U
  reach : Reach (shelter G p r) p n q
  first : First q n (S ∪ U) t
  later : t < j
  le : j ≤ n
  outside : q j ∉ S ∪ U
  edge : (shelter G p r).Adj (q 0) (q j)
  least : Least (shelter G p r) p n (S ∪ U) t

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {w x : V} {p q : ℕ → V} {n r t j i k : ℕ} {R S Y U T : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem Least.distance (min : Least F p n T t) (l : Line F p n)
    (hq : Reach F p n q) (hi : q i ∈ T) (ij : i < j) (hj : j ≤ n)
    (hy : q j ∉ T) (e : F.Adj (q 0) (q j)) : i+t < j := by
  have rt : turn q j (j-1-i) ∈ T := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-i) = i by omega]
    exact hi
  have y : turn q j j ∉ T := by simpa [turn] using hy
  have edge : F.Adj (turn q j 0) (turn q j j) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,turn,ite_eq_right (Nat.lt_irrefl _)]
    simpa [Nat.sub_add_cancel (show 0 < j by omega)] using (hq.line l).adj (j-1) (by omega)
  have := min _ (hq.rotate hj e) _ _ (by omega : j-1-i < j) hj rt y edge
  omega

theorem Lock.select_strike (d : Lock G w p n r R S Y U)
    (hit : ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ U)) :
    ∃ q t j, Strike G w p q n r t j R S Y U := by
  classical
  let F := shelter G p r
  let T := S ∪ U
  let P := fun i => ∃ q j, Reach F p n q ∧ i < j ∧ j ≤ n ∧ q i ∈ T ∧ q j ∉ T ∧ F.Adj (q 0) (q j)
  have pos : ∃ i, P i := by
    obtain ⟨q,hq,i,j,rest⟩ := hit
    exact ⟨i,q,j,hq,rest⟩
  let t := Nat.find pos
  have ht : P t := Nat.find_spec pos
  obtain ⟨q,j,hq,lt,hj,hs,out,e⟩ := ht
  have min : Least F p n T t :=
    fun q h i j ij le ha hb e => Nat.find_min' pos ⟨q,j,h,ij,le,ha,hb,e⟩
  have first : 0 < t := Nat.pos_of_ne_zero (fun e => d.no_root hq (e ▸ hs))
  refine ⟨q,t,j,d,hq,⟨first,lt.le.trans hj,hs,?_⟩,lt,hj,out,e,min⟩
  exact fun i hi hi' => hi.not_ge (min _ hq i j (hi.trans lt) hj hi' out e)

namespace Strike

theorem start (a : Strike G w p q n r t j R S Y U) : q 0 ∈ Y \ (run p r ∪ U) :=
  (a.guard.cross_positions a.reach a.later a.le a.first.sep a.outside a.edge).1

theorem inner (a : Strike G w p q n r t j R S Y U) : q j ∈ Y \ (run p r ∪ U) :=
  (a.guard.cross_positions a.reach a.later a.le a.first.sep a.outside a.edge).2.1

theorem before (a : Strike G w p q n r t j R S Y U) : j < n-r :=
  (a.guard.next_active a.reach a.later a.le a.first.sep a.outside a.edge).1

theorem after (a : Strike G w p q n r t j R S Y U) : q (j+1) ∈ Y \ (run p r ∪ U) :=
  (a.guard.next_active a.reach a.later a.le a.first.sep a.outside a.edge).2

theorem distance (a : Strike G w p q n r t j R S Y U) : t + t < j :=
  a.least.distance a.guard.path.toLine a.reach a.first.sep a.later a.le a.outside a.edge

theorem next_miss (a : Strike G w p q n r t j R S Y U) :
    ¬G.Adj (q 0) (q (j+1)) := by
  intro ed
  have d := a.guard
  have gap := a.later
  have le := a.le
  have lt : j < n := a.before.trans_le (Nat.sub_le _ _)
  have e := d.keep a.reach.first (fun h => (mem_sdiff.mp a.start).2 (mem_union_left _ h)) ed
  have hq := a.reach.rotate lt e
  have hs : turn q (j+1) (j-t) ∈ S ∪ U := by
    rw [turn,ite_eq_left (by omega),Nat.add_sub_cancel,Nat.sub_sub_self gap.le]
    exact a.first.sep
  have eq : turn q (j+1) j = q 0 := by simp [turn]
  have first : turn q (j+1) 0 = q j := by simp [turn]
  have := a.least.distance d.path.toLine hq hs (by have := a.first.pos; omega : j-t < j) le
    (by rw [eq]; exact d.no_root a.reach) (by rw [eq,first]; exact a.edge.symm)
  omega

theorem plus_count (a : Strike G w p q n r t j R S Y U) :
    (Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).card = (S ∪ U).card := by
  have count := a.guard.turn_count a.reach.flip
  have eq : Minus (rev q n) n (S ∪ U) = Plus q n (S ∪ U) := by
    ext x
    rw [minus,Plus,mem_insert,ahead]
    simp only [rev,Nat.sub_self]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨i,hi,hs,hx⟩
      exact ⟨n-(i+1),by omega,hs,by rw [show n-(i+1)+1 = n-i by omega]; exact hx⟩
    rintro ⟨i,hi,hs,hx⟩
    refine ⟨n-(i+1),by omega,?_,?_⟩
    · rwa [show n-(n-(i+1)+1) = i by omega]
    rwa [Nat.sub_sub_self hi]
  rwa [eq] at count

theorem plus_stable (a : Strike G w p q n r t j R S Y U) :
    Stable G (Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))) := by
  have stable := (a.guard.turn_gate a.reach).independent
  rw [openers_rise] at stable
  exact a.guard.active_stable inter_subset_right (some_stable.mp stable)

end Strike
end Wow199.Alpha.Road
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w x : V} {p q : ℕ → V} {n r t j i k : ℕ} {R S Y U : Finset V}

theorem improved (a : Strike G w p q n r t j R S Y U) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧ Apart G B (loose G p r) ∧
      B.card = (S ∪ U).card + 1 := by
  let Z := Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))
  let v := q (j+1)
  have ap := a.guard.next_apart a.reach a.later a.le a.first.sep a.outside a.edge
  have pair : Apart G {v} Z := by
    have diff : v ≠ q 0 :=
      line_ne (a.reach.line a.guard.path.toLine) (a.before.trans_le (Nat.sub_le _ _))
        (Nat.zero_le _) (by omega)
    refine ⟨disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp ap.1
      (mem_singleton_self _) (mem_erase.mpr ⟨diff,h⟩)),?_⟩
    intro x hx y hy e
    by_cases eq : y = q 0
    · rw [mem_singleton.mp hx,eq] at e
      exact a.next_miss e.symm
    exact ap.2 _ hx _ (mem_erase.mpr ⟨eq,hy⟩) e
  have first : Apart G Z (loose G p r) := a.guard.tip_loose a.reach a.start
  have after : Apart G {v} (loose G p r) := by
    refine ⟨disjoint_singleton_left.mpr (fun h =>
      (mem_sdiff.mp a.after).2 (mem_union_left _ (loose_sub h))),?_⟩
    intro x hx y hy e
    rw [mem_singleton.mp hx] at e
    exact a.guard.new_loose a.reach a.start a.later a.before a.first.sep a.edge a.after ⟨y,hy,e⟩
  have st : Stable G {v} := fun _ ha _ hb e =>
    e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  refine ⟨{v} ∪ Z,union_subset (singleton_subset_iff.mpr a.after) inter_subset_right,
    pair.join_stable st a.plus_stable,?_,?_⟩
  · exact ⟨disjoint_union_left.mpr ⟨after.1,first.1⟩,
      fun _ hx _ hy => (mem_union.mp hx).elim (fun h => after.2 _ h _ hy)
        (fun h => first.2 _ h _ hy)⟩
  rw [card_union_of_disjoint pair.1,card_singleton,show Z.card = _ from a.plus_count,Nat.add_comm]

theorem total (a : Strike G w p q n r t j R S Y U) :
    (S ∪ U).card + 1 + K3.independenceNumber G (loose G p r) ≤
      K3.independenceNumber G Y := by
  obtain ⟨B,hb,st,ap,sz⟩ := a.improved
  obtain ⟨A,hA,hi,eq⟩ := maximum_stable G (loose G p r)
  have sep : Apart G B A := ⟨ap.1.mono_right hA,fun _ h _ g => ap.2 _ h _ (hA g)⟩
  have inc := (hA.trans loose_sub).trans (a.guard.road.part_sub a.guard.first)
  have h := stable_le_independence (union_subset (hb.trans sdiff_subset) inc)
    (sep.join_stable st hi)
  rwa [card_union_of_disjoint sep.1,sz,eq] at h

theorem first_clique (a : Strike G w p q n r t j R S Y U)
    (bound : ∀ A ⊆ Y, Stable G A → A.card ≤ (S ∪ U).card + 2) :
    K3.Clique G (run p r) := by
  by_contra no
  obtain ⟨A,ha,st,lo⟩ := a.guard.road.loose_card_pair a.guard.first no
  obtain ⟨B,hb,hi,eq⟩ := maximum_stable G Y
  have upper := bound B hb hi
  have lower := lo.trans (stable_le_independence ha st)
  have := a.total
  omega

end Wow199.Alpha.Road.Strike


namespace Wow199.Alpha.OneContact
open Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem strike (d : OneContact G w p n k R S Y r j)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ q t i, Strike G w p q n r t i R S Y {p j} :=
  d.lock.select_strike (d.second hc hs ht).2.2

theorem clique (d : OneContact G w p n k R S Y r j)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k) :
    K3.Clique G (run p r) := by
  obtain ⟨q,t,i,a⟩ := d.strike hc hs ht
  exact a.first_clique (by rw [d.count]; exact d.bound)

end Wow199.Alpha.OneContact

end
