import PrescribedPaths.ReversePay
import PrescribedPaths.Road

/- FrozenArm -/
section
/- Keep all edges within and outside the first run, allowing attachment
   to the rest of the graph only at its original separator. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X R S Y : Finset V}
    {s w : V} {p q : ℕ → V} {n r t i : ℕ}

def armGraph (G : SimpleGraph V) (X : Finset V) (s : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ X → b ∈ X ∨ b = s) ∧ (b ∈ X → a ∈ X ∨ a = s)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
theorem arm_sub : armGraph G X s ≤ G := fun _ _ e => e.1

omit [DecidableEq V] in
theorem arm_reach (h : Reach (armGraph G X s) p n q) : Reach G p n q := by
  induction h with
  | base => exact .base
  | flip _ ih => exact ih.flip
  | rotate _ hi e ih => exact ih.rotate hi e.1

theorem arm_path (d : Road G w p n R S Y) (f : First p n S r) :
    MaxLine (armGraph G (run p r) (p r)) w p n := by
  refine ⟨⟨d.path.inj,?_⟩,d.path.root,?_⟩
  · intro i hi
    refine ⟨d.path.adj i hi,?_,?_⟩
    · rw [d.run_index f hi.le,d.run_index f hi]
      intro h
      rcases (show i+1 ≤ r from h).eq_or_lt with he | h'
      · exact .inr (congrArg p he)
      exact .inl h'
    rw [d.run_index f hi,d.run_index f hi.le]
    exact fun h => .inl (by omega)
  intro q m l root
  exact d.path.limit ⟨l.inj,fun i hi => (l.adj i hi).1⟩ root

omit [DecidableEq V] in
/-- On each side of the unique occurrence of s, membership in X
    is constant along the path. -/
private theorem before_door (l : Line (armGraph G X s) q n)
    (ht : t ≤ n) (door : q t = s) (hi : i < t) :
    q 0 ∈ X ↔ q i ∈ X := by
  have h : Band q n {s} (fun v => v ∈ X) := by
    intro j hj a b
    have e := l.adj j hj
    exact ⟨fun u => (e.2.1 u).resolve_right (fun eq => b (mem_singleton.mpr eq)),
      fun v => (e.2.2 v).resolve_right (fun eq => a (mem_singleton.mpr eq))⟩
  apply h.along (hi.le.trans ht)
  intro j hj he
  exact line_ne l (by omega) ht (by omega) ((mem_singleton.mp he).trans door.symm)

omit [DecidableEq V] in
/-- In the reverse order the terminal segment precedes the door. -/
private theorem after_door (l : Line (armGraph G X s) (rev q n) n)
    (ht : t ≤ n) (door : q t = s) (lt : t < i) (hi : i ≤ n) :
    rev q n 0 ∈ X ↔ q i ∈ X := by
  have eq : rev q n (n-t) = s := by rwa [rev,Nat.sub_sub_self ht]
  have h := before_door l (Nat.sub_le n t) eq (show n-i < n-t by omega)
  rwa [show rev q n (n-i) = q i by rw [rev,Nat.sub_sub_self hi]] at h

private theorem count_front (l : Line G q n) (ht : t ≤ n) :
    (ShortHead.front q t).card = t := by
  have inj : Set.InjOn q (range t : Set ℕ) :=
    fun _ ha _ hb => l.inj ((mem_range.mp ha).le.trans ht) ((mem_range.mp hb).le.trans ht)
  rw [ShortHead.front,card_image_of_injOn inj,card_range]

/-- When the path starts in the first run, its original last vertex
    witnesses that the whole other side of the separator is outside.
    Counting the initial vertices then fixes the separator's position. -/
theorem arm_start (d : Road G w p n R S Y) (f : First p n S r)
    (hq : Reach (armGraph G (run p r) (p r)) p n q) (start : q 0 ∈ run p r) :
    (∀ i, i < r → q i ∈ run p r) ∧ q r = p r ∧
      (∀ i, r ≤ i → i ≤ n → q i ∉ run p r) := by
  have l := (d.arm_path f).toLine
  have line := hq.line l
  have back := hq.flip.line l
  obtain ⟨t,ht,door⟩ := hq.same.mpr (d.path.mem f.le)
  have early (i : ℕ) (hi : i < t) := (before_door line ht door hi).mp start
  have out : p n ∉ run p r := fun h => f.le.not_gt ((d.run_index f le_rfl).mp h)
  obtain ⟨z,hz,eq⟩ := hq.same.mpr (d.path.mem le_rfl)
  have tz : t < z := by
    rcases lt_trichotomy t z with h | h | h
    · exact h
    · have e : p n = p r := eq.symm.trans ((congrArg q h.symm).trans door)
      exact (d.last (e.symm ▸ f.sep)).elim
    exact (out (eq ▸ early z h)).elim
  have far : rev q n 0 ∉ run p r :=
    fun h => out (eq ▸ (after_door back ht door tz hz).mp h)
  have late (i : ℕ) (ti : t ≤ i) (hi : i ≤ n) : q i ∉ run p r := by
    intro h
    rcases ti.eq_or_lt with rfl | lt
    · rw [door] at h
      exact (lt_irrefl r) ((d.run_index f f.le).mp h)
    exact far ((after_door back ht door lt hi).mpr h)
  have same : ShortHead.front q t = run p r := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := ShortHead.mem_front.mp hv
      exact early i hi
    intro hv
    obtain ⟨i,hi,rfl⟩ := hq.same.mpr (block_on (by have := f.le; omega) hv)
    exact ShortHead.mem_front.mpr ⟨i,lt_of_not_ge (fun h => late i h hi hv),rfl⟩
  have tr : t = r := by
    rw [← count_front line ht,same]
    simpa only [ShortHead.front_block f.pos,run] using count_front l f.le
  subst t
  exact ⟨early,door,late⟩

/-- Every reachable ordering has the whole run at one end, with its
    original separator immediately next to it. -/
theorem arm_shape (d : Road G w p n R S Y) (f : First p n S r)
    (hq : Reach (armGraph G (run p r) (p r)) p n q) :
    ((∀ i, i < r → q i ∈ run p r) ∧ q r = p r ∧
      (∀ i, r ≤ i → i ≤ n → q i ∉ run p r)) ∨
    ((∀ i, i < r → rev q n i ∈ run p r) ∧ rev q n r = p r ∧
      (∀ i, r ≤ i → i ≤ n → rev q n i ∉ run p r)) := by
  have l := (d.arm_path f).toLine
  obtain ⟨t,ht,door⟩ := hq.same.mpr (d.path.mem f.le)
  obtain ⟨i,hi,e⟩ := hq.same.mpr (d.path.mem (Nat.zero_le _))
  have hx : q i ∈ run p r := e.symm ▸ f.mem f.pos
  rcases lt_trichotomy i t with h | rfl | h
  · exact .inl (d.arm_start f hq ((before_door (hq.line l) ht door h).mpr hx))
  · rw [door] at hx
    exact ((lt_irrefl r) ((d.run_index f f.le).mp hx)).elim
  exact .inr (d.arm_start f hq.flip ((after_door (hq.flip.line l) ht door h hi).mpr hx))

variable [Fintype V]

/-- In the original graph the far endpoint cannot touch the frozen
    run: every point there lies within r steps after its separator. -/
theorem Minimal.arm_miss (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (hq : Reach (armGraph G (run p r) (p r)) p n q)
    (out : q 0 ∉ run p r) : ¬Hits G (q 0) (run p r) := by
  obtain ⟨_,sep,late⟩ := (d.arm_shape f hq).resolve_left (fun h => out (h.1 _ f.pos))
  have hs : q (n-r) ∈ S := by
    change rev q n r ∈ S
    rw [sep]
    exact f.sep
  rintro ⟨v,hv,e⟩
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr (block_on (by have := f.le; omega) hv)
  have lt : n-r < i := by
    by_contra! he
    have h := late (n-i) (by have := f.le; omega) (Nat.sub_le n i)
    rw [rev,Nat.sub_sub_self hi] at h
    exact h hv
  have := (mn.transfer (q := q) (fun _ => hq.same)).distance (d.reach (arm_reach hq)) hs lt hi (d.part_sub f hv) e
  omega

omit [Fintype V] in
theorem arm_far (d : Road G w p n R S Y) (_f : First p n S r) (hc : G.Connected) :
    ∀ q, Reach (armGraph G (run p r) (p r)) p n q →
      ¬(armGraph G (run p r) (p r)).Adj (q 0) (q n) := by
  obtain ⟨u,hu⟩ := d.sides.exterior
  intro q hq e
  exact (arm_reach hq).separate hc (d.path.toSealed) (d.missed _ hu) e.1

end Wow199.Alpha.Road

end

/- OneContact -/
section
/- Necessary conditions at the first remaining independence value.
   A shortest crossing admits exactly one further ordinary contact. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha

structure OneContact {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V)
    (p : ℕ → V) (n k : ℕ) (R S Y : Finset V) (r j : ℕ) : Prop where
  road : Road G w p n R S Y
  first : First p n S r
  contact : Contact G p n Y r j (p 0)
  minimal : Road.Minimal G w p n R S Y r
  unique : Road.advance G p n Y r = {p j}
  size : S.card = k
  four : 4 ≤ k
  bound : ∀ A ⊆ Y, Stable G A → A.card ≤ k+3

namespace OneContact
open Road
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem roots (d : OneContact G w p n k R S Y r j) :
    ExtraRoots p n S Y {p j} r := by
  rw [← d.unique]
  exact d.minimal.promote d.road d.first

theorem far (d : OneContact G w p n k R S Y r j) : 2*r < j := by
  have h := d.contact
  exact (d.minimal.info d.road d.first (mem_chances.mpr
    ⟨h.later,h.le,h.mem,_,LeftReach.first .base,h.edge.symm⟩)).2.2

theorem count (d : OneContact G w p n k R S Y r j) :
    (S ∪ {p j}).card = k+1 := by
  rw [card_union_of_disjoint (d.roots.disjoint d.road),d.size,card_singleton]

theorem paid (d : OneContact G w p n k R S Y r j) :
    (S ∪ {p j}).card ≤ K3.independenceNumber G (Y \ (run p r ∪ {p j})) ∧
    K3.independenceNumber G (Y \ (run p r ∪ {p j})) +
      K3.independenceNumber G (moving G p r) ≤ k+3 := by
  have a := d.roots
  have hit : ∀ t ∈ ({p j} : Finset V), Hits G t (moving G p r) := by
    intro t ht
    rw [mem_singleton.mp ht]
    exact ⟨_,LeftReach.first .base,d.contact.edge.symm⟩
  have g := a.reverse_chamber d.road d.first
    (fun cover allow x y h => d.minimal.blocked d.road d.first a hit cover allow x y h)
  constructor
  · let C := openers (rise (rev p n)) (n+1) (insert none ((S ∪ {p j}).image some))
      ((Y \ (run p r ∪ {p j})).image some)
    have sub : C ⊆ (Y \ (run p r ∪ {p j})).image some := opener_sub
    obtain ⟨B,hb,eq,sz⟩ := take_some sub
    have hi : Stable (K3.plus G) C := by
      intro v hv z hz e
      have out : ∀ v ∈ C, v ∉ (run p r).image some := by
        intro v h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub h)
        exact fun q => (mem_sdiff.mp hx).2 (mem_union_left _ (by simpa using q))
      exact g.independent _ hv _ hz (mask_out (out v hv) (out z hz) e)
    rw [eq] at hi
    have upper := stable_le_independence hb (some_stable.mp hi)
    rw [← sz,show C.card = _ from a.reverse_count d.road d.first] at upper
    exact upper
  obtain ⟨B,hb,hi,eq⟩ := maximum_stable G (Y \ (run p r ∪ {p j}))
  obtain ⟨A,hA,st,eq'⟩ := maximum_stable G Y
  have lim := d.bound A hA st
  rw [← d.unique] at hb
  have upper := d.road.advance_surplus d.first hb hi
  rw [eq,← eq'] at upper
  exact upper.trans lim

theorem alternatives (d : OneContact G w p n k R S Y r j) :
    (K3.independenceNumber G (Y \ (run p r ∪ {p j})) = k+1 ∧
      K3.independenceNumber G (moving G p r) ≤ 2) ∨
    (K3.independenceNumber G (Y \ (run p r ∪ {p j})) = k+2 ∧
      K3.Clique G (moving G p r)) := by
  have sub : ({p 0} : Finset V) ⊆ moving G p r :=
    singleton_subset_iff.mpr (LeftReach.first .base)
  have hi : Stable G {p 0} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  have one := stable_le_independence sub hi
  rw [card_singleton] at one
  obtain ⟨l,h⟩ := d.paid
  rw [d.count] at l
  by_cases eq : K3.independenceNumber G (Y \ (run p r ∪ {p j})) = k+1
  · exact .inl ⟨eq,by omega⟩
  exact .inr ⟨by omega,K3.clique_of_independence_le_one (by omega)⟩

end OneContact
end Wow199.Alpha

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w u : V} {p : ℕ → V} {n k : ℕ} {R S Y I H : Finset V}

theorem Configuration.one_at_four (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+4) :
    ∃ q r j, Alpha.OneContact G w q n k R S Y r j := by
  obtain ⟨_,sz,_⟩ := d.tight_at_four hp hc hk hs ht ha
  obtain ⟨_,_,bound⟩ := d.omitted_at_four hp hc hk hs ht ha
  obtain ⟨v,hv,cv⟩ := d.cross_at_five hp hc hk hs ht (fun _ h => (ha _ h).trans (by omega))
  have road : Alpha.Road G w p n R S Y :=
    ⟨MaxLine.ofLong hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath⟩
  obtain ⟨q,r,j,dq,f,min,e⟩ := (road.reach hv).select_cross cv
  exact ⟨q,r,j,dq,f,e,min,min.unique_next dq f e hk hs ht d.wide (by rwa [sz]),sz,hk,bound⟩

end Wow199

end

/- ArmBase -/
section
/- The active part of the path after a shortest crossing.
   The frozen run remains at one end under every rotation. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

structure Lock {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (w : V) (p : ℕ → V) (n r : ℕ) (R S Y U : Finset V) : Prop where
  road : Road G w p n R S Y
  first : First p n S r
  min : Minimal G w p n R S Y r
  extra : ExtraRoots p n S Y U r
  hit : ∀ t ∈ U, Hits G t (moving G p r)

abbrev shelter {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (p : ℕ → V) (r : ℕ) := armGraph G (run p r) (p r)

namespace Lock
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x y : V}
  {p q : ℕ → V} {n r i k : ℕ} {R S Y U J : Finset V}

theorem path (d : Lock G w p n r R S Y U) : MaxLine (shelter G p r) w p n :=
  d.road.arm_path d.first

theorem no_root (d : Lock G w p n r R S Y U) (hq : Reach (shelter G p r) p n q) :
    q 0 ∉ S ∪ U := by
  intro hs
  rcases mem_union.mp hs with h | h
  · exact (d.road.reach (arm_reach hq)).first h
  obtain ⟨v,hv,e⟩ := d.hit _ h
  exact d.min.arm_miss d.road d.first hq (mem_sdiff.mp (d.extra.sub h)).2
    ⟨_,d.road.move_inside d.first hv,e⟩

theorem end_out (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n) : x ∉ S ∪ U := by
  obtain ⟨q,h,rfl⟩ := mem_ends.mp hx
  exact d.no_root h

theorem end_in (d : Lock G w p n r R S Y U) (hx : x ∈ ends (shelter G p r) p n) : x ∈ Y :=
  d.road.inY (end_on hx) (fun h => d.end_out hx (mem_union_left _ h))

theorem off_initial (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n) (out : x ∉ run p r) :
    ¬Hits G x (run p r) := by
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  exact d.min.arm_miss d.road d.first hq out

theorem keep (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n) (out : x ∉ run p r) (e : G.Adj x y) :
    (shelter G p r).Adj x y :=
  ⟨e,fun h => (out h).elim,fun h => (d.off_initial hx out ⟨_,h,e⟩).elim⟩

theorem active_cut (d : Lock G w p n r R S Y U) (hs : CutBound G k)
    (ne : J.Nonempty)
    (sub : ∀ v ∈ J, v ∈ ends (shelter G p r) p n ∧ v ∉ run p r) :
    k ≤ (fringe (shelter G p r) J).card := by
  obtain ⟨u,hu⟩ := d.road.sides.exterior
  obtain ⟨v,hv⟩ := ne
  have out := d.road.missed u hu
  have off : u ∉ fringe (shelter G p r) J := by
    intro hm
    obtain ⟨_,a,ha,e⟩ := mem_fringe.mp hm
    exact d.path.end_avoids out (sub _ ha).1 e.symm
  apply hs
  refine closed_cut hv (fun h => out (end_on (sub _ h).1))
    (fun h => (mem_fringe.mp h).1 hv) off ?_
  intro a ha b e
  by_cases hb : b ∈ J
  · exact .inl hb
  exact .inr (mem_fringe.mpr ⟨hb,a,ha,d.keep (sub _ ha).1 (sub _ ha).2 e⟩)

theorem tag_first (d : Lock G w p n r R S Y U) (on : On p n x) :
    runTag p n (S ∪ U) x = runTag p n (S ∪ U) (p 0) ↔ x ∈ run p r := by
  obtain ⟨i,hi,rfl⟩ := on
  have f := d.extra.first d.first
  rw [d.road.run_index d.first hi]
  constructor
  · intro eq
    exact lt_of_not_ge fun h => tag_ne d.path.toLine f.pos h hi f.sep eq.symm
  intro h
  exact (tag_eq d.path.toLine (Nat.zero_le _) hi
    (fun _ _ hj => f.early _ (hj.trans_lt h))).symm

theorem active_tag (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n)
    (out : runTag p n (S ∪ U) x ≠ runTag p n (S ∪ U) (p 0)) :
    x ∈ Y \ (run p r ∪ U) :=
  mem_sdiff.mpr ⟨d.end_in hx,fun h => (mem_union.mp h).elim
    (fun a => out ((d.tag_first (end_on hx)).mpr a)) (fun a => d.end_out hx (mem_union_right _ a))⟩

end Lock
end Wow199.Alpha.Road

namespace Wow199.Alpha.OneContact
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V}
    {p : ℕ → V} {n r j k : ℕ} {R S Y : Finset V}

theorem lock (d : OneContact G w p n k R S Y r j) : Road.Lock G w p n r R S Y {p j} := by
  refine ⟨d.road,d.first,d.minimal,d.roots,?_⟩
  intro v hv
  rw [mem_singleton.mp hv]
  exact ⟨_,LeftReach.first .base,d.contact.edge.symm⟩

end Wow199.Alpha.OneContact

end

/- ArmTurn -/
section
/- Any order reachable in the restricted graph keeps the frozen run
   at one end. The lifted route obstruction persists, and it forces
   successive roots to be separated. The two orientations therefore
   give the same number of active tips. -/

open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p q v : ℕ → V}
  {n r i j : ℕ} {R S Y U A : Finset V} {w x y : V}

private theorem arm_lift (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) :
    K3.plus (shelter G p r) ≤ mask G (run p r) (p r) := by
  intro a b e
  cases a with
  | none =>
    cases b with
    | none => exact (show False from e).elim
    | some y => exact ⟨trivial,by simp,fun _ => mem_insert_self ..⟩
  | some x =>
    cases b with
    | none => exact ⟨trivial,fun _ => mem_insert_self ..,by simp⟩
    | some y =>
      have edge : (shelter G p r).Adj x y := e
      refine ⟨edge.1,?_,?_⟩
      · intro hx
        have := edge.2.1 (by simpa using hx)
        simpa [doors] using this.symm
      intro hy
      have := edge.2.2 (by simpa using hy)
      simpa [doors] using this.symm

omit [DecidableEq V] in
private theorem onward (h : Reach G p n q) (next : Reach G q n v) : Reach G p n v := by
  induction next with
  | base => exact h
  | flip _ ih => exact ih.flip
  | rotate _ hi e ih => exact ih.rotate hi e

variable [Fintype V]

/-- The lifted restricted graph is a subgraph of the original mask.
    Changing the order does not change the vertex set to be covered. -/
theorem turn_gate (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q) :
    Gate (K3.plus (shelter G p r)) (rise q) (n+1)
      (insert none ((S ∪ U).image some)) ((Y \ (run p r ∪ U)).image some) := by
  have old := d.extra.chamber d.road d.first
    (fun cover allow a b path =>
      d.min.blocked d.road d.first d.extra d.hit cover allow a b path)
  have same (z : Option V) : On (rise q) (n+1) z ↔ On (rise p) (n+1) z := by
    cases z with
    | none => exact ⟨fun _ => ⟨0,Nat.zero_le _,rfl⟩,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
    | some z => rw [on_rise_some,on_rise_some,h.same]
  have sub := arm_lift G p r
  refine ⟨rise_circuit (h.line d.path.toLine),old.split,?_,?_⟩
  · exact fun a ha b hb e => old.border _ ha _ ((same b).mp hb) (sub e)
  intro s m l cover allow
  exact old.blocked s m ⟨l.inj,fun i hi => sub (l.adj _ hi)⟩
    (fun z hz => cover _ ((same z).mpr hz)) (fun z hz => (allow _ hz).imp_left (same z).mp)

/-- Opening the circuit between two consecutive roots would give
    a covering route with both ends roots. -/
theorem turn_gap (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (hi : i < n) (hs : q i ∈ S ∪ U) : q (i+1) ∉ S ∪ U := by
  intro ht
  have g := d.turn_gate h
  have arc : Arc (rise q) (n+1) (some (q i)) (some (q (i+1))) :=
    .inl ⟨i+1,Nat.succ_lt_succ hi,rfl,rfl⟩
  obtain ⟨s,gs,eq,_,same,_,_⟩ := g.cut arc.on.1
  have arc' : Arc (rise q) (n+1) (some (q i)) (s 0) :=
    (same _ _).mp (.inr ⟨eq,rfl⟩)
  have first := g.toCircuit.out_eq arc' arc
  exact gs.forbid .base (by rw [first]; exact mem_insert_of_mem (mem_image_of_mem _ ht))
    (by rw [eq]; exact mem_insert_of_mem (mem_image_of_mem _ hs))

theorem run_not_root (d : Lock G w p n r R S Y U) (hx : x ∈ run p r) : x ∉ S ∪ U := by
  obtain ⟨i,hi,rfl⟩ := d.first.index hx
  exact (d.extra.first d.first).early _ hi

/-- With the frozen run first, the same real root set is valid in
    the new order. Both the vertices of the run and its length agree. -/
theorem turn_first (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (start : q 0 ∈ run p r) :
    First q n S r ∧ run q r = run p r ∧ ExtraRoots q n S Y U r := by
  obtain ⟨early,door,late⟩ := d.road.arm_start d.first h start
  have f : First q n S r :=
    ⟨d.first.pos,d.first.le,by rw [door]; exact d.first.sep,
      fun i hi hs => d.run_not_root (early i hi) (mem_union_left _ hs)⟩
  have eq : run q r = run p r := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := f.index hx
      exact early _ hi
    intro hx
    obtain ⟨i,hi,rfl⟩ := h.same.mpr (block_on (by have := f.le; omega) hx)
    exact f.mem (lt_of_not_ge (fun le => late i le hi hx))
  refine ⟨f,eq,by rw [eq]; exact d.extra.sub,fun _ hu => h.same.mpr (d.extra.onPath _ hu),
    fun hu => d.end_out h.last (mem_union_right _ hu),fun _ hi => d.turn_gap h hi⟩

/-- Exactly one terminal lies in the frozen run, whether the run
    comes first or last. -/
theorem turn_count (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q) :
    (Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).card = (S ∪ U).card := by
  rcases d.road.arm_shape d.first h with left | right
  · obtain ⟨f,eq,a⟩ := d.turn_first h (left.1 0 d.first.pos)
    have count := a.reverse_count (d.road.reach (arm_reach h)) f
    rw [openers_rise,card_image_of_injective _ (Option.some_injective V),eq] at count
    exact count
  obtain ⟨f,eq,a⟩ := d.turn_first h.flip (right.1 0 d.first.pos)
  have count := a.count (d.road.reach (arm_reach h.flip)) f
  rw [openers_rise,card_image_of_injective _ (Option.some_injective V),eq] at count
  exact count

theorem turn_stable (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q) :
    Stable (shelter G p r) (Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))) := by
  have stable := (d.turn_gate h).reverse.independent
  rw [closers_rise] at stable
  exact some_stable.mp stable

/-- All edges between active vertices were retained in the restricted
    graph. -/
theorem active_stable (_d : Lock G w p n r R S Y U)
    (sub : A ⊆ Y \ (run p r ∪ U)) (stable : Stable (shelter G p r) A) :
    Stable G A := by
  have out : ∀ x ∈ A, x ∉ run p r :=
    fun _ hx hx' => (mem_sdiff.mp (sub hx)).2 (mem_union_left _ hx')
  intro x hx y hy e
  exact stable _ hx _ hy ⟨e,fun h => (out _ hx h).elim,fun h => (out _ hy h).elim⟩

theorem active_end (d : Lock G w p n r R S Y U)
    (hx : x ∈ ends (shelter G p r) p n) (out : x ∉ run p r) :
    x ∈ Y \ (run p r ∪ U) :=
  mem_sdiff.mpr ⟨d.end_in hx,fun m => (mem_union.mp m).elim out
    (fun hu => d.end_out hx (mem_union_right _ hu))⟩

/-- An edge across a root can start only at the unfrozen end. Its
    contact and the exposed predecessor are both in the active region. -/
theorem cross_positions (d : Lock G w p n r R S Y U)
    (h : Reach (shelter G p r) p n q) (ij : i < j) (jn : j ≤ n)
    (hs : q i ∈ S ∪ U) (out : q j ∉ S ∪ U) (hit : (shelter G p r).Adj (q 0) (q j)) :
    q 0 ∈ Y \ (run p r ∪ U) ∧ q j ∈ Y \ (run p r ∪ U) ∧
      q (j-1) ∈ Y \ (run p r ∪ U) := by
  have notDoor : q j ≠ p r :=
    fun eq => out (mem_union_left _ (eq.symm ▸ d.first.sep))
  have initial : q 0 ∉ run p r := by
    intro start
    obtain ⟨early,_,late⟩ := d.road.arm_start d.first h start
    have ri : r ≤ i := le_of_not_gt fun lt => d.run_not_root (early i lt) hs
    exact (hit.2.1 start).elim (late j (by omega) jn) notDoor
  have later : q j ∉ run p r := fun h' => d.off_initial h.first initial ⟨_,h',hit.1⟩
  have prev : q (j-1) ∉ run p r := by
    intro h'
    have edge := (h.line d.path.toLine).adj (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at edge
    exact (edge.2.1 h').elim later notDoor
  have hy := d.road.inY (h.same.mp (show On q n (q j) from ⟨j,jn,rfl⟩))
    (fun hj => out (mem_union_left _ hj))
  refine ⟨d.active_end h.first initial,mem_sdiff.mpr ⟨hy,?_⟩,
    d.active_end (h.prev_mem jn hit) prev⟩
  exact fun m => (mem_union.mp m).elim later (fun hu => out (mem_union_right _ hu))

/-- A crossing yields one independent vertex beyond the active tips,
    in the original graph. -/
theorem cross_gain (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (cross : Crossing (shelter G p r) q n (S ∪ U)) :
    ∃ A ⊆ Y \ (run p r ∪ U), Stable G A ∧ (S ∪ U).card + 1 ≤ A.card := by
  obtain ⟨i,j,ij,jn,hs,out,hit⟩ := cross
  obtain ⟨first,near,pre⟩ := d.cross_positions h ij jn hs out hit
  have apart := second_tip (h.line d.path.toLine)
    (fun _ g => d.no_root (onward h g)) (fun _ g => d.turn_gate (onward h g))
    first ij jn hs near pre hit
  have sing : Stable (shelter G p r) {q (j-1)} := fun _ hx _ hy e =>
    e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  have stable := apart.join_stable sing (d.turn_stable h)
  refine ⟨_,union_subset (singleton_subset_iff.mpr pre) inter_subset_right,
    d.active_stable (union_subset (singleton_subset_iff.mpr pre) inter_subset_right) stable,?_⟩
  rw [card_union_of_disjoint apart.1,card_singleton,d.turn_count h,Nat.add_comm]

end Wow199.Alpha.Road.Lock

end

/- ArmNext -/
section
/- A crossing closes the first part of the line into a circuit. The
   next vertex cannot meet a start after a root. Such an edge would
   either reconnect the opened circuit to the suffix directly, or
   expose a root in the suffix, allowing the two parts to be joined
   through the universal vertex. -/

open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [DecidableEq V] {F G : SimpleGraph V} {p q : ℕ → V}
  {n a i j l r : ℕ} {T W R S Y U : Finset V} {w : V}

private theorem divide (hp : Line F q n) (ai : a ≤ i) (ij : i < j) (jn : j ≤ n) :
    Disjoint (block q a i) (block q (i+1) j) ∧
    block q a i ∪ block q (i+1) j = block q a j := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,eq⟩ := mem_image.mp hy
    obtain ⟨_,ti⟩ := mem_Icc.mp ht
    obtain ⟨iz,zj⟩ := mem_Icc.mp hz
    have := hp.inj (by omega) (by omega) eq
    omega
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h <;>
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h <;>
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht <;> exact block_mem (by omega) (by omega)
  intro hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  rcases le_or_gt t i with left | right
  · exact mem_union_left _ (block_mem lo left)
  exact mem_union_right _ (block_mem right hi)

/-- Open the first circuit between position i and its successor. -/
private theorem opened (hp : Line F q n) (ij : i < j) (jn : j ≤ n)
    (hit : F.Adj (q 0) (q j)) :
    Six.Route F (block q 0 j) (q i) (q (i+1)) := by
  obtain ⟨dis,full⟩ := divide hp (Nat.zero_le _) ij jn
  rw [← full]
  exact (block_route hp (Nat.zero_le _) (ij.le.trans jn)).back.join
    (block_route hp ij jn).back dis hit

/-- The conclusion holds for every old root successor, with no
    restriction on membership in the active region. -/
theorem gate_next_apart (hp : Line F q n)
    (g : Gate (K3.plus F) (rise q) (n+1) (insert none (T.image some)) (W.image some))
    (ij : i < j) (jn : j < n) (hs : q i ∈ T) (out : q j ∉ T)
    (hit : F.Adj (q 0) (q j)) :
    Apart F {q (j+1)} ((Plus q n T).erase (q 0)) := by
  have no {x : V} {z : Option V} (hx : x ∈ T) (hz : z ∈ insert none (T.image some))
      (path : Six.Route (K3.plus F) (insert none ((block q 0 n).image some)) (some x) z) :
      False :=
    g.no_route (mem_insert_of_mem (mem_image_of_mem _ hx)) hz path
      (fun _ h => on_rise_iff.mp h) (fun _ h => .inl (on_rise_iff.mpr h))
  have later {x : V} (hx : x ∈ (Plus q n T).erase (q 0)) :
      ∃ l, l < n ∧ q l ∈ T ∧ q (l+1) = x := by
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact ahead.mp ((mem_insert.mp hx).resolve_left ne)
  constructor
  · apply Finset.disjoint_singleton_left.mpr
    intro hx
    obtain ⟨l,ln,sl,eq⟩ := later hx
    exact out (Nat.succ.inj (hp.inj ln jn eq) ▸ sl)
  intro x hx y hy edge
  obtain rfl := mem_singleton.mp hx
  obtain ⟨l,ln,sl,rfl⟩ := later hy
  obtain ⟨dis,full⟩ := divide hp (Nat.zero_le _) jn le_rfl
  rcases lt_trichotomy l j with lj | rfl | jl
  · have route := (opened hp lj jn.le hit).join
      (block_route hp jn le_rfl) dis edge.symm
    rw [full] at route
    have cap := (through route).join (Six.Route.one (K3.plus F) none)
      (disjoint_singleton_right.mpr (by simp)) trivial
    rw [union_comm,singleton_union] at cap
    exact no sl (mem_insert_self ..) cap
  · exact out sl
  obtain ⟨ds,eq⟩ := divide hp jl ln le_rfl
  have tail := (block_route hp jl ln.le).back.join
    (block_route hp ln le_rfl) ds edge
  rw [eq] at tail
  have cap := (through (opened hp ij jn.le hit)).join (Six.Route.one (K3.plus F) none)
    (disjoint_singleton_right.mpr (by simp)) trivial
  rw [union_comm,singleton_union] at cap
  have both := cap.join (through tail).back
    (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr dis⟩)
    trivial
  rw [insert_union,← image_union,full] at both
  exact no hs (mem_insert_of_mem (mem_image_of_mem _ sl)) both

variable [Fintype V]

theorem next_active (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (ij : i < j) (jn : j ≤ n) (hs : q i ∈ S ∪ U) (out : q j ∉ S ∪ U)
    (hit : (shelter G p r).Adj (q 0) (q j)) :
    j < n-r ∧ q (j+1) ∈ Y \ (run p r ∪ U) := by
  obtain ⟨start,near,_⟩ := d.cross_positions h ij jn hs out hit
  have outside : q 0 ∉ run p r := fun hx => (mem_sdiff.mp start).2 (mem_union_left _ hx)
  obtain ⟨early,door,late⟩ :=
    (d.road.arm_shape d.first h).resolve_left (fun s => outside (s.1 _ d.first.pos))
  have rj : r ≤ n-j := by
    by_contra! lt
    have mem := early (n-j) lt
    rw [rev,Nat.sub_sub_self jn] at mem
    exact (mem_sdiff.mp near).2 (mem_union_left _ mem)
  have ne : j ≠ n-r := by
    intro eq
    apply out
    rw [eq]
    exact mem_union_left _ (show rev q n r ∈ S by rw [door]; exact d.first.sep)
  have lt : j < n-r := by omega
  have step : j < n := by omega
  have omitRoot : q (j+1) ∉ S ∪ U :=
    fun ht => gate_later_tip (h.line d.path.toLine) (d.turn_gate h) ij.le step hs ht hit
  have away := late (n-(j+1)) (by omega) (Nat.sub_le _ _)
  rw [rev,Nat.sub_sub_self step] at away
  have on : On p n (q (j+1)) := h.same.mp ⟨_,step,rfl⟩
  refine ⟨lt,mem_sdiff.mpr ⟨d.road.inY on (fun s => omitRoot (mem_union_left _ s)),?_⟩⟩
  exact fun m => (mem_union.mp m).elim away (fun t => omitRoot (mem_union_right _ t))

theorem next_apart (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (ij : i < j) (jn : j ≤ n) (hs : q i ∈ S ∪ U) (out : q j ∉ S ∪ U)
    (hit : (shelter G p r).Adj (q 0) (q j)) :
    Apart G {q (j+1)} ((Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q 0)) := by
  obtain ⟨lt,inside⟩ := d.next_active h ij jn hs out hit
  have miss := gate_next_apart (h.line d.path.toLine) (d.turn_gate h) ij (by omega) hs out hit
  have sub : (Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q 0) ⊆
      (Plus q n (S ∪ U)).erase (q 0) := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,(mem_inter.mp hx).1⟩
  refine ⟨miss.1.mono_right sub,?_⟩
  intro x hx y hy e
  obtain rfl := mem_singleton.mp hx
  have active := (mem_inter.mp (mem_erase.mp hy).2).2
  exact miss.2 _ (mem_singleton_self _) _ (sub hy)
    ⟨e,fun t => ((mem_sdiff.mp inside).2 (mem_union_left _ t)).elim,
      fun t => ((mem_sdiff.mp active).2 (mem_union_left _ t)).elim⟩

end Wow199.Alpha.Road.Lock

end

/- ArmLoose -/
section
/- With the frozen run last, a path covering the initial interval and
   ending at any root rules out a contact from the next position to
   every possible tip of the run. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q : ℕ → V} {n r i j : ℕ} {w x z : V} {R S Y U : Finset V}

/-- In this orientation the original separator occupies position n-r. -/
theorem end_block (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (start : q 0 ∈ Y \ (run p r ∪ U)) :
    q (n-r) = p r ∧ ∀ i, i ≤ n → (q i ∈ run p r ↔ n-r < i) := by
  have out : q 0 ∉ run p r := fun hx => (mem_sdiff.mp start).2 (mem_union_left _ hx)
  obtain ⟨early,door,late⟩ := (d.road.arm_shape d.first h).resolve_left
    (fun l => out (l.1 0 d.first.pos))
  have le := d.first.le
  refine ⟨door,?_⟩
  intro i hi
  have eq : rev q n (n-i) = q i := by rw [rev,Nat.sub_sub_self hi]
  rw [← eq]
  constructor
  · intro hx
    exact lt_of_not_ge fun le => late (n-i) (by omega) (Nat.sub_le _ _) hx
  intro lt
  exact early (n-i) (by omega)

/-- Join the interval from j+1 to the door to one of the two ends of
    the frozen run. At the other end the universal vertex can start any
    traversal of [0,j] ending at a real root. -/
theorem loose_after (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (start : q 0 ∈ Y \ (run p r ∪ U)) (jn : j < n)
    (next : q (j+1) ∈ Y \ (run p r ∪ U)) (root : z ∈ S ∪ U)
    (path : Six.Route G (block q 0 j) x z) :
    ¬Hits G (q (j+1)) (loose G p r) := by
  obtain ⟨door,whereX⟩ := d.end_block h start
  have lim : j+1 ≤ n-r := le_of_not_gt (fun lt =>
    (mem_sdiff.mp next).2 (mem_union_left _ ((whereX _ jn).mpr lt)))
  have line := (arm_reach h).line d.road.path.toLine
  let L := block q (j+1) (n-r)
  let H := block q 0 j
  let X := run p r
  have left : Six.Route G L (q (j+1)) (p r) := by
    have route := block_route line lim (Nat.sub_le n r)
    rwa [door] at route
  have right := (Six.Route.one (K3.plus G) none).join (through path)
    (disjoint_singleton_left.mpr (by simp)) trivial
  rw [singleton_union] at right
  have dis (a b : ℕ) (le : b ≤ n-r) : Disjoint (block q a b) X := by
    apply Finset.disjoint_left.mpr
    intro v hv hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have he := (mem_Icc.mp hi).2.trans le
    exact he.not_gt ((whereX i (he.trans (Nat.sub_le n r))).mp hx)
  have ld : Disjoint L X := dis _ _ le_rfl
  have hd : Disjoint H X := dis _ _ (by omega)
  have sep : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro v hv ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,eq⟩ := mem_image.mp ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    have up := (mem_Icc.mp hb).2
    have := line.inj (up.trans jn.le) (hi.trans (Nat.sub_le _ _)) eq
    omega
  have full : L ∪ X ∪ H = block p 0 n := by
    apply Subset.antisymm
    · have sub (a b : ℕ) (le : b ≤ n) : block q a b ⊆ block p 0 n := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := h.same.mp (block_on le hv)
        exact block_mem (Nat.zero_le _) hi
      have xs : X ⊆ block p 0 n := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := d.first.index hv
        exact block_mem (Nat.zero_le _) (hi.le.trans d.first.le)
      exact union_subset (union_subset (sub _ _ (Nat.sub_le _ _)) xs) (sub _ _ jn.le)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := h.same.mpr (block_on le_rfl hv)
    rcases le_or_gt i j with e | e
    · exact mem_union_right _ (block_mem (Nat.zero_le _) e)
    apply mem_union_left
    rcases le_or_gt i (n-r) with ht | ht
    · exact mem_union_left _ (block_mem e ht)
    exact mem_union_right _ ((whereX _ hi).mpr ht)
  have cover : L.image some ∪ X.image some ∪ insert none (H.image some) = base p n := by
    rw [union_insert,← image_union,← image_union,full,base]
  refine d.min.no_route_hit d.road d.first d.hit
    (mem_insert_of_mem (mem_image_of_mem _ root))
    ((disjoint_image (Option.some_injective V)).mpr ld)
    (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr hd⟩)
    (disjoint_insert_right.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr sep⟩)
    (through left) right ?_ ?_
  · exact cover.ge
  exact cover.le.trans subset_union_left

/-- Each active initial tip misses the freely traversable tips. -/
theorem tip_loose (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (start : q 0 ∈ Y \ (run p r ∪ U)) :
    Apart G (Plus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))) (loose G p r) := by
  have out {v : V} (hv : v ∈ Y \ (run p r ∪ U)) : v ∉ run p r :=
    fun hx => (mem_sdiff.mp hv).2 (mem_union_left _ hx)
  refine ⟨Finset.disjoint_left.mpr (fun _ hv hx => out (mem_inter.mp hv).2 (loose_sub hx)),?_⟩
  intro v hv y hy e
  obtain ⟨tip,active⟩ := mem_inter.mp hv
  rcases mem_insert.mp tip with rfl | tip
  · exact d.off_initial h.first (out start) ⟨_,loose_sub hy,e⟩
  obtain ⟨i,hi,root,rfl⟩ := ahead.mp tip
  have line := (arm_reach h).line d.road.path.toLine
  exact d.loose_after h start hi active root (block_route line (Nat.zero_le _) hi.le)
    ⟨y,hy,e⟩

/-- A contact closes the initial interval into a cycle. Opening it
    at the earlier root gives a traversal ending there, so the next
    vertex is also excluded from all freely traversable tips. -/
theorem new_loose (d : Lock G w p n r R S Y U) (h : Reach (shelter G p r) p n q)
    (start : q 0 ∈ Y \ (run p r ∪ U)) (ij : i < j) (jn : j < n-r)
    (root : q i ∈ S ∪ U) (hit : (shelter G p r).Adj (q 0) (q j))
    (next : q (j+1) ∈ Y \ (run p r ∪ U)) : ¬Hits G (q (j+1)) (loose G p r) := by
  have lt := jn.trans_le (Nat.sub_le n r)
  have line := ShortHead.line_part ((arm_reach h).line d.road.path.toLine) lt.le
  have initial : Reach G q j q := .base
  obtain ⟨v,hv,stop⟩ := initial.cycle_start line hit.1 ij.le
  have eq : block v 0 j = block q 0 j := by
    ext a
    constructor
    · intro ha
      obtain ⟨t,ht,rfl⟩ := hv.same.mp (block_on le_rfl ha)
      exact block_mem (Nat.zero_le _) ht
    intro ha
    obtain ⟨t,ht,rfl⟩ := hv.same.mpr (block_on le_rfl ha)
    exact block_mem (Nat.zero_le _) ht
  have path := (block_route (hv.line line) (Nat.zero_le _) le_rfl).back
  rw [eq,stop] at path
  exact d.loose_after h start lt next root path

end Wow199.Alpha.Road.Lock

end
