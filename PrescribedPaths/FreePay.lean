import PrescribedPaths.TwinFinish

/- SoloFit -/
section
/- A single shift determines all the changed lower entries. Recording
   its bins when choosing the team keeps the original starts at every
   empty position, in addition to the tips and the fixed ends. -/
open SimpleGraph Finset
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {H S : Finset V} {l : Loom G H S b} {m : Fin b → ℕ} {j : Fin b} {x : V}

theorem Shift.solo_fit (p : Shift l m j x) (hm : l.allows m) (hd : Separate l m) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j}, u.tip j = x ∧
      (∀ i, i ≠ j → u.tip i = l.first i) ∧ (∀ i, u.stop i 0 = l.exit i) ∧
      u.d = m ∧ (∀ i a, 0 < a → a ≤ m i → u.stop i a = l.f i a) ∧
      (∀ i a, a < m i → p.bin i a = ∅ → u.start i a = l.f i a) := by
  have pick : ∀ k, ∃ z, ∃ r : Shift l m k z,
      (k = j → z = x ∧ r.bin = p.bin) ∧ (k ≠ j → z = l.first k ∧ r.free) := by
    intro k
    by_cases e : k = j
    · subst k
      exact ⟨x,p,fun _ => ⟨rfl,rfl⟩,fun hn => (hn rfl).elim⟩
    obtain ⟨r,hr⟩ := l.stay hm k
    exact ⟨_,r,fun h => (e h).elim,fun _ => ⟨rfl,hr⟩⟩
  choose X A hj hb using pick
  have only (i : Fin b) (a : ℕ) (k : Fin b) (hn : ((A k).bin i a).Nonempty) :
      k = j := by
    by_contra he
    rw [(hb k he).2 i a] at hn
    exact not_nonempty_empty hn
  have t : Team l m {j} X A :=
    ⟨hm,fun k hk => (hb k (mt mem_singleton.mpr hk)).1,hd,
      fun i a k s hk hs => (only i a k hk).trans (only i a s hs).symm⟩
  obtain ⟨u,ends,hu,ht,hstop,hstart⟩ := t.layout_with
  refine ⟨u,(ht j).trans (hj j rfl).1,fun i hi => (ht i).trans (hb i hi).1,
    ends,hu,hstop,?_⟩
  intro i a ha hp
  apply hstart i a ha
  intro k
  by_cases e : k = j
  · rw [(hj k e).2]
    exact hp
  exact (hb k e).2 i a

end Wow199.Budget

end

/- Turned -/
section
/- Reverse the initial segment ending at a selected atom. A cut after the pivot
   cell retains both the new starting vertex and the original exit of
   that cell. The remaining complete cells, if any, form a second path. -/
open SimpleGraph Finset
namespace Wow199.Budget.Layout

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {P W S : Finset V} {F : Finset (Fin b)} {j : Fin b}

/-- Cutting just after i leaves one path if the next cell was already
    the exposed one. Otherwise both resulting paths are recorded. -/
def Rerouted (l : Layout G P W S F) (i j : Fin b) (v : V) : Prop :=
  (j = i+1 ∧ ∃ T, P ⊆ T ∧ T ⊆ W ∧ Six.Route G T v (l.stop i 0)) ∨
  (j ≠ i+1 ∧ ∃ A B, P ⊆ A ∪ B ∧ A ∪ B ⊆ W ∧ Disjoint A B ∧
    Six.Route G A v (l.stop i 0) ∧ Six.Route G B (l.tip (i+1)) (l.stop (j-1) 0))

namespace TurnCell
variable {a c : ℕ} {l : Layout G P W S F} {x y u v : V} {D E : Fin b → ℕ → Prop}

/- The atom bookkeeping from LayoutCut is private to Layout. Here the
   span only needs the case of a single missing entering edge. -/
private def Segment (l : Layout G P W S F) (D : Fin b → ℕ → Prop) (x y : V) : Prop :=
  ∃ T : Finset V, Six.Route G T x y ∧
    ∀ z, z ∈ T ↔ ∃ k t, t ≤ l.d k ∧ D k t ∧ z ∈ l.atom k t

private theorem Segment.change (s : Segment l D x y)
    (he : ∀ k t, t ≤ l.d k → (D k t ↔ E k t)) : Segment l E x y := by
  obtain ⟨T,ht,hm⟩ := s
  refine ⟨T,ht,fun z => (hm z).trans ⟨?_,?_⟩⟩
  · rintro ⟨k,t,ht,h,hz⟩
    exact ⟨k,t,ht,(he k t ht).mp h,hz⟩
  rintro ⟨k,t,ht,h,hz⟩
  exact ⟨k,t,ht,(he k t ht).mpr h,hz⟩

private theorem Segment.back (s : Segment l D x y) : Segment l D y x := by
  obtain ⟨T,ht,hm⟩ := s
  exact ⟨T,ht.back,hm⟩

private theorem Segment.link (s : Segment l D x y) (r : Segment l E u v)
    (hd : ∀ k t, t ≤ l.d k → D k t → E k t → False) (e : G.Adj y u) :
    Segment l (fun k t => D k t ∨ E k t) x v := by
  obtain ⟨T,ht,hm⟩ := s
  obtain ⟨U,hu,hn⟩ := r
  have dis : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,t,ht,h,hz⟩ := (hm z).mp hz
    obtain ⟨j,w,hw,h',hz'⟩ := (hn z).mp hz'
    have ne : k ≠ j ∨ t ≠ w := by
      by_contra! he
      obtain ⟨rfl,rfl⟩ := he
      exact hd _ _ ht h h'
    exact Finset.disjoint_left.mp (l.sep k t ht j w hw ne) hz hz'
  refine ⟨_,ht.join hu dis e,?_⟩
  intro z
  rw [mem_union,hm,hn]
  constructor
  · rintro (⟨k,t,ht,h,hz⟩ | ⟨k,t,ht,h,hz⟩)
    · exact ⟨k,t,ht,.inl h,hz⟩
    exact ⟨k,t,ht,.inr h,hz⟩
  rintro ⟨k,t,ht,h|h,hz⟩
  · exact .inl ⟨k,t,ht,h,hz⟩
  exact .inr ⟨k,t,ht,h,hz⟩

private theorem single (l : Layout G P W S F) (i : Fin b) (a : ℕ) (ha : a ≤ l.d i) :
    Segment l (fun k t => k = i ∧ t = a) (l.start i a) (l.stop i a) := by
  refine ⟨_,l.route i a ha,fun z => ⟨fun h => ⟨i,a,ha,⟨rfl,rfl⟩,h⟩,?_⟩⟩
  rintro ⟨_,_,_,⟨rfl,rfl⟩,hz⟩
  exact hz

private theorem part (l : Layout G P W S F) (i : Fin b)
    (hac : a ≤ c) (hc : c ≤ l.d i) :
    Segment l (fun k t => k = i ∧ a ≤ t ∧ t ≤ c) (l.start i c) (l.stop i a) := by
  induction c, hac using Nat.le_induction with
  | base =>
    exact (single l i a hc).change (fun _ _ _ => by simp only [le_antisymm_iff]; omega)
  | succ c h ih =>
    have m := (single l i (c+1) hc).link (ih (by omega))
      (fun _ _ _ h₁ h₂ => by omega) (l.edge i c hc)
    exact m.change (fun _ _ _ => by omega)

private theorem whole (l : Layout G P W S F) (i : Fin b) :
    Segment l (fun k _ => k = i) (l.tip i) (l.stop i 0) := by
  apply (part l i (Nat.zero_le _) le_rfl).change
  intro k t ht
  constructor
  · exact And.left
  rintro rfl
  exact ⟨rfl,Nat.zero_le _,ht⟩

private def pos (o k : Fin b) : ℕ := (k-o).val
private def cell (o : Fin b) (w : ℕ) : Fin b := o + Fin.ofNat b w

private theorem cell_pos (o k : Fin b) : cell o (pos o k) = k := by
  rw [cell,pos,Fin.ofNat_val_eq_self,add_comm,sub_add_cancel]

private theorem pos_cell (o : Fin b) (hc : c < b) : pos o (cell o c) = c := by
  rw [pos,cell,add_comm,add_sub_cancel_right,Fin.val_ofNat,Nat.mod_eq_of_lt hc]

omit [NeZero b] in
private theorem pos_lt (o k : Fin b) : pos o k < b := (k-o).isLt

private theorem cell_succ (o : Fin b) (w : ℕ) : cell o w + 1 = cell o (w+1) := by
  have eq : Fin.ofNat b w + 1 = Fin.ofNat b (w+1) := by
    apply Fin.ext
    exact (Nat.add_mod w 1 b).symm
  rw [cell,cell,add_assoc,eq]

private theorem first (o : Fin b) : cell o 0 = o := by simp [cell]
private theorem initial (o : Fin b) : pos o o = 0 := by simp [pos]

private theorem prior_cell {o k : Fin b} (h : 0 < pos o k) :
    cell o (pos o k - 1) = k - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [cell_succ,Nat.sub_add_cancel h,cell_pos]

private theorem final_cell (o : Fin b) : cell o (b-1) = o - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [cell_succ,Nat.sub_add_cancel (NeZero.pos b),cell]
  have zero : Fin.ofNat b b = 0 := by ext; simp
  rw [zero,add_zero]

private theorem same_pos (j k i : Fin b) : k = i ↔ pos j k = pos j i := by
  constructor
  · exact congrArg (pos j)
  intro e
  rw [← cell_pos j k,e,cell_pos]

private theorem span (l : Layout G P W S {j}) (hac : a < c) (hc : c ≤ b) :
    Segment l (fun k _ => a ≤ pos j k ∧ pos j k < c)
      (l.tip (cell j a)) (l.stop (cell j (c-1)) 0) := by
  change a+1 ≤ c at hac
  induction c, hac using Nat.le_induction with
  | base =>
    rw [Nat.add_sub_cancel]
    apply (whole l (cell j a)).change
    intro k t _
    rw [same_pos j k (cell j a),pos_cell j (show a < b from hc)]
    omega
  | succ c h ih =>
    have left := ih (by omega)
    have cp := pos_cell j (show c < b from hc)
    have ne : cell j c ∉ ({j} : Finset (Fin b)) := by
      intro hm
      rw [mem_singleton.mp hm,initial] at cp
      omega
    have e : G.Adj (l.stop (cell j (c-1)) 0) (l.tip (cell j c)) := by
      have eq : cell j (c-1)+1 = cell j c := by
        rw [cell_succ,Nat.sub_add_cancel (by omega : 1 ≤ c)]
      have edge := l.join (cell j (c-1)) (by rwa [eq])
      rw [eq] at edge
      exact edge
    have joined := left.link (whole l (cell j c)) (by
      intro k t _ hl hk
      exact hl.2.ne (((same_pos j k _).mp hk).trans cp)) e
    rw [Nat.add_sub_cancel]
    apply joined.change
    intro k t _
    rw [same_pos j k (cell j c),cp]
    omega

/-- Read all earlier cells and then i down to level a, inclusive. -/
private theorem up_to (l : Layout G P W S {j}) (i : Fin b) (ha : a ≤ l.d i) :
    Segment l (fun k t => pos j k < pos j i ∨ k = i ∧ a ≤ t)
      (l.tip j) (l.stop i a) := by
  have high := part l i ha le_rfl
  by_cases ji : j = i
  · subst i
    apply high.change
    intro k t ht
    rw [initial]
    by_cases hk : k = j
    · subst k
      simp [ht]
    simp [hk]
  have hi : 0 < pos j i := Nat.pos_of_ne_zero (by
    intro hz
    have eq := cell_pos j i
    rw [hz,first] at eq
    exact ji eq)
  have head := span l hi (pos_lt j i).le
  rw [first,prior_cell hi] at head
  have next := l.join (i-1) (by
    rw [sub_add_cancel]
    exact fun hm => ji (mem_singleton.mp hm).symm)
  rw [sub_add_cancel] at next
  have joined := head.link high (by
    intro k t _ hl hr
    exact hl.2.ne ((same_pos j k i).mp hr.1)) next
  apply joined.change
  intro k t ht
  by_cases hk : k = i
  · subst k
    simp [ht]
  simp [hk]

/-- The rearranged cells through i are disjoint from the unchanged
    cells after i. This also handles a single-cell layout. -/
private theorem finish (l : Layout G P W S {j}) (i : Fin b)
    (front : Segment l (fun k _ => pos j k ≤ pos j i) v (l.stop i 0)) :
    Rerouted l i j v := by
  obtain ⟨A,hA,ma⟩ := front
  have sub : A ⊆ W := by
    intro z hz
    obtain ⟨k,t,ht,_,hm⟩ := (ma z).mp hz
    exact l.sub k t ht hm
  rcases eq_or_lt_of_le (show pos j i + 1 ≤ b from pos_lt j i) with last | more
  · have before : j-1 = i := by
      rw [← final_cell j,show b-1 = pos j i by omega,cell_pos]
    have eq : j = i+1 := by rw [← before,sub_add_cancel]
    refine .inl ⟨eq,A,?_,sub,hA⟩
    intro z hz
    obtain ⟨k,t,ht,hm⟩ := l.full z hz
    exact (ma z).mpr ⟨k,t,ht,by have := pos_lt j k; omega,hm⟩
  have ne : j ≠ i+1 := by
    intro eq
    have cp := pos_cell j more
    rw [← cell_succ,cell_pos,← eq,initial] at cp
    omega
  have tail := span l more le_rfl
  rw [← cell_succ,cell_pos,final_cell] at tail
  obtain ⟨B,hB,mb⟩ := tail
  refine .inr ⟨ne,A,B,?_,union_subset sub ?_,?_,hA,hB⟩
  · intro z hz
    obtain ⟨k,t,ht,hm⟩ := l.full z hz
    rcases le_or_gt (pos j k) (pos j i) with hl | hr
    · exact mem_union_left _ ((ma z).mpr ⟨k,t,ht,hl,hm⟩)
    exact mem_union_right _ ((mb z).mpr ⟨k,t,ht,⟨hr,pos_lt j k⟩,hm⟩)
  · intro z hz
    obtain ⟨k,t,ht,_,hm⟩ := (mb z).mp hz
    exact l.sub k t ht hm
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨k,t,ht,hk,hm⟩ := (ma z).mp hz
  obtain ⟨u,a,ha,hu,hn⟩ := (mb z).mp hz'
  have diff : k ≠ u := fun e => hk.not_gt (e.symm ▸ hu.1)
  exact Finset.disjoint_left.mp (l.sep k t ht u a ha (.inl diff)) hm hn

end TurnCell

/-- Reverse everything up to the predecessor of the selected atom.
    Join the exposed tip to that atom and follow i down to level zero. -/
theorem turned (l : Layout G P W S {j}) (i : Fin b) {a : ℕ} (ha : a < l.d i)
    (edge : G.Adj (l.tip j) (l.start i a)) :
    Rerouted l i j (l.stop i (a+1)) := by
  have head := TurnCell.up_to l i (a := a+1) ha
  have tail := TurnCell.part l i (Nat.zero_le a) ha.le
  have route := head.back.link tail (by
    intro k t _ hl hr
    simp only [TurnCell.same_pos j k i] at hl hr
    omega) edge
  apply TurnCell.finish l i
  apply route.change
  intro k t _
  simp only [TurnCell.same_pos j k i]
  omega

/-- Start at the end of level one, traverse that atom backwards, then
    follow the exposed initial segment and use the chord from level two to zero. -/
theorem bypassed (l : Layout G P W S {j}) (i : Fin b) (ha : 2 ≤ l.d i)
    (edge : G.Adj (l.tip j) (l.start i 1)) (chord : G.Adj (l.stop i 2) (l.start i 0)) :
    Rerouted l i j (l.stop i 1) := by
  have one := TurnCell.single l i 1 (by omega)
  have head := TurnCell.up_to l i ha
  have mid := one.back.link head (by
    intro k t _ hl hr
    simp only [TurnCell.same_pos j k i] at hl hr
    omega) edge.symm
  have route := mid.link (TurnCell.single l i 0 (Nat.zero_le _)) (by
    intro k t _ hl hr
    simp only [TurnCell.same_pos j k i] at hl hr
    omega) chord
  apply TurnCell.finish l i
  apply route.change
  intro k t _
  simp only [TurnCell.same_pos j k i]
  omega

end Wow199.Budget.Layout

end

/- ExitDoor -/
section
/- Both frozen runs pass through the same outer leg. Its two ends
   are identified by the first separator and the second door. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]

private theorem first_mask_sub (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) :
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

/-- Both ends of each leg have a neighbour in the active set. If the
    active set avoids the mask and its doors, a leg meeting the mask
    must therefore pass through both doors. -/
private theorem leg_doors {F : SimpleGraph (Option V)} {M B : Finset V}
    {T : Finset (Option V)} {s : V} (l : Loom F (M.image some) T b)
    (sub : F ≤ mask G B s) (away : ∀ y ∈ M, y ≠ s ∧ y ∉ B)
    (hit : ∃ x ∈ B.image some, x ∈ l.P) :
    ∃ d, some s ∈ l.Z d ∧ none ∈ l.Z d := by
  have out : ∀ v ∈ M.image some, v ∉ doors B s := by
    intro v hv bad
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have h : y = s ∨ y ∈ B := by simpa [doors] using bad
    exact h.elim (away y hy).1 (away y hy).2
  obtain ⟨x,hx,hp⟩ := hit
  obtain ⟨d,hd⟩ := l.cover x hp
  have hz : x ∈ l.Z d := hd.resolve_right (by
    rintro ⟨k,hk,rfl⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    exact out _ (l.inward d k lo hi) (mem_insert_of_mem (mem_insert_of_mem hx)))
  have start : l.f d 0 ∉ B.image some := fun h =>
    out _ (l.inward d 1 Nat.zero_lt_one (l.pos d)) ((sub ((l.path d).adj 0 (l.pos d))).2.1 h)
  have finish : l.exit d ∉ B.image some := fun h =>
    out _ (l.fst_sub (d+1)) ((sub (l.enter d)).2.1 h)
  obtain ⟨g,m,hg,eg,em,mem⟩ := index_route (l.leg d)
  have line : Line (mask G B s) g m := ⟨hg.inj,fun k hk => sub (hg.adj k hk)⟩
  rw [← eg] at start
  rw [← em] at finish
  obtain ⟨k,hk,ek⟩ := (mem x).mpr hz
  obtain ⟨i,j,ij,jm,pair,_⟩ := mask_interval line start finish ⟨k,hk,ek.symm ▸ hx⟩
  refine ⟨d,(mem _).mp ?_,(mem _).mp ?_⟩
  · rcases pair with h | h
    · exact ⟨j,jm,h.2⟩
    exact ⟨i,ij.le.trans jm,h.1⟩
  rcases pair with h | h
  · exact ⟨i,ij.le.trans jm,h.1⟩
  exact ⟨j,jm,h.2⟩

variable [Fintype V] {p q : ℕ → V} {w : V} {n r t j : ℕ} {R S Y U : Finset V}
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V}

/-- The outer leg starting at the first separator exits at the second
    door, since the two masked runs share the universal vertex. -/
theorem exit_door (a : Strike G w p q n r t j R S Y U)
    (eq : l.P = base q n) (_ready : Ready l m) (_inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t) (i : Fin b) (hi : l.f i 0 = some (p r)) :
    l.exit i = some (q t) := by
  have away (s : V) (hs : s ∈ insert (q j) (S ∪ U)) (B : Finset V)
      (hb : B ⊆ run p r ∪ run q t) :
      ∀ v ∈ middle p q r t j Y U, v ≠ s ∧ v ∉ B := by
    intro v hv
    exact ⟨fun e => Finset.disjoint_left.mp a.mid_dis hv (e.symm ▸ hs),
      fun h => a.mid_out hv (hb h)⟩
  have xp := core_sub a.guard.first
  have qp := core_sub a.first
  rw [← a.base_eq,← eq] at xp
  rw [← eq] at qp
  have xm := mem_image_of_mem some a.guard.first.last
  have qm := mem_image_of_mem some a.first.last
  have sub : shield G p q r t ≤ mask G (run p r) (p r) :=
    (mask_sub (shelter G p r) (run q t) (q t)).trans (first_mask_sub G p r)
  obtain ⟨d,dx,dn⟩ := leg_doors l sub
    (away _ (mem_insert_of_mem (mem_union_left _ a.guard.first.sep)) _ subset_union_left)
    ⟨_,xm,xp xm⟩
  obtain ⟨e,eu,en⟩ := leg_doors (G := shelter G p r) (B := run q t) (s := q t) l le_rfl
    (away _ (mem_insert_of_mem a.first.sep) _ subset_union_right) ⟨_,qm,qp qm⟩
  have same {x y : Fin b} {z : Option V} (hx : z ∈ l.Z x) (hy : z ∈ l.Z y) : x = y := by
    by_contra ne
    exact Finset.disjoint_left.mp (l.apart _ _ ne) hx hy
  obtain ⟨h,hh⟩ := door
  have ex := (labels h).2.2.trans (congrArg some hh)
  have si := (l.leg i).first
  have su := (l.leg (h-1)).last
  rw [hi] at si
  rw [ex] at su
  have ih := (same si dx).trans ((same dn en).trans (same eu su))
  exact (congrArg l.exit ih).trans ex

end Wow199.Alpha.Road.Strike

end

/- FreeTurn -/
section
/- Expose the vertex just before a pivot. The two cases of the cut are
   retained so the old leg through the second frozen run is traversed
   in the same direction as before. -/
open SimpleGraph Finset
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {H S : Finset V} {l : Loom G H S b} {m : Fin b → ℕ} {i d : Fin b} {s : ℕ}

def Loom.Rotated (l : Loom G H S b) (i d : Fin b) (x : V) : Prop :=
  ∃ u : Layout G l.P (l.P ∪ H) l.seps {d},
    (∀ h, u.stop h 0 = l.exit h) ∧ (∀ h, h ≠ d → u.tip h = l.first h) ∧
    u.Rerouted i d x

theorem Ready.turn_out (r : Ready l m) (hs : s < m i)
    (hit : Hits G (l.f i s) (l.top m d)) : l.Rotated i d (l.f i (s+1)) := by
  obtain ⟨x,p,_,edge,hp⟩ := r.cut_contact (i := i) (a := s) hit (.inl rfl)
  obtain ⟨u,tip,others,ends,ud,stop,start⟩ := p.solo_fit r.valid r.apart
  refine ⟨u,ends,others,?_⟩
  rw [← stop i (s+1) (Nat.zero_lt_succ _) hs]
  apply u.turned i (by rwa [ud])
  rw [tip,start _ _ hs hp]
  exact edge.symm

theorem Ready.chord_out (r : Ready l m) (hs : 2 ≤ m i)
    (chord : G.Adj (l.f i 0) (l.f i 2)) : ∃ d, l.Rotated i d (l.f i 1) := by
  have h1 : 1 < m i := hs
  obtain ⟨d,full⟩ := r.full (Nat.zero_lt_succ 0) h1.le
  obtain ⟨p,free⟩ := l.stay r.valid d
  obtain ⟨u,tip,others,ends,ud,stop,start⟩ := p.solo_fit r.valid r.apart
  refine ⟨d,u,ends,others,?_⟩
  rw [← stop i 1 (by decide) h1.le]
  apply u.bypassed i (by rwa [ud])
  · rw [tip,start _ _ h1 (free i 1)]
    exact (full _ (mem_union_left _ (l.first_mem r.valid d))).symm
  rw [stop i 2 (by decide) hs,start _ _ (by omega : 0 < m i) (free i 0)]
  exact chord.symm

theorem Ready.next_out (r : Ready l m) (pos : 0 < s) (hs : s < m i) :
    ∃ d, l.Rotated i d (l.f i (s+1)) := by
  obtain ⟨d,full⟩ := r.full pos hs.le
  have hv : l.first d ∈ l.top m d := mem_union_left _ (l.first_mem r.valid d)
  exact ⟨d,r.turn_out hs ⟨_,hv,full _ hv⟩⟩

end Wow199.Budget

open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j b k : ℕ} {R S Y U : Finset V}

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

theorem after_turn (a : Strike G w p q n r t j R S Y U)
    (eq : l.P = base q n) {i d : Fin b} (door : l.exit i = some (q t))
    (hz : z ∈ insert (q j) (S ∪ U)) (label : l.exit (d-1) = some z)
    (hv : v ∈ middle p q r t j Y U)
    (turn : l.Rotated i d (some v)) :
    ∃ L H, Opening G p q n r t j Y U v z L H := by
  obtain ⟨u,stop,others,rot⟩ := turn
  rcases rot with ⟨same,P,cover,allow,path⟩ | ⟨ne,A,B,cover,allow,dis,head,tail⟩
  · rw [eq] at cover allow
    rw [stop,door] at path
    obtain ⟨L,H,left,right,ld,hd,dis,full⟩ :=
      a.at_door hv ((core_sub a.first).trans cover) path
    rw [same,add_sub_cancel_right] at label
    have ez := Option.some.inj (label.symm.trans door)
    subst z
    exact ⟨L,H,left,right,ld,hd,dis,by rwa [full],by rwa [full]⟩
  rw [eq] at cover allow
  rw [stop,door] at head
  rw [others _ ne.symm,stop,label] at tail
  obtain ⟨x,hx,he⟩ := mem_image.mp (l.fst_sub (i+1))
  have step := l.enter i
  rw [door] at step
  rw [← he] at tail
  have sub := a.all_in_first cover dis hx hz head.last tail
  obtain ⟨L,H,left,right,ld,hd,lh,full⟩ := a.at_door hv sub head
  have dx : Disjoint (L ∪ (run q t).image some ∪ H) B := full.symm ▸ dis
  obtain ⟨ll,hb⟩ := disjoint_union_left.mp dx
  obtain ⟨lb,qb⟩ := disjoint_union_left.mp ll
  have ed : (K3.plus (shelter G p r)).Adj (some (q t)) (some x) := by
    rw [he]
    exact step.1
  refine ⟨L,H ∪ B,left,right.join (unmask_route tail) hb ed,ld,
    disjoint_union_left.mpr ⟨hd,qb.symm⟩,disjoint_union_right.mpr ⟨lh,lb⟩,?_,?_⟩
  · rwa [← union_assoc,full]
  rwa [← union_assoc,full]

/-- The same test as for an exposed top applies to this rotated head.
    In particular it cannot be a neighbour of the last point of X. -/
theorem turn_miss (a : Strike G w p q n r t j R S Y U)
    (cx : K3.Clique G (run p r))
    (eq : l.P = base q n)
    (labels : ∀ h, f h ∈ insert (q j) (S ∪ U) ∧ f h ≠ p r ∧ l.exit (h-1) = some (f h))
    {i d : Fin b} (door : l.exit i = some (q t))
    (hv : v ∈ middle p q r t j Y U)
    (turn : l.Rotated i d (some v)) : ¬G.Adj (p (r-1)) v := by
  obtain ⟨_,_,o⟩ := a.after_turn eq door (labels d).1 (labels d).2.2 hv turn
  have clear := a.clear_left hv (labels d).1 o
  rw [a.guard.road.loose_all a.guard.first cx] at clear
  exact fun e => clear ⟨_,a.guard.first.last,e.symm⟩

end Wow199.Alpha.Road.Strike

end

/- Recorded -/
section
/- Keep the lengths and the witnesses of charged edges when pruning a
   ribbon. The existential statement of ledger_labeled forgets both.
   The private pruning argument from Ledger is local to this namespace. -/
open SimpleGraph Finset Wow190
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {b : ℕ} {G : SimpleGraph V} {H S : Finset V}

namespace Ribbon.Recorded
variable {i j h : Fin b} {a c : ℕ} {x y : V}

private def Both (r : Ribbon G H S b) (i : Fin b) (a : ℕ) (x : V) : Prop :=
  G.Adj (r.f i a) x ∧ G.Adj (r.f i (a+1)) x

private noncomputable def removed (r : Ribbon G H S b) (j : Fin b) : Finset V := by
  classical
  exact (r.B j).filter fun x => ∃ i a, a < r.m i ∧ Both r i a x

private noncomputable def rest (r : Ribbon G H S b) (j : Fin b) : Finset V :=
  r.B j \ removed r j

private noncomputable def marked (r : Ribbon G H S b) (i : Fin b) : Finset ℕ := by
  classical
  exact (range (r.m i)).filter fun a => ∃ j, ∃ x ∈ r.B j, Both r i a x

omit [DecidableEq V] in
private theorem rem_iff (r : Ribbon G H S b) :
    x ∈ removed r j ↔ x ∈ r.B j ∧ ∃ i a, a < r.m i ∧ Both r i a x := by
  classical
  rw [removed,mem_filter]

omit [DecidableEq V] in
private theorem mark_iff (r : Ribbon G H S b) :
    a ∈ marked r i ↔ a < r.m i ∧ ∃ j, ∃ x ∈ r.B j, Both r i a x := by
  classical
  rw [marked,mem_filter,mem_range]

private theorem rest_sub (r : Ribbon G H S b) (j : Fin b) : rest r j ⊆ r.B j :=
  sdiff_subset

private theorem rest_nonempty (r : Ribbon G H S b) (j : Fin b) : (rest r j).Nonempty := by
  obtain ⟨x,hx,free⟩ := r.survives j
  refine ⟨x,mem_sdiff.mpr ⟨hx,?_⟩⟩
  intro hr
  obtain ⟨i,a,ha,e,f⟩ := ((rem_iff r).mp hr).2
  exact free i a ha e f

private theorem hits_orig (r : Ribbon G H S b) (e : Hits G y (rest r j)) :
    Hits G y (r.B j) := by
  obtain ⟨x,hx,ex⟩ := e
  exact ⟨x,rest_sub r j hx,ex⟩

private theorem full_hits (r : Ribbon G H S b) (h : Full G y (r.B j)) :
    Hits G y (rest r j) := by
  obtain ⟨x,hx⟩ := rest_nonempty r j
  exact ⟨x,hx,h x (rest_sub r j hx)⟩

private theorem rank_le (r : Ribbon G H S b) (hac : a < c) (hc : c ≤ r.m i)
    (e : Hits G (r.f i a) (r.B j)) (f : Hits G (r.f i c) (r.B h)) :
    r.rank i j ≤ r.rank i h := by
  change a+1 ≤ c at hac
  induction c, hac using Nat.le_induction generalizing h with
  | base => exact r.mono i a hc j h e f
  | succ k hk ih =>
    obtain ⟨l,hl⟩ := r.dom i k (by omega) (by omega)
    have mid := hits_orig r (full_hits r hl)
    exact (ih (by omega) mid).trans (r.mono i k hc l h mid f)

/-- A surviving point at the first position rules out its entire original
    class at any later position. -/
private theorem separate (r : Ribbon G H S b) (hac : a < c) (hc : c ≤ r.m i)
    (e : Hits G (r.f i a) (rest r j)) (f : Hits G (r.f i c) (r.B j)) : False := by
  have next : Hits G (r.f i (a+1)) (r.B j) := by
    rcases eq_or_lt_of_le (show a+1 ≤ c from hac) with he | hlt
    · rwa [he]
    obtain ⟨l,hl⟩ := r.dom i (a+1) (by omega) (by omega)
    have hm := hits_orig r (full_hits r hl)
    have h₁ := r.mono i a (by omega) j l (hits_orig r e) hm
    have h₂ := rank_le r hlt hc hm f
    exact (r.ranks i (le_antisymm h₁ h₂)).symm ▸ hm
  obtain ⟨x,hx,ex⟩ := e
  obtain ⟨y,hy,ey⟩ := next
  have hxB := rest_sub r j hx
  have eq := r.shared i a (by omega) j x hxB y hy ex ey
  exact (mem_sdiff.mp hx).2 ((rem_iff r).mpr ⟨hxB,i,a,by omega,ex,eq.symm ▸ ey⟩)

private theorem unique_tag (r : Ribbon G H S b) (ha : a ≤ r.m i) (hc : c ≤ r.m i)
    (hne : a ≠ c) : Disjoint (tags G (rest r) (r.f i a)) (tags G (rest r) (r.f i c)) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  rcases lt_or_gt_of_ne hne with h | h
  · exact separate r h hc (mem_tags.mp hj) (hits_orig r (mem_tags.mp hj'))
  exact separate r h ha (mem_tags.mp hj') (hits_orig r (mem_tags.mp hj))

private theorem no_long_chord (r : Ribbon G H S b) (hac : a + 2 < c)
    (hc : c ≤ r.m i) : ¬ G.Adj (r.f i a) (r.f i c) := by
  intro edge
  obtain ⟨j,hj⟩ := r.dom i (a+1) (by omega) (by omega)
  obtain ⟨l,hl⟩ := r.dom i (c-1) (by omega) (by omega)
  obtain rfl := r.distant i a c hac hc edge j l hj hl
  exact separate r (by omega : a+1 < c-1) (by omega) (full_hits r hj)
    (hits_orig r (full_hits r hl))

private theorem clear_edges (r : Ribbon G H S b) (ha : a+2 ≤ r.m i)
    (edge : G.Adj (r.f i a) (r.f i (a+2))) : a ∉ marked r i ∧ a+1 ∉ marked r i := by
  have mid (j : Fin b) (hj : Hits G (r.f i (a+1)) (r.B j)) :
      Hits G (r.f i (a+1)) (rest r j) := by
    obtain ⟨l,hl⟩ := r.dom i (a+1) (by omega) (by omega)
    have hm := full_hits r hl
    have he := r.near i a ha edge j l hj (hits_orig r hm)
    exact he.symm ▸ hm
  constructor
  · intro h
    obtain ⟨hlt,j,x,hx,ex,ex'⟩ := (mark_iff r).mp h
    obtain ⟨y,hy,ey⟩ := mid j ⟨x,hx,ex'⟩
    obtain rfl := r.shared i a hlt j x hx y (rest_sub r j hy) ex ey
    exact (mem_sdiff.mp hy).2 ((rem_iff r).mpr ⟨hx,i,a,hlt,ex,ex'⟩)
  intro h
  obtain ⟨hlt,j,x,hx,ex,ex'⟩ := (mark_iff r).mp h
  exact separate r (Nat.lt_succ_self (a+1)) ha (mid j ⟨x,hx,ex⟩) ⟨x,hx,ex'⟩

private theorem strip (r : Ribbon G H S b) (i : Fin b) :
    Strip G H (rest r) (r.f i) (r.m i) (marked r i) := by
  refine ⟨r.path i,r.outside i,r.within i,
    fun a ha j hx => r.avoids i a ha j (rest_sub r j hx),
    fun _ ha _ hc hne => unique_tag r ha hc hne,
    fun _ _ h hc => no_long_chord r h hc,?_,
    fun _ h => mem_range.mpr ((mark_iff r).mp h).1,fun _ ha h => clear_edges r ha h⟩
  intro a ha edge
  apply card_le_one.mpr
  intro j hj l hl
  exact r.near i a ha edge j l (hits_orig r (mem_tags.mp hj)) (hits_orig r (mem_tags.mp hl))

omit [DecidableEq V] in
/-- Two deletions witnessed by the same edge have equal class and vertex.
    The first assertion uses both orders of the contacts on that edge. -/
private theorem witness_unique (r : Ribbon G H S b) (ha : a < r.m i)
    (hx : x ∈ r.B j) (hy : y ∈ r.B h) (he : Both r i a x) (hf : Both r i a y) :
    j = h ∧ x = y := by
  have h₁ := r.mono i a ha j h ⟨x,hx,he.1⟩ ⟨y,hy,hf.2⟩
  have h₂ := r.mono i a ha h j ⟨y,hy,hf.1⟩ ⟨x,hx,he.2⟩
  obtain rfl := r.ranks i (le_antisymm h₁ h₂)
  exact ⟨rfl,r.shared i a ha j x hx y hy he.1 hf.2⟩

omit [DecidableEq V] in
private theorem account (r : Ribbon G H S b) :
    (∑ j, (removed r j).card) ≤ ∑ i, (marked r i).card := by
  classical
  let P : Finset (Σ _ : Fin b, V) := univ.sigma (removed r)
  let E : Finset (Σ _ : Fin b, ℕ) := univ.sigma (marked r)
  have pick (u : ↥P) : ∃ z : ↥E, u.val.2 ∈ r.B u.val.1 ∧ Both r z.val.1 z.val.2 u.val.2 := by
    obtain ⟨hx,i,a,ha,he⟩ := (rem_iff r).mp (mem_sigma.mp u.property).2
    exact ⟨⟨⟨i,a⟩,mem_sigma.mpr ⟨mem_univ _,
      (mark_iff r).mpr ⟨ha,u.val.1,u.val.2,hx,he⟩⟩⟩,hx,he⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro u v e
    have hu := hf u
    have hv := hf v
    rw [← e] at hv
    have ha := ((mark_iff r).mp (mem_sigma.mp (f u).property).2).1
    obtain ⟨h₁,h₂⟩ := witness_unique r ha hu.1 hv.1 hu.2 hv.2
    exact Subtype.ext (Sigma.ext h₁ (heq_of_eq h₂))
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,P,E,card_sigma] using bound

private theorem ledger (r : Ribbon G H S b) :
    ∃ book : Ledger G H S b, book.f = r.f ∧ book.m = r.m ∧
      (∀ i, book.C i ⊆ r.B i) ∧
      ∀ i a, a ∈ book.D i → ∃ j, ∃ x ∈ r.B j,
        G.Adj (r.f i a) x ∧ G.Adj (r.f i (a+1)) x := by
  have apart {i j : Fin b} (hne : i ≠ j) {A B : Finset V}
      (ha : A ⊆ r.B i) (hb : B ⊆ r.B j) : Apart G A B := by
    have h := r.classes.2.2 _ _ hne
    exact ⟨h.1.mono ha hb,fun _ hx _ hy => h.2 _ (ha hx) _ (hb hy)⟩
  have hc : Classes G H (rest r) :=
    ⟨fun j => (rest_sub r j).trans (r.classes.1 j),rest_nonempty r,
      fun i j h => apart h (rest_sub r i) (rest_sub r j)⟩
  have witness : ∀ i a, a ∈ marked r i → ∃ j, ∃ x ∈ r.B j,
      G.Adj (r.f i a) x ∧ G.Adj (r.f i (a+1)) x :=
    fun _ _ ha => ((mark_iff r).mp ha).2
  refine ⟨⟨rest r,r.f,r.m,marked r,removed r,hc,strip r,r.real,r.inj,?_,
    fun i j h => apart h (rest_sub r i) (fun _ hv => ((rem_iff r).mp hv).1),account r⟩,
    rfl,rfl,rest_sub r,witness⟩
  intro v hv
  rcases r.cover v hv with ⟨j,hj⟩ | h
  · left
    refine ⟨j,?_⟩
    by_cases hr : v ∈ removed r j
    · exact mem_union_right _ hr
    exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hr⟩)
  exact .inr h

end Ribbon.Recorded

namespace Ready

variable [NeZero b] {l : Loom G H S b} {m : Fin b → ℕ}

/-- The top classes and the strip labels already determine the lengths.
    A longer strip would enter its own top. A shorter strip would leave
    a positive position outside every top and every strip. -/
theorem recorded_lengths (d : Ready l m) {r : Ribbon G H S b}
    (rf : r.f = l.f) (rB : r.B = l.top m) : r.m = m := by
  have upper (i : Fin b) : r.m i ≤ m i := by
    by_contra! h
    have avoid := r.avoids i (m i+1) h i
    rw [rf,rB] at avoid
    exact avoid (d.member i)
  funext i
  apply le_antisymm (upper i)
  by_contra! h
  have pos : 0 < m i := by omega
  have bound := (d.valid i).le
  rcases r.cover _ (l.inward i _ pos bound) with ⟨j,hj⟩ | ⟨j,a,ha,he⟩
  · rw [rB] at hj
    exact l.away (i := i) le_rfl d.valid j hj
  rw [rf] at he
  obtain ⟨lo,hi⟩ := mem_Icc.mp ha
  have limit := hi.trans ((upper j).trans (d.valid j).le)
  by_cases eq : j = i
  · subst j
    have same := (l.path i).inj limit bound he
    omega
  exact l.diff j a lo limit i (m i) pos bound eq he

/-- The two endpoints of each charged edge hit a common vertex
    in one of the original top classes. -/
theorem recorded_both (d : Ready l m) (minimal : Shortest l m) :
    ∃ book : Ledger G H S b, book.f = l.f ∧ book.m = m ∧
      (∀ i, book.C i ⊆ l.top m i) ∧
      ∀ i a, a ∈ book.D i → ∃ j, ∃ x ∈ l.top m j,
        G.Adj (l.f i a) x ∧ G.Adj (l.f i (a+1)) x := by
  obtain ⟨r,rf,rB⟩ := d.ribbon_labeled minimal
  obtain ⟨book,bf,bm,sub,both⟩ := Ribbon.Recorded.ledger r
  rw [rB] at sub
  rw [rf,rB] at both
  exact ⟨book,bf.trans rf,bm.trans (d.recorded_lengths rf rB),sub,both⟩

/-- Retain the initial endpoint contact of every charged edge. -/
theorem recorded (d : Ready l m) (minimal : Shortest l m) :
    ∃ book : Ledger G H S b, book.f = l.f ∧ book.m = m ∧
      (∀ i, book.C i ⊆ l.top m i) ∧
      ∀ i a, a ∈ book.D i → ∃ j, Hits G (l.f i a) (l.top m j) := by
  obtain ⟨book,bf,bm,sub,both⟩ := d.recorded_both minimal
  refine ⟨book,bf,bm,sub,?_⟩
  intro i a ha
  obtain ⟨j,x,hx,e,_⟩ := both i a ha
  exact ⟨j,x,hx,e⟩

end Ready
end Wow199.Budget

end

/- StrictLedger -/
section
/- Reserve an extra payment at a specified real root. A root carrying
   no positive strip only needs to cover its direct demand. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Budget.Ledger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S : Finset V}
    {b k bonus : ℕ} {x f : V}

/-- An arbitrary row budget suffices if it covers the direct contacts
    and the cost of every positive strip starting on that row. -/
theorem marked_row_pay (l : Ledger G H S b) (M : Finset (Fin b))
    (hm : ∀ j, k ≤ (piecesAt G (l.C j) (S ∪ (H \ l.C j))).card +
      if j ∈ M then 1 else 0)
    (hx : x ∈ S) (skip : ∀ i, l.f i 0 ≠ x) (pay : V → ℕ)
    (base : ∀ z ∈ S.erase x, demand G l.C z ≤ pay z)
    (strip : ∀ i, 0 < l.m i → demand G l.C (l.f i 0) + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) ≤ pay (l.f i 0)) :
    k * b ≤ (∑ z ∈ S.erase x, pay z) + demand G l.C x + M.card := by
  let I := univ.filter (fun i => 0 < l.m i)
  let root := fun i => l.f i 0
  let B := fun z => pay z - demand G l.C z
  have sub : I.image root ⊆ S.erase x := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨skip i,l.real i (mem_filter.mp hi).2⟩
  have costs : (∑ i, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a))) ≤
      ∑ z ∈ S.erase x, B z := by
    calc
      _ = ∑ i ∈ I, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) := by
        symm
        apply sum_subset (filter_subset ..)
        intro i hi ho
        have hm : l.m i = 0 := Nat.eq_zero_of_not_pos (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
        have hd : l.D i = ∅ := by
          have := (l.strips i).slots
          rwa [hm,range_zero,subset_empty] at this
        simp [hd,hm]
      _ ≤ ∑ i ∈ I, B (root i) := by
        apply sum_le_sum
        intro i hi
        have := strip i (mem_filter.mp hi).2
        dsimp only [B,root]
        omega
      _ = ∑ z ∈ I.image root, B z := (sum_image l.inj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset sub
  have total : (∑ z ∈ S.erase x, demand G l.C z) + (∑ z ∈ S.erase x, B z) =
      ∑ z ∈ S.erase x, pay z := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun z hz => Nat.add_sub_of_le (base z hz))
  have h := l.marked_sum M hm
  rw [← add_sum_erase _ _ hx] at h
  omega

/-- A distinguished row reserves the bonus once, independently of
    whether it is used by a positive strip. -/
theorem marked_row_bonus (l : Ledger G H S b) (M : Finset (Fin b))
    (hm : ∀ j, k ≤ (piecesAt G (l.C j) (S ∪ (H \ l.C j))).card +
      if j ∈ M then 1 else 0)
    (hs : Disjoint S H) (hx : x ∈ S) (skip : ∀ i, l.f i 0 ≠ x)
    (hf : f ∈ S.erase x) (pay : V → ℕ) (hpay : ∀ z ∈ S, capacity G z H ≤ pay z)
    (hbase : demand G l.C f + bonus ≤ pay f)
    (hstrip : ∀ i, l.f i 0 = f → demand G l.C f + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) + bonus ≤ pay f) :
    k * b + bonus ≤ (∑ z ∈ S.erase x, pay z) + demand G l.C x + M.card := by
  let bill := fun z => if z = f then pay f - bonus else pay z
  have base : ∀ z ∈ S.erase x, demand G l.C z ≤ bill z := by
    intro z hz
    by_cases eq : z = f
    · subst z
      simp only [bill,ite_eq_left rfl]
      omega
    rw [show bill z = pay z from ite_eq_right eq]
    have hz' := mem_of_mem_erase hz
    exact (l.classes.leaves (Finset.disjoint_left.mp hs hz')).trans (hpay z hz')
  have strip : ∀ i, 0 < l.m i → demand G l.C (l.f i 0) + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) ≤ bill (l.f i 0) := by
    intro i hi
    by_cases eq : l.f i 0 = f
    · have := hstrip i eq
      rw [eq,show bill f = pay f - bonus from ite_eq_left rfl]
      omega
    rw [show bill (l.f i 0) = pay (l.f i 0) from ite_eq_right eq]
    exact ((l.strips i).pay l.classes).trans (hpay _ (l.real i hi))
  have reserve : (∑ z ∈ S.erase x, bill z) + bonus = ∑ z ∈ S.erase x, pay z := by
    have other : (∑ z ∈ (S.erase x).erase f, bill z) =
        ∑ z ∈ (S.erase x).erase f, pay z :=
      sum_congr rfl (fun _ hz => ite_eq_right (mem_erase.mp hz).1)
    rw [← add_sum_erase _ bill hf,← add_sum_erase _ pay hf,other,
      show bill f = pay f - bonus from ite_eq_left rfl]
    omega
  have := l.marked_row_pay M hm hx skip bill base strip
  omega

end Wow199.Budget.Ledger

namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {X Q S Y R U Z I : Finset V} {c f u y : V} {k b : ℕ}

omit [Fintype V] in
theorem twin_demand {L : Fin b → Finset (Option V)} {C : Fin b → Finset V} {z : V}
    (hz : z ∉ X ∪ Q) (zxq : Disjoint Z (X ∪ Q)) (sub : ∀ i, C i ⊆ Z)
    (eq : ∀ i, (C i).image some = L i) :
    Budget.demand (mask (armGraph G X f) Q u) L (some z) = (Budget.tags G C z).card := by
  apply congrArg Finset.card
  ext i
  rw [Budget.mem_tags,Budget.mem_tags,← eq i]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have edge : (armGraph G X f).Adj z v := e.1
    exact ⟨v,hv,edge.1⟩
  rintro ⟨v,hv,e⟩
  exact ⟨some v,mem_image_of_mem _ hv,twin_edge hz (Finset.disjoint_left.mp zxq (sub i hv)) e⟩

/-- Count a bonus in the budget of the first distinguished
    root. The skipped root and the exceptional contact keep their
    original direct charges. -/
theorem strict_ledger (d : Sides G R S Y I) (hs : CutBound G k)
    (zy : Z ⊆ Y) (jz : Disjoint (insert y (S ∪ U)) Z)
    (jxq : Disjoint (insert y (S ∪ U)) (X ∪ Q)) (zxq : Disjoint Z (X ∪ Q))
    (cover : ∀ v ∈ Y, v ∈ insert y (S ∪ U) ∨ v ∈ X ∨ v ∈ Q ∨ v ∈ Z)
    (hu : u ∈ insert y (S ∪ U))
    (l : Budget.Ledger (mask (armGraph G X f) Q u) (Z.image some)
      ((insert y (S ∪ U)).image some) b)
    (hb : (S ∪ U).card = b) (skip : ∀ i, l.f i 0 ≠ some u)
    (C : Fin b → Finset V) (eq : ∀ i, (C i).image some = l.C i)
    (miss : ∀ i, ∀ x ∈ X, ¬Hits G x (C i))
    (sole : ∀ i, ∀ x ∈ Q, Hits G x (C i) → x = c)
    (hf : f ∈ S) (hfu : f ≠ u) {bonus : ℕ} (pay : V → ℕ)
    (hpay : ∀ z ∈ insert y (S ∪ U), capacity (mask (armGraph G X f) Q u)
      (some z) (Z.image some) ≤ pay z)
    (hbase : Budget.demand (mask (armGraph G X f) Q u) l.C (some f) + bonus ≤ pay f)
    (hstrip : ∀ i, l.f i 0 = some f →
      Budget.demand (mask (armGraph G X f) Q u) l.C (some f) + (l.D i).card +
      (∑ a ∈ Icc 1 (l.m i), Budget.demand (mask (armGraph G X f) Q u) l.C (l.f i a)) +
      bonus ≤ pay f) :
    Budget.Classes G Z C ∧
      k * (S ∪ U).card + bonus ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, pay z) +
        (Budget.tags G C u).card + (Budget.tags G C c).card := by
  let J := insert y (S ∪ U)
  let D := mask (armGraph G X f) Q u
  have cl := twin_classes l.classes zxq C eq
  refine ⟨cl,?_⟩
  have sj : S ⊆ J := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have hm (i : Fin b) : k ≤ (piecesAt D (l.C i)
      (J.image some ∪ (Z.image some \ l.C i))).card +
      if i ∈ Budget.tags G C c then 1 else 0 := by
    rw [← eq i]
    exact twin_boundary d hs sj zy zxq cover (cl.1 i) (cl.2.1 i) (miss i) (sole i) _
      (fun h => by rw [ite_eq_left (show i ∈ Budget.tags G C c from Budget.mem_tags.mpr h)])
  let P : Option V → ℕ := fun z => z.elim 0 pay
  have cap : ∀ z ∈ J.image some, capacity D z (Z.image some) ≤ P z := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact hpay v hv
  have root : some f ∈ (J.image some).erase (some u) :=
    mem_erase.mpr ⟨fun he => hfu (Option.some.inj he),mem_image_of_mem _ (sj hf)⟩
  have lower := l.marked_row_bonus (Budget.tags G C c) hm
    ((disjoint_image (Option.some_injective V)).mpr jz) (mem_image_of_mem _ hu) skip
    root P cap hbase hstrip
  have erase : (J.image some).erase (some u) = (J.erase u).image some := by
    ext x
    cases x <;> simp [and_comm]
  have direct : Budget.demand D l.C (some u) = (Budget.tags G C u).card :=
    twin_demand (Finset.disjoint_left.mp jxq hu) zxq cl.1 eq
  rw [erase,sum_image (Option.some_injective V).injOn,direct] at lower
  rw [hb]
  exact lower

end Wow199.Alpha.Road

end

/- FreePay -/
section
/- At f it suffices either to keep the strip in the non-neighbours
   of c₀, or to pay one extra slot. At all positions except 1 a
   turn is available. At position 1 the two tests are precisely the
   two possible obstructions to adding slot 0. -/
open SimpleGraph Finset
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b m t : ℕ}
  {H W : Finset V} {C : Fin b → Finset V} {f : ℕ → V} {D : Finset ℕ}

theorem Strip.first_bonus (h : Strip G H C f m D) (cl : Classes G H C)
    (sub : W ⊆ H) (trim : Classes G W C)
    (ordinary : capacity G (f 0) H ≤ t) (extra : capacity G (f 0) W + 1 ≤ t)
    (later : ∀ s, 0 < s → s < m → f (s+1) ∈ W)
    (mark : 0 ∈ D → f 1 ∈ W)
    (chord : 2 ≤ m → G.Adj (f 0) (f 2) → f 1 ∈ W) :
    demand G C (f 0) + D.card + (∑ a ∈ Icc 1 m, demand G C (f a)) + 1 ≤ t := by
  by_cases clean : ∀ a, 0 < a → a ≤ m → f a ∈ W
  · have g : Strip G W C f m D :=
      { h with outside := fun ha => h.outside (sub ha), within := clean }
    exact (Nat.add_le_add_right (g.pay trim) 1).trans extra
  push Not at clean
  obtain ⟨a,ha,le,miss⟩ := clean
  have one : a = 1 := by
    cases a with
    | zero => omega
    | succ s =>
      by_contra ne
      exact miss (later s (by omega) le)
  subst a
  have no : 0 ∉ D := mt mark miss
  have g : Strip G H C f m (insert 0 D) := by
    refine { h with slots := insert_subset (mem_range.mpr le) h.slots, cost := ?_ }
    intro s hs e
    have pos : s ≠ 0 := by
      rintro rfl
      exact miss (chord hs e)
    have cost := h.cost s hs e
    exact ⟨fun x => (mem_insert.mp x).elim pos cost.1,
      fun x => (mem_insert.mp x).elim (Nat.succ_ne_zero _) cost.2⟩
  have more := (g.pay cl).trans ordinary
  rw [card_insert_of_notMem no] at more
  omega

end Wow199.Budget

open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j b k : ℕ} {R S Y U : Finset V}

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

open scoped Classical

/-- The discounted area is the part of Z on which c₀ is a free leaf. -/
noncomputable def cleanArea (G : SimpleGraph V) (c₀ : V) (Z : Finset V) :=
  Z.filter fun v => ¬G.Adj c₀ v

omit [Fintype V] in
theorem leaf_capacity {X Q Z : Finset V} {c₀ s u : V}
    (hs : s ∉ X ∪ Q) (zxq : Disjoint Z (X ∪ Q)) (hc : c₀ ∈ X) (edge : G.Adj s c₀) :
    capacity (mask (armGraph G X s) Q u) (some s) ((cleanArea G c₀ Z).image some) + 1 ≤
      capacity G s (insert c₀ Z) := by
  have sub : cleanArea G c₀ Z ⊆ Z := filter_subset _ _
  have ap : Apart G (cleanArea G c₀ Z) {c₀} := by
    refine ⟨disjoint_singleton_right.mpr
      (fun h => Finset.disjoint_left.mp zxq (sub h) (mem_union_left _ hc)),?_⟩
    intro v hv x hx e
    rw [mem_singleton.mp hx] at e
    exact (mem_filter.mp hv).2 e.symm
  have hit : Hits G s {c₀} := ⟨_,mem_singleton_self _,edge⟩
  exact (Nat.add_le_add (twin_capacity hs (zxq.mono_left sub)) (capacity_positive hit)).trans
    ((ExtraRoots.apart_capacity ap s).trans
      (capacity_mono (union_subset (sub.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self ..)))))

theorem clean_class (a : Strike G w p q n r t j R S Y U)
    (cx : K3.Clique G (run p r))
    (eq : l.P = base q n) (ready : Ready l m)
    (labels : ∀ h, f h ∈ insert (q j) (S ∪ U) ∧ f h ≠ p r ∧ l.exit (h-1) = some (f h))
    (door : ∃ h, f h = q t)
    {d : Fin b} {x : Option V} (top : x ∈ l.top m d) :
    x ∈ (cleanArea G (p (r-1)) (middle p q r t j Y U)).image some := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (ready.classes.1 d top)
  obtain ⟨_,_,o⟩ := a.rep_open eq ready labels door hv top
  have clear := a.clear_left hv (labels d).1 o
  rw [a.guard.road.loose_all a.guard.first cx] at clear
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,fun h => clear ⟨_,a.guard.first.last,h.symm⟩⟩)

theorem clean_pay (a : Strike G w p q n r t j R S Y U)
    (cx : K3.Clique G (run p r))
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (book : Ledger (shield G p q r t) ((middle p q r t j Y U).image some)
      ((insert (q j) (S ∪ U)).image some) b)
    (bf : book.f = l.f) (bm : book.m = m)
    (sub : ∀ d, book.C d ⊆ l.top m d)
    (marks : ∀ i a, a ∈ book.D i → ∃ j, Hits (shield G p q r t) (l.f i a) (l.top m j)) :
    let val := capacity G (p r) (insert (p (r-1)) (middle p q r t j Y U))
    demand (shield G p q r t) book.C (some (p r)) + 1 ≤ val ∧
    ∀ i, book.f i 0 = some (p r) →
      demand (shield G p q r t) book.C (some (p r)) + (book.D i).card +
      (∑ s ∈ Icc 1 (book.m i), demand (shield G p q r t) book.C (book.f i s)) + 1 ≤ val := by
  intro val
  let Z := middle p q r t j Y U
  let W := cleanArea G (p (r-1)) Z
  let D := shield G p q r t
  have subW : W ⊆ Z := filter_subset _ _
  have wh := image_subset_image (f := some) subW
  have zxq : Disjoint Z (run p r ∪ run q t) := Finset.disjoint_left.mpr fun _ hv => a.mid_out hv
  have hs : p r ∈ insert (q j) (S ∪ U) := mem_insert_of_mem (mem_union_left _ a.guard.first.sep)
  have fxq := Finset.disjoint_left.mp a.root_disjoint hs
  have edge : G.Adj (p r) (p (r-1)) := by
    have pos := a.guard.first.pos
    have le := a.guard.first.le
    simpa only [Nat.sub_add_cancel pos] using (a.guard.road.path.adj (r-1) (by omega)).symm
  have extra : capacity D (some (p r)) (W.image some) + 1 ≤ val :=
    leaf_capacity fxq zxq a.guard.first.last edge
  have ordinary : capacity D (some (p r)) (Z.image some) ≤ val :=
    (twin_capacity fxq zxq).trans (capacity_mono (subset_insert _ _))
  have cl : Budget.Classes D (W.image some) book.C := by
    refine ⟨?_,book.classes.2⟩
    intro d x hx
    exact a.clean_class cx eq ready labels door (sub d hx)
  constructor
  · have out : some (p r) ∉ W.image some := by
      intro h
      have hz : p r ∈ Z := by simpa using wh h
      exact Finset.disjoint_left.mp a.mid_dis hz hs
    exact (Nat.add_le_add_right (cl.leaves out) 1).trans extra
  intro i hi
  rw [bf] at hi
  have exit := a.exit_door eq ready inj labels door i hi
  have swept {s : ℕ} (pos : 0 < s) (le : s ≤ m i)
      (rot : ∃ d, l.Rotated i d (l.f i s)) : l.f i s ∈ W.image some := by
    obtain ⟨d,turn⟩ := rot
    obtain ⟨v,hv,he⟩ := mem_image.mp (l.inward i s pos (le.trans (ready.valid i).le))
    rw [← he] at turn ⊢
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,a.turn_miss cx eq labels exit hv turn⟩)
  have strip := book.strips i
  rw [bf,bm] at strip
  rw [bf,bm,← hi]
  rw [← hi] at ordinary extra
  refine strip.first_bonus book.classes wh cl ordinary extra ?_ ?_ ?_
  · intro s h ha
    exact swept (Nat.zero_lt_succ _) ha (ready.next_out h ha)
  · intro mark
    have pos := mem_range.mp (strip.slots mark)
    obtain ⟨d,hit⟩ := marks i 0 mark
    exact swept (by decide) pos ⟨d,ready.turn_out pos hit⟩
  intro le e
  exact swept (by decide) (by omega) (ready.chord_out le e)

end Wow199.Alpha.Road.Strike

end
