import PrescribedPaths.BudgetStage

/- Layout -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {P W S : Finset V} {F : Finset (Fin b)} {i j h : Fin b} {a c : ℕ}

/-- Each cell is traversed from high indices to low ones. At the
    end of a cell stands an outside path. Incoming attachments at
    the cells in F need not be present. -/
structure Layout (G : SimpleGraph V) (P W S : Finset V) (F : Finset (Fin b)) where
  d : Fin b → ℕ
  atom : Fin b → ℕ → Finset V
  start : Fin b → ℕ → V
  stop : Fin b → ℕ → V
  route : ∀ i a, a ≤ d i → Six.Route G (atom i a) (start i a) (stop i a)
  sep : ∀ i a, a ≤ d i → ∀ j c, c ≤ d j → (i ≠ j ∨ a ≠ c) →
    Disjoint (atom i a) (atom j c)
  full : ∀ v ∈ P, ∃ i a, a ≤ d i ∧ v ∈ atom i a
  sub : ∀ i a, a ≤ d i → atom i a ⊆ W
  edge : ∀ i a, a < d i → G.Adj (stop i (a+1)) (start i a)
  join : ∀ i, i+1 ∉ F → G.Adj (stop i 0) (start (i+1) (d (i+1)))
  ends : ∀ i, stop i 0 ∈ S
  blocked : ∀ T, P ⊆ T → T ⊆ W → ∀ x ∈ S, ∀ y ∈ S, Six.Route G T x y → False

def Layout.tip (l : Layout G P W S F) (i : Fin b) : V := l.start i (l.d i)

def rankAt (i j : Fin b) : ℕ := (j - (i+1)).val

theorem rankAt_inj (i : Fin b) : Function.Injective (rankAt i) := by
  intro j h e
  have eq : j - (i+1) = h - (i+1) := Fin.ext e
  exact sub_left_inj.mp eq

end Wow199.Budget

end

/- LayoutCut -/
section
/- An atom is never cut internally. A selection of atoms is described by
   a predicate on cell and position. Disjoint selections give disjoint
   paths, so a splice only needs its two end vertices and the joining edge.
   Cells are read clockwise, and positions within a cell decrease. -/

open SimpleGraph Finset
namespace Wow199.Budget.Layout
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {P W S : Finset V} {F : Finset (Fin b)} {i j h : Fin b} {a c : ℕ}
  {l : Layout G P W S F} {x y u v : V} {D E : Fin b → ℕ → Prop}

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

private theorem Segment.forbid (s : Segment l D x y) (hx : x ∈ S) (hy : y ∈ S)
    (all : ∀ k t, t ≤ l.d k → D k t) : False := by
  obtain ⟨T,ht,hm⟩ := s
  refine l.blocked T ?_ ?_ x hx y hy ht
  · intro z hz
    obtain ⟨k,t,ht,hz'⟩ := l.full _ hz
    exact (hm z).mpr ⟨k,t,ht,all _ _ ht,hz'⟩
  intro z hz
  obtain ⟨k,t,ht,_,hz'⟩ := (hm z).mp hz
  exact l.sub _ _ ht hz'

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
    exact (l.single i a hc).change (fun _ _ _ => by simp only [le_antisymm_iff]; omega)
  | succ c h ih =>
    have m := (l.single i (c+1) hc).link (ih (by omega))
      (fun _ _ _ h₁ h₂ => by omega) (l.edge i c hc)
    exact m.change (fun _ _ _ => by omega)

private theorem whole (l : Layout G P W S F) (i : Fin b) :
    Segment l (fun k _ => k = i) (l.tip i) (l.stop i 0) := by
  apply (l.part i (Nat.zero_le _) le_rfl).change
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

private theorem final (o : Fin b) (hb : 2 ≤ b) : pos (o+1) o = b-1 := by
  rw [pos,show o - (o+1) = -(1 : Fin b) by abel]
  have h : (1 : Fin b).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < b)
  rw [Fin.val_neg,h]
  simp [show b ≠ 1 by omega]

private def Retain (l : Layout G P W S F) (D : Fin b → ℕ → Prop) : Prop :=
  ∀ i, Segment l (fun k t => k = i ∧ D k t) (l.tip i) (l.stop i 0)

private theorem retain_all (l : Layout G P W S F) : Retain l (fun _ _ => True) :=
  fun i => (l.whole i).change (fun _ _ _ => by simp)

/-- Consecutive complete cells with their original joins. Cell offsets range
    from a inclusive to c exclusive, with no missing entering edge inside. -/
private theorem span (l : Layout G P W S F) (o : Fin b) (keep : Retain l D)
    (hac : a < c) (hc : c ≤ b)
    (ok : ∀ k ∈ F, a < pos o k → pos o k < c → False) :
    Segment l (fun k t => a ≤ pos o k ∧ pos o k < c ∧ D k t)
      (l.tip (cell o a)) (l.stop (cell o (c-1)) 0) := by
  change a+1 ≤ c at hac
  induction c, hac using Nat.le_induction with
  | base =>
    rw [Nat.add_sub_cancel]
    apply (keep (cell o a)).change
    intro k t _
    have eq : k = cell o a ↔ pos o k = a := by
      constructor
      · rintro rfl
        exact pos_cell _ (by omega)
      intro e
      rw [← e,cell_pos]
    rw [eq]
    by_cases hd : D k t
    · simp only [hd,and_true]
      omega
    simp [hd]
  | succ c h ih =>
    have left := ih (by omega) (fun k hk hl hr => ok k hk hl (by omega))
    have ne : cell o c ∉ F := by
      intro hmem
      exact ok _ hmem (by rw [pos_cell _ hc]; omega) (by rw [pos_cell _ hc]; omega)
    have e : G.Adj (l.stop (cell o (c-1)) 0) (l.tip (cell o c)) := by
      have eq : cell o (c-1)+1 = cell o c := by
        rw [cell_succ,Nat.sub_add_cancel (by omega : 1 ≤ c)]
      have edge := l.join (cell o (c-1)) (by rwa [eq])
      rw [eq] at edge
      exact edge
    have eq (k) : k = cell o c ↔ pos o k = c := by
      constructor
      · rintro rfl
        exact pos_cell _ hc
      intro h'
      rw [← h',cell_pos]
    have joined := left.link (keep (cell o c)) (fun k _ _ h₁ h₂ =>
      h₁.2.1.ne ((eq k).mp h₂.1)) e
    rw [Nat.add_sub_cancel]
    apply joined.change
    intro k t _
    rw [eq]
    by_cases hd : D k t
    · simp only [hd,and_true]
      omega
    simp [hd]

theorem one (l : Layout G P W S {j}) (hb : 2 ≤ b) (hj : l.tip j ∈ S) : False := by
  have path := l.span j l.retain_all (by omega : 0 < b) le_rfl (by
    intro k hk ht _
    obtain rfl := mem_singleton.mp hk
    rw [initial] at ht
    omega)
  rw [first] at path
  exact path.forbid hj (l.ends _) (fun k _ _ => ⟨Nat.zero_le _,pos_lt _ k,trivial⟩)

private theorem prior_cell {o k : Fin b} (h : 0 < pos o k) :
    cell o (pos o k - 1) = k - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [cell_succ,Nat.sub_add_cancel h,cell_pos]

private theorem final_cell (o : Fin b) : cell o (b-1) = o - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [cell_succ,Nat.sub_add_cancel (NeZero.pos b),cell]
  have zero : Fin.ofNat b b = 0 := by ext; simp
  rw [zero,add_zero]

theorem one_route (l : Layout G P W S {j}) :
    ∃ T, P ⊆ T ∧ T ⊆ W ∧ Six.Route G T (l.tip j) (l.stop (j-1) 0) := by
  have path := l.span j l.retain_all (NeZero.pos _) le_rfl (by
    intro k hk ht _
    obtain rfl := mem_singleton.mp hk
    rw [initial] at ht
    omega)
  rw [first,final_cell] at path
  obtain ⟨T,ht,he⟩ := path
  refine ⟨T,?_,?_,ht⟩
  · intro z hz
    obtain ⟨i,a,ha,hz⟩ := l.full z hz
    exact (he z).mpr ⟨i,a,ha,⟨Nat.zero_le _,pos_lt _ _,trivial⟩,hz⟩
  intro z hz
  obtain ⟨i,a,ha,_,hz⟩ := (he z).mp hz
  exact l.sub i a ha hz

private theorem split_labeled (l : Layout G P W S {j,h}) (ne : j ≠ h)
    (keep : Retain l D) :
    Segment l (fun k w => pos j k < pos j h ∧ D k w) (l.tip j) (l.stop (h-1) 0) ∧
      Segment l (fun k w => pos j h ≤ pos j k ∧ D k w) (l.tip h) (l.stop (j-1) 0) := by
  have hpos : 0 < pos j h := Nat.pos_of_ne_zero (by
    intro e
    have hh := cell_pos j h
    rw [e,first] at hh
    exact ne hh)
  have hlt := pos_lt j h
  have left := l.span j keep hpos hlt.le (by
    intro k hk hl hr
    rcases mem_insert.mp hk with rfl | hk
    · rw [initial] at hl
      omega
    obtain rfl := mem_singleton.mp hk
    omega)
  have right := l.span j keep hlt le_rfl (by
    intro k hk hl _
    rcases mem_insert.mp hk with rfl | hk
    · rw [initial] at hl
      omega
    obtain rfl := mem_singleton.mp hk
    omega)
  rw [first] at left
  rw [cell_pos] at right
  rw [prior_cell hpos] at left
  rw [final_cell] at right
  exact ⟨left.change (fun _ _ _ => by simp),
    right.change (fun k _ _ => by simp [pos_lt j k])⟩

private theorem split_cells (l : Layout G P W S {j,h}) (ne : j ≠ h)
    (keep : Retain l D) :
    ∃ s ∈ S, ∃ t ∈ S,
      Segment l (fun k w => pos j k < pos j h ∧ D k w) (l.tip j) s ∧
      Segment l (fun k w => pos j h ≤ pos j k ∧ D k w) (l.tip h) t := by
  obtain ⟨left,right⟩ := l.split_labeled ne keep
  exact ⟨_,l.ends _,_,l.ends _,left,right⟩

theorem two_routes (l : Layout G P W S {j,h}) (ne : j ≠ h) :
    ∃ A B, P ⊆ A ∪ B ∧ A ∪ B ⊆ W ∧ Disjoint A B ∧
      Six.Route G A (l.tip j) (l.stop (h-1) 0) ∧
      Six.Route G B (l.tip h) (l.stop (j-1) 0) := by
  obtain ⟨⟨A,hA,eA⟩,⟨B,hB,eB⟩⟩ := l.split_labeled ne l.retain_all
  refine ⟨A,B,?_,?_,?_,hA,hB⟩
  · intro z hz
    obtain ⟨i,a,ha,hz⟩ := l.full z hz
    rcases lt_or_ge (pos j i) (pos j h) with hl | hr
    · exact mem_union_left _ ((eA z).mpr ⟨i,a,ha,⟨hl,trivial⟩,hz⟩)
    exact mem_union_right _ ((eB z).mpr ⟨i,a,ha,⟨hr,trivial⟩,hz⟩)
  · intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i,a,ha,_,hz⟩ := (eA z).mp h
      exact l.sub i a ha hz
    obtain ⟨i,a,ha,_,hz⟩ := (eB z).mp h
    exact l.sub i a ha hz
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  obtain ⟨i,a,ha,hi,hz⟩ := (eA z).mp h₁
  obtain ⟨k,c,hc,hk,hw⟩ := (eB z).mp h₂
  have hne : i ≠ k := fun e => hi.1.not_ge (e.symm ▸ hk.1)
  exact Finset.disjoint_left.mp (l.sep i a ha k c hc (.inl hne)) hz hw

theorem two (l : Layout G P W S {j,h}) (_hb : 2 ≤ b)
    (ne : j ≠ h) (e : G.Adj (l.tip j) (l.tip h)) : False := by
  obtain ⟨s,hs,t,ht,left,right⟩ := l.split_cells ne l.retain_all
  have path := left.back.link right (fun _ _ _ hl hr => (not_le.mpr hl.1) hr.1) e
  apply path.forbid hs ht
  intro k w _
  exact (lt_or_ge (pos j k) (pos j h)).imp (fun h => ⟨h,trivial⟩) (fun h => ⟨h,trivial⟩)

/-- Bypass the interval between c and a. The two exposed tips are then
    joined through the detached interval, in increasing position order. -/
theorem bypass (l : Layout G P W S {j,h}) (_hb : 2 ≤ b) (ne : j ≠ h)
    (hac : a+1 < c) (hc : c ≤ l.d i)
    (e : G.Adj (l.stop i c) (l.start i a))
    (x : G.Adj (l.stop i (a+1)) (l.tip j))
    (y : G.Adj (l.start i (c-1)) (l.tip h)) : False := by
  let alive := fun k w => k ≠ i ∨ w ≤ a ∨ c ≤ w
  have keep : Retain l alive := by
    intro k
    by_cases eq : k = i
    · subst k
      have high := l.part i hc le_rfl
      have low := l.part i (Nat.zero_le a) (by omega)
      have alt := high.link low (fun _ _ _ h₁ h₂ => by omega) e
      apply alt.change
      intro k w hw
      unfold alive
      by_cases hki : k = i
      · subst k
        omega
      simp [hki]
    apply (l.whole k).change
    intro u w _
    exact ⟨fun h => ⟨h,.inl (h.symm ▸ eq)⟩,And.left⟩
  obtain ⟨s,hs,t,ht,left,right⟩ := l.split_cells ne keep
  have mid := (l.part i (show a+1 ≤ c-1 by omega) (by omega)).back
  have dis (k w) (h : alive k w) (h' : k = i ∧ a+1 ≤ w ∧ w ≤ c-1) : False := by
    unfold alive at h
    omega
  have joined := left.back.link mid (fun k w _ hl hm => dis k w hl.2 hm) x.symm
  have path := joined.link right (by
    intro k w _ h hr
    rcases h with hl | hm
    · exact (not_le.mpr hl.1) hr.1
    exact dis k w hr.2 hm) y
  apply path.forbid hs ht
  intro k w _
  by_cases live : alive k w
  · rcases lt_or_ge (pos j k) (pos j h) with h | h
    · exact .inl (.inl ⟨h,live⟩)
    exact .inr ⟨h,live⟩
  unfold alive at live
  exact .inl (.inr (by omega))

omit [NeZero b] in
private theorem missing (j h : Fin b) (k : Fin b) (hk : k ∈ ({j,h} : Finset (Fin b))) :
    k = j ∨ k = h := by simpa only [mem_insert,mem_singleton] using hk

private theorem before_first (l : Layout G P W S {j,h}) (hb : 2 ≤ b) (ha : a < l.d i)
    (inv : pos (i+1) h < pos (i+1) j) :
    ∃ s ∈ S, Segment l (fun k t => (k = i ∧ t ≤ a) ∨ pos (i+1) k < pos (i+1) h)
      (l.start i a) s := by
  have low := l.part i (Nat.zero_le a) ha.le
  have hlt := pos_lt (i+1) j
  by_cases hz : pos (i+1) h = 0
  · exact ⟨_,l.ends _,low.change (fun _ _ _ => by simp [hz])⟩
  have front := l.span (i+1) l.retain_all (Nat.pos_of_ne_zero hz) (inv.trans hlt).le (by
    intro k hk _ ht
    rcases missing _ _ _ hk with rfl | rfl <;> omega)
  rw [first] at front
  have e := l.join i (by
    intro hk
    have h0 := initial (i+1)
    rcases missing _ _ _ hk with e | e
    · rw [← e] at inv
      omega
    exact hz (e ▸ h0))
  have path := low.link front (by
    intro k t _ hlow hfront
    have h := hfront.2.1
    rw [hlow.1,final i hb] at h
    omega) e
  exact ⟨_,l.ends _,path.change (fun _ _ _ => by simp)⟩

private theorem after_second (l : Layout G P W S {j,h}) (hb : 2 ≤ b) (ha : a < l.d i)
    (inv : pos (i+1) h < pos (i+1) j) :
    Segment l (fun k t => (pos (i+1) j ≤ pos (i+1) k ∧ pos (i+1) k < b-1) ∨
      (k = i ∧ a < t)) (l.tip j) (l.stop i (a+1)) := by
  have high := l.part i (a := a+1) ha le_rfl
  have hlast := final i hb
  have hlt := pos_lt (i+1) j
  by_cases hji : j = i
  · subst j
    apply high.change
    intro k t ht
    rw [hlast]
    by_cases he : k = i
    · subst k
      omega
    simp [he]
  have hj : pos (i+1) j < b-1 := by
    have hn : pos (i+1) j ≠ pos (i+1) i := fun h => hji (rankAt_inj i h)
    omega
  have middle := l.span (i+1) l.retain_all hj (Nat.sub_le b 1) (by
    intro k hk ht _
    rcases missing _ _ _ hk with rfl | rfl <;> omega)
  rw [cell_pos] at middle
  have step : cell (i+1) (b-1-1) + 1 = i := by
    rw [cell_succ,Nat.sub_add_cancel (by omega : 1 ≤ b-1),← hlast,cell_pos]
  have e : G.Adj (l.stop (cell (i+1) (b-1-1)) 0) (l.tip i) := by
    have link := l.join (cell (i+1) (b-1-1)) (by
      rw [step]
      intro hk
      rcases missing _ _ _ hk with h | h
      · exact hji h.symm
      rw [← h] at inv
      omega)
    rw [step] at link
    exact link
  have path := middle.link high (by
    intro k t _ hmid hhigh
    have h := hmid.2.1
    rw [hhigh.1,hlast] at h
    omega) e
  apply path.change
  intro k t ht
  simp only [and_true]
  by_cases he : k = i
  · subst k
    omega
  simp [he]

/-- The two cut points of an internal edge can never see tips in the wrong
    order. The offset zero case keeps only the low part of cell i before
    the first tip. If the second tip is i, only its high part follows. -/
theorem ordered (l : Layout G P W S {j,h}) (hb : 2 ≤ b) (ha : a < l.d i)
    (x : G.Adj (l.start i a) (l.tip j))
    (y : G.Adj (l.stop i (a+1)) (l.tip h)) : rankAt i j ≤ rankAt i h := by
  by_contra! inv
  change pos (i+1) h < pos (i+1) j at inv
  have hj := pos_lt (i+1) j
  have last := final i hb
  obtain ⟨s,hs,front⟩ := l.before_first hb ha inv
  have rear := l.after_second hb ha inv
  have middle := l.span (i+1) l.retain_all inv hj.le (by
    intro k hk hl hr
    rcases missing _ _ _ hk with rfl | rfl <;> omega)
  rw [cell_pos] at middle
  have firstPath := front.back.link rear (by
    intro k t _ hl hr
    by_cases hki : k = i
    · subst k
      omega
    omega) x
  have path := firstPath.link middle (by
    intro k t _ hl hr
    by_cases hki : k = i
    · subst k
      omega
    omega) y
  apply path.forbid hs (l.ends _)
  intro k t _
  have hlt := pos_lt (i+1) k
  by_cases hki : k = i
  · subst k
    omega
  have hn : pos (i+1) k ≠ pos (i+1) i := fun h => hki (rankAt_inj i h)
  rcases lt_or_ge (pos (i+1) k) (pos (i+1) h) with hk | hk
  · exact .inl (.inl (.inr hk))
  rcases lt_or_ge (pos (i+1) k) (pos (i+1) j) with hk' | hk'
  · exact .inr ⟨hk,hk',trivial⟩
  exact .inl (.inr (.inl ⟨hk',by omega⟩))

/-- The same join can use one unused vertex of W between the two tips. -/
theorem via (l : Layout G P W S {j,h}) (_hb : 2 ≤ b) (ne : j ≠ h)
    {v : V} (hv : v ∈ W) (ho : ∀ i a, a ≤ l.d i → v ∉ l.atom i a)
    (e : G.Adj (l.tip j) v) (e' : G.Adj (l.tip h) v) : False := by
  obtain ⟨s,hs,t,ht,⟨T,left,memL⟩,⟨U,right,memR⟩⟩ := l.split_cells ne l.retain_all
  have vt : v ∉ T := by
    intro h
    obtain ⟨i,a,ha,_,hz⟩ := (memL _).mp h
    exact ho _ _ ha hz
  have vu : v ∉ U := by
    intro h
    obtain ⟨i,a,ha,_,hz⟩ := (memR _).mp h
    exact ho _ _ ha hz
  have dis : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,a,ha,hk,hz⟩ := (memL _).mp hz
    obtain ⟨u,c,hc,hu,hz'⟩ := (memR _).mp hz'
    have ne : k ≠ u := fun he => (not_le.mpr hk.1) (he.symm ▸ hu.1)
    exact Finset.disjoint_left.mp (l.sep _ _ ha _ _ hc (.inl ne)) hz hz'
  have path := (left.back.after vt e).join right (disjoint_insert_left.mpr ⟨vu,dis⟩) e'.symm
  refine l.blocked _ ?_ ?_ _ hs _ ht path
  · intro z hz
    obtain ⟨k,a,ha,hz⟩ := l.full _ hz
    rcases lt_or_ge (pos j k) (pos j h) with hl | hr
    · exact mem_union_left _ (mem_insert_of_mem ((memL _).mpr ⟨k,a,ha,⟨hl,trivial⟩,hz⟩))
    exact mem_union_right _ ((memR _).mpr ⟨k,a,ha,⟨hr,trivial⟩,hz⟩)
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · rcases mem_insert.mp hz with rfl | hz
    · exact hv
    obtain ⟨k,a,ha,_,hz⟩ := (memL _).mp hz
    exact l.sub k a ha hz
  obtain ⟨k,a,ha,_,hz⟩ := (memR _).mp hz
  exact l.sub k a ha hz

end Wow199.Budget.Layout

end

/- Loom -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}

/-- Reversed numbering along each run, starting at the first vertex
    of the outside interval. H denotes the active component, and S
    counts only real separator vertices. -/
structure Loom (G : SimpleGraph V) (H S : Finset V) (b : ℕ) [NeZero b] where
  two : 2 ≤ b
  P : Finset V
  Z : Fin b → Finset V
  exit : Fin b → V
  n : Fin b → ℕ
  f : Fin b → ℕ → V
  pos : ∀ i, 0 < n i
  path : ∀ i, Line G (f i) (n i)
  inward : ∀ i a, 0 < a → a ≤ n i → f i a ∈ H
  used : ∀ i a, 0 < a → a ≤ n i → f i a ∈ P
  diff : ∀ i a, 0 < a → a ≤ n i → ∀ j c, 0 < c → c ≤ n j →
    i ≠ j → f i a ≠ f j c
  outer : ∀ i, Disjoint (Z i) H
  apart : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)
  subset : ∀ i, Z i ⊆ P
  cover : ∀ v ∈ P, ∃ i, v ∈ Z i ∨ ∃ a ∈ Icc 1 (n i), f i a = v
  leg : ∀ i, Six.Route G (Z i) (f i 0) (exit i)
  enter : ∀ i, G.Adj (exit i) (f (i+1) (n (i+1)))
  real : ∀ i, f i 0 ∉ S → ∀ v ∈ H, G.Adj (f i 0) v
  stable : ∀ i j, i ≠ j → ¬G.Adj (f i (n i)) (f j (n j))
  blocked : ∀ T, P ⊆ T → T ⊆ P ∪ H → ∀ x ∈ univ.image exit ∪ univ.image (fun i => f i 0),
    ∀ y ∈ univ.image exit ∪ univ.image (fun i => f i 0), Six.Route G T x y → False
  maximal : ∀ i a, 0 < a → a < n i → ∀ v ∈ H, v ∉ P →
    G.Adj (f i a) v → ¬G.Adj (f i (a+1)) v

variable {l : Loom G H S b} {m : Fin b → ℕ}

def Loom.seps (l : Loom G H S b) :=
  univ.image l.exit ∪ univ.image (fun i => l.f i 0)

def Loom.first (l : Loom G H S b) (i : Fin b) := l.f i (l.n i)

noncomputable def Loom.extra (l : Loom G H S b) (i : Fin b) : Finset V := by
  classical
  exact (H \ l.P).filter fun v => G.Adj (l.first i) v

def Loom.raw (l : Loom G H S b) (m : Fin b → ℕ) (i : Fin b) :=
  (Ioc (m i) (l.n i)).image (l.f i)

noncomputable def Loom.top (l : Loom G H S b) (m : Fin b → ℕ) (i : Fin b) :=
  l.raw m i ∪ l.extra i

def Loom.allows (l : Loom G H S b) (m : Fin b → ℕ) := ∀ i, m i < l.n i

def Loom.tight (_l : Loom G H S b) : Prop :=
  ∀ U ⊆ H, Stable G U → U.card ≤ b

theorem Loom.mem_extra (l : Loom G H S b) :
    x ∈ l.extra i ↔ (x ∈ H ∧ x ∉ l.P) ∧ G.Adj (l.first i) x := by
  classical
  simp only [extra,mem_filter,mem_sdiff]

theorem Loom.mem_raw (l : Loom G H S b) :
    x ∈ l.raw m i ↔ ∃ a, m i < a ∧ a ≤ l.n i ∧ l.f i a = x := by
  simp only [raw,mem_image,mem_Ioc,and_assoc]

theorem Loom.first_mem (l : Loom G H S b) (hm : l.allows m) (i : Fin b) :
    l.first i ∈ l.raw m i := l.mem_raw.mpr ⟨l.n i,hm i,le_rfl,rfl⟩

theorem Loom.fst_sub (l : Loom G H S b) (i : Fin b) : l.first i ∈ H :=
  l.inward i _ (l.pos i) le_rfl

theorem Loom.out (l : Loom G H S b) (i : Fin b) : l.f i 0 ∉ H :=
  Finset.disjoint_left.mp (l.outer i) (l.leg i).first

theorem Loom.inj (l : Loom G H S b) : Function.Injective (fun i => l.f i 0) := by
  intro i j e
  change l.f i 0 = l.f j 0 at e
  by_contra h
  exact Finset.disjoint_left.mp (l.apart _ _ h) (l.leg i).first (e.symm ▸ (l.leg j).first)

end Wow199.Budget

end

/- LoomSets -/
section
/- Tight independence makes each class a clique. A vertex outside the
   classes must be complete to one of them, so the extra vertices are
   accounted for even when they do not occur on a run. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ}
    {H S : Finset V} {C : Fin b → Finset V} {x : V}

namespace Classes

private theorem no_avoid (d : Classes G H C)
    (h : ∀ U ⊆ H, Stable G U → U.card ≤ b) (hx : x ∈ H)
    (avoid : ∀ j, ∃ y ∈ C j, x ≠ y ∧ ¬ G.Adj x y) : False := by
  choose f hf hh using avoid
  let W := univ.image f
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hne
    exact Finset.disjoint_left.mp (d.2.2 i j hne).1 (hf i) (e.symm ▸ hf j)
  have sub : W ⊆ H := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact d.1 i (hf i)
  have outside : x ∉ W := by
    intro hx'
    obtain ⟨i,_,he⟩ := mem_image.mp hx'
    exact (hh i).1 he.symm
  have stable : Stable G (insert x W) := by
    intro v hv w hw e
    rcases mem_insert.mp hv with rfl | hvin <;> rcases mem_insert.mp hw with rfl | hwin
    · exact e.ne rfl
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hwin
      exact (hh i).2 e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hvin
      exact (hh i).2 e.symm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hvin
    obtain ⟨j,_,rfl⟩ := mem_image.mp hwin
    exact (d.2.2 i j (fun eq => e.ne (congrArg f eq))).2 _ (hf i) _ (hf j) e
  have bound := h _ (insert_subset hx sub) stable
  rw [card_insert_of_notMem outside,show W = univ.image f from rfl,
    card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at bound
  omega

theorem dominates (d : Classes G H C)
    (h : ∀ U ⊆ H, Stable G U → U.card ≤ b)
    (hx : x ∈ H) (ho : ∀ j, x ∉ C j) : ∃ j, Full G x (C j) := by
  by_contra hn
  apply d.no_avoid h hx
  intro j
  have no : ¬ Full G x (C j) := fun hyes => hn ⟨j,hyes⟩
  obtain ⟨y,hy⟩ := not_forall.mp no
  obtain ⟨hm,he⟩ := not_imp.mp hy
  exact ⟨y,hm,fun eq => ho j (eq.symm ▸ hm),he⟩

theorem clique (d : Classes G H C)
    (h : ∀ U ⊆ H, Stable G U → U.card ≤ b) (i : Fin b) :
    K3.Clique G (C i) := by
  intro x hx y hy hne
  by_contra he
  apply d.no_avoid h (d.1 i hx)
  intro j
  by_cases hij : i = j
  · subst j
    exact ⟨y,hy,hne,he⟩
  obtain ⟨w,hw⟩ := d.2.1 j
  have ha := d.2.2 i j hij
  exact ⟨w,hw,fun eq => Finset.disjoint_left.mp ha.1 hx (eq.symm ▸ hw),ha.2 _ hx _ hw⟩

end Classes

namespace Loom
variable [NeZero b] {m : Fin b → ℕ} {i j : Fin b} {a : ℕ}

theorem raw_sub (l : Loom G H S b) (i : Fin b) (m : Fin b → ℕ) :
    l.raw m i ⊆ H := by
  intro v hv
  obtain ⟨a,ha,hb,rfl⟩ := l.mem_raw.mp hv
  exact l.inward i a (by omega) hb

theorem raw_used (l : Loom G H S b) (i : Fin b) (m : Fin b → ℕ) :
    l.raw m i ⊆ l.P := by
  intro v hv
  obtain ⟨a,ha,hb,rfl⟩ := l.mem_raw.mp hv
  exact l.used i a (by omega) hb

theorem top_sub (l : Loom G H S b) (i : Fin b) (m : Fin b → ℕ) :
    l.top m i ⊆ H :=
  union_subset (l.raw_sub i m) (fun _ h => (l.mem_extra.mp h).1.1)

theorem raw_disjoint (l : Loom G H S b) (m : Fin b → ℕ) (hne : i ≠ j) :
    Disjoint (l.raw m i) (l.raw m j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,ha,ha',rfl⟩ := l.mem_raw.mp hv
  obtain ⟨c,hc,hc',he⟩ := l.mem_raw.mp hw
  exact l.diff i a (by omega) ha' j c (by omega) hc' hne he.symm

theorem away (l : Loom G H S b) (ha : a ≤ m i) (hm : l.allows m) (j : Fin b) :
    l.f i a ∉ l.top m j := by
  intro ht
  by_cases h : a = 0
  · subst a
    exact l.out i (l.top_sub j m ht)
  have hpos : 0 < a := Nat.pos_of_ne_zero h
  have hb := ha.trans (hm i).le
  rcases mem_union.mp ht with hr | he
  · obtain ⟨c,hc,hc',heq⟩ := l.mem_raw.mp hr
    by_cases hij : i = j
    · subst j
      have := (l.path i).inj hc' hb heq
      omega
    exact l.diff i a hpos hb j c (by omega) hc' hij heq.symm
  exact (l.mem_extra.mp he).1.2 (l.used i a hpos hb)

theorem first_classes (l : Loom G H S b) :
    Classes G H (fun i => {l.first i}) := by
  refine ⟨fun i => singleton_subset_iff.mpr (l.fst_sub i),
    fun i => singleton_nonempty _,?_⟩
  intro i j hij
  have hne : l.first i ≠ l.first j :=
    l.diff i _ (l.pos i) le_rfl j _ (l.pos j) le_rfl hij
  refine ⟨disjoint_singleton_left.mpr (fun h => hne (mem_singleton.mp h)),?_⟩
  intro x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact l.stable i j hij

theorem top_cover (l : Loom G H S b) (ht : l.tight) (hm : l.allows m) :
    ∀ v ∈ H, (∃ j, v ∈ l.top m j) ∨ ∃ i, ∃ a ∈ Icc 1 (m i), l.f i a = v := by
  intro v hv
  by_cases hp : v ∈ l.P
  · obtain ⟨i,hi⟩ := l.cover v hp
    rcases hi with hz | ⟨a,ha,rfl⟩
    · exact (Finset.disjoint_left.mp (l.outer i) hz hv).elim
    obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
    rcases le_or_gt a (m i) with h | h
    · exact .inr ⟨i,a,mem_Icc.mpr ⟨ha,h⟩,rfl⟩
    exact .inl ⟨i,mem_union_left _ (l.mem_raw.mpr ⟨a,h,ha',rfl⟩)⟩
  have ho (j : Fin b) : v ∉ ({l.first j} : Finset V) := by
    intro h
    exact hp ((mem_singleton.mp h).symm ▸ l.raw_used j m (l.first_mem hm j))
  obtain ⟨j,hj⟩ := l.first_classes.dominates ht hv ho
  exact .inl ⟨j,mem_union_right _
    (l.mem_extra.mpr ⟨⟨hv,hp⟩,(hj _ (mem_singleton_self _)).symm⟩)⟩

end Loom
end Wow199.Budget

end

/- LoomVia -/
section
/- For the original cycle the outside path is atom zero in each cell.
   Every other atom is a single original run vertex. Two distinct starts
   cannot share an unused neighbour inside H. -/

open SimpleGraph Finset
namespace Wow199.Budget.Loom
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {H S : Finset V} {m : Fin b → ℕ} {i j : Fin b}

private def origSet (l : Loom G H S b) (i : Fin b) : ℕ → Finset V
  | 0 => l.Z i
  | a+1 => {l.f i (a+1)}

private def origEnd (l : Loom G H S b) (i : Fin b) : ℕ → V
  | 0 => l.exit i
  | a+1 => l.f i (a+1)

private theorem orig_sub (l : Loom G H S b) (i : Fin b) (a : ℕ) (ha : a ≤ l.n i) :
    l.origSet i a ⊆ l.P := by
  cases a with
  | zero => exact l.subset i
  | succ a => exact singleton_subset_iff.mpr (l.used i _ (Nat.succ_pos _) ha)

private theorem orig_disjoint (l : Loom G H S b) (i : Fin b) (a : ℕ) (ha : a ≤ l.n i)
    (j : Fin b) (c : ℕ) (hc : c ≤ l.n j) (hne : i ≠ j ∨ a ≠ c) :
    Disjoint (l.origSet i a) (l.origSet j c) := by
  cases a <;> cases c
  · exact l.apart i j (hne.resolve_right (fun h => h rfl))
  · exact disjoint_singleton_right.mpr
      (fun h => Finset.disjoint_left.mp (l.outer i) h (l.inward j _ (Nat.succ_pos _) hc))
  · exact disjoint_singleton_left.mpr
      (fun h => Finset.disjoint_left.mp (l.outer j) h (l.inward i _ (Nat.succ_pos _) ha))
  apply disjoint_singleton_left.mpr
  intro hv
  have eq := mem_singleton.mp hv
  by_cases e : i = j
  · subst j
    exact (hne.resolve_left (fun h => h rfl)) ((l.path i).inj ha hc eq)
  exact l.diff i _ (Nat.succ_pos _) ha j _ (Nat.succ_pos _) hc e eq

private def original (l : Loom G H S b) (F : Finset (Fin b)) :
    Layout G l.P (l.P ∪ H) l.seps F where
  d := l.n
  atom := l.origSet
  start := l.f
  stop := l.origEnd
  route := by
    intro i a _
    cases a with
    | zero => exact l.leg i
    | succ a => exact Six.Route.one G _
  sep := l.orig_disjoint
  full := by
    intro v hv
    obtain ⟨i,hi⟩ := l.cover v hv
    rcases hi with h | ⟨a,ha,rfl⟩
    · exact ⟨i,0,Nat.zero_le _,h⟩
    obtain ⟨hpos,hle⟩ := mem_Icc.mp ha
    refine ⟨i,a,hle,?_⟩
    cases a with
    | zero => omega
    | succ a => exact mem_singleton_self _
  sub := fun i a ha => (l.orig_sub i a ha).trans subset_union_left
  edge := fun i a ha => ((l.path i).adj a ha).symm
  join := fun i _ => l.enter i
  ends := fun i => mem_union_left _ (mem_image_of_mem l.exit (mem_univ i))
  blocked := l.blocked

theorem extras (l : Loom G H S b) (hne : i ≠ j) : Disjoint (l.extra i) (l.extra j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨⟨hv,ho⟩,ei⟩ := l.mem_extra.mp hi
  have ej := (l.mem_extra.mp hj).2
  exact (l.original {i,j}).via l.two hne (mem_union_right _ hv)
    (fun k a ha h => ho (l.orig_sub k a ha h)) ei ej

theorem top_disjoint (l : Loom G H S b) (m : Fin b → ℕ) (hne : i ≠ j) :
    Disjoint (l.top m i) (l.top m j) := by
  have cross (k h : Fin b) : Disjoint (l.raw m k) (l.extra h) :=
    Finset.disjoint_left.mpr (fun _ hx hy => (l.mem_extra.mp hy).1.2 (l.raw_used k m hx))
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨l.raw_disjoint m hne,cross i j⟩,
    disjoint_union_right.mpr ⟨(cross j i).symm,l.extras hne⟩⟩

theorem no_extra (l : Loom G H S b) (ht : l.tight) (hc : Classes G H (l.top m))
    (hl : m i + 1 < l.n i) : l.extra i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨⟨hin,hout⟩,_⟩ := l.mem_extra.mp hv
  have edge (a : ℕ) (ha : m i < a) (hle : a ≤ l.n i) : G.Adj (l.f i a) v :=
    hc.clique ht i _ (mem_union_left _ (l.mem_raw.mpr ⟨a,ha,hle,rfl⟩)) _
      (mem_union_right _ hv) (fun he => hout (he ▸ l.used i a (by omega) hle))
  exact l.maximal i (m i+1) (Nat.succ_pos _) hl v hin hout
    (edge _ (by omega) hl.le) (edge _ (by omega) hl)

end Wow199.Budget.Loom

end

/- LoomLift -/
section
/- Reverse each run and put the first point of its outgoing path at
   index zero. To test whether a missed vertex could be inserted,
   leave just that run open. All other runs and the outside paths
   then form a single return route, with both attachments intact. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p f : ℕ → V}
  {n m a : ℕ} {S H Q : Finset V} {v : V}

private theorem insert_at (hf : Line G f m) (hQ : block f 1 m = Q)
    (ha : 0 < a) (hm : a < m) (hv : v ∉ Q)
    (e : G.Adj (f a) v) (e' : G.Adj (f (a+1)) v) :
    Six.Route G (insert v Q) (f 1) (f m) := by
  have parts : block f 1 a ∪ block f (a+1) m = Q := by
    rw [← hQ,block,block,block,← image_union]
    congr 1
    ext i
    simp only [mem_union,mem_Icc]
    omega
  have dis : Disjoint (block f 1 a) (block f (a+1) m) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,hj,he⟩ := mem_image.mp h₂
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
    have := hf.inj hj'' (hi''.trans hm.le) he
    omega
  rw [← parts,mem_union,not_or] at hv
  have left := (block_route hf ha hm.le).after hv.1 e
  have right := block_route hf hm le_rfl
  rw [← parts,← insert_union]
  exact left.join right (disjoint_insert_left.mpr ⟨hv.2,dis⟩) e'.symm

variable {b : ℕ} [NeZero b]

private theorem backwards (r : ManyRuns G p n S H b) (i : Fin b) :
    ∃ m f, 0 < m ∧ Line G f m ∧ f 0 = r.A i ∧ f 1 = r.R i ∧
      f m = r.L i ∧ block f 1 m = r.Q i := by
  obtain ⟨g,t,hg,h₀,ht,hq⟩ := r.indexed_run i
  let q := rev g t
  have hl : Line G q t := (Reach.flip (.base : Reach G g t g)).line hg
  have hmem : ∀ x, On q t x ↔ x ∈ r.Q i := fun x => rev_on.trans (hq x)
  have hfirst : q 0 = r.R i := by simpa [q,rev] using ht
  have hlast : q t = r.L i := by simpa [q,rev] using h₀
  have fresh : ∀ j, j ≤ t → r.A i ≠ q j := by
    intro j hj he
    exact Finset.disjoint_left.mp (r.outside i) (r.leg i).first
      (r.inside i ((hmem _).mp ⟨j,hj,he.symm⟩))
  let f : ℕ → V
    | 0 => r.A i
    | j+1 => q j
  refine ⟨t+1,f,Nat.zero_lt_succ _,⟨?_,?_⟩,rfl,hfirst,hlast,?_⟩
  · intro j k hj hk he
    cases j <;> cases k
    · rfl
    · exact (fresh _ (Nat.le_of_succ_le_succ hk) he).elim
    · exact (fresh _ (Nat.le_of_succ_le_succ hj) he.symm).elim
    exact congrArg Nat.succ (hl.inj (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hk) he)
  · intro j hj
    cases j with
    | zero =>
      change G.Adj (r.A i) (q 0)
      rw [hfirst]
      exact (r.leave i).symm
    | succ j => exact hl.adj j (Nat.lt_of_succ_lt_succ hj)
  ext x
  rw [← hmem,block,mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    cases j with
    | zero => omega
    | succ j => exact ⟨j,Nat.le_of_succ_le_succ h₂,he⟩
  rintro ⟨j,hj,he⟩
  exact ⟨j+1,mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ hj⟩,he⟩

/-- The unique open slot is fixed by the matching of the outside paths. -/
private theorem complement_route (r : ManyRuns G p n S H b) (i : Fin b)
    (P : Finset V) (hp : ∀ x, On p n x ↔ x ∈ P) :
    ∃ W x y, Six.Route G W x y ∧ G.Adj (r.R i) x ∧ G.Adj y (r.L i) ∧
      Disjoint (r.Q i) W ∧ r.Q i ∪ W = P := by
  let K := univ.erase i
  have hi : i ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩
  obtain ⟨o⟩ := r.open_legs (K := K) (A := r.Q) ⟨i,hi⟩
    (fun j _ => r.run j) (fun j _ => r.inside j)
    (fun _ _ _ _ h => r.disjoint h)
  let j : ↥(univ \ K : Finset (Fin b)) := ⟨i,hi⟩
  have unique : ∀ k : ↥(univ \ K : Finset (Fin b)), k = j := by
    intro k
    apply Subtype.ext
    exact by_contra fun h => (mem_sdiff.mp k.property).2
      (mem_erase.mpr ⟨h,mem_univ _⟩)
  have enter := o.enter j
  rw [unique (o.π j)] at enter
  have eq : o.W j = univ.biUnion r.Z ∪ K.biUnion r.Q := by
    rw [← o.cover]
    exact Subset.antisymm (subset_biUnion_of_mem _ (mem_univ j))
      (biUnion_subset.mpr fun k _ => by rw [unique k])
  refine ⟨o.W j,o.a j,o.b' j,o.route j,o.leave j,enter,?_,?_⟩
  · rw [eq]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨k,_,hk⟩ := mem_biUnion.mp hw
      exact Finset.disjoint_left.mp (r.outside k) hk (r.inside i hv)
    obtain ⟨k,hk,hq⟩ := mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (r.disjoint (mem_erase.mp hk).1) hq hv
  rw [eq]
  ext x
  rw [← hp,r.cover]
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h
    · exact ⟨i,.inl h⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
      exact ⟨k,.inr hk⟩
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    exact ⟨k,.inl hk⟩
  rintro ⟨k,hk | hk⟩
  · by_cases he : k = i
    · exact mem_union_left _ (he ▸ hk)
    exact mem_union_right _ (mem_union_right _
      (mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨he,mem_univ _⟩,hk⟩))
  exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨k,mem_univ _,hk⟩))

end

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w u : V} {p : ℕ → V} {n k : ℕ} {R S Y I H T : Finset V}

/-- The return route closes the proposed larger run into a larger
    cycle, contradicting maximality after the universal vertex is removed. -/
private theorem no_enlargement {b : ℕ} [NeZero b] {F : SimpleGraph (Option V)}
    (sub : F ≤ K3.plus G)
    (r : ManyRuns F (rise p) (n+1) (insert none (S.image some)) (T.image some) b)
    (hp : MaxLine G w p n) (hn : 0 < n) (i : Fin b) {v : Option V}
    (hv : v ∉ insert none ((block p 0 n).image some))
    (hr : Six.Route F (insert v (r.Q i)) (r.R i) (r.L i)) : False := by
  let P := insert none ((block p 0 n).image some)
  obtain ⟨W,x,y,hw,ex,ey,hd,he⟩ := complement_route r i P (fun _ => on_rise_iff)
  have hvW : v ∉ W := fun h => hv (show v ∈ P from he ▸ mem_union_right (r.Q i) h)
  have hcycle := hr.back.join hw (disjoint_insert_left.mpr ⟨hvW,hd⟩) ex
  rw [insert_union,he] at hcycle
  obtain ⟨l,hl,hlP,ha,hb⟩ := hcycle
  have hc : K3.CycleList (K3.plus G) l := by
    refine ⟨?_,⟨hl.1,hl.2.1,hl.2.2.imp (fun _ _ e => sub e)⟩,?_⟩
    · rw [← List.toFinset_card_of_nodup hl.2.1,hlP,card_insert_of_notMem hv,
        loop_card hp.toLine hn]
      omega
    intro a b hab
    have h₁ := Option.some.inj (hab.1.symm.trans ha)
    have h₂ := Option.some.inj (hab.2.symm.trans hb)
    rw [h₁,h₂]
    exact sub ey
  have hsub : P ⊆ l.toFinset := by rw [hlP]; exact subset_insert _ _
  have hmem : v ∈ l.toFinset := by rw [hlP]; exact mem_insert_self ..
  exact hv (loop_cycle_maximal_max hp hc hsub ▸ hmem)

theorem loom_marked_max {b : ℕ} [NeZero b] {F : SimpleGraph (Option V)}
    (sub : F ≤ K3.plus G) (free : ∀ v ∈ T.image some, F.Adj none v)
    (hp : MaxLine G w p n) (hn : 0 < n)
    (gate : Gate F (rise p) (n+1) (insert none (S.image some)) (T.image some))
    (hb : 2 ≤ b)
    (hc : (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card = b) :
    ∃ l : Loom F (T.image some) (S.image some) b,
      (∀ i, ∃ v ∈ T.image some, Arc (rise p) (n+1) v (l.f i 0)) ∧
      l.P = insert none ((block p 0 n).image some) ∧
      ∀ i, l.exit i ∈ insert none (S.image some) ∧
        ∃ v ∈ T.image some, Arc (rise p) (n+1) (l.exit i) v := by
  obtain ⟨r⟩ := gate.many_runs_of_pos (by omega) hc
  choose m f hpos hline ha hr hl hq using backwards r
  let P := insert none ((block p 0 n).image some)
  have qmem (i) (a : ℕ) (h : 0 < a) (ht : a ≤ m i) : f i a ∈ r.Q i :=
    (hq i) ▸ block_mem h ht
  have qsub (i) : r.Q i ⊆ P :=
    fun x hx => on_rise_iff.mp ((r.cover x).mpr ⟨i,.inl hx⟩)
  have sep : univ.image r.B ∪ univ.image (fun i => f i 0) ⊆ insert none (S.image some) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact r.rightS i
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [ha]
    exact r.leftS i
  refine ⟨⟨hb,P,r.Z,r.B,m,f,hpos,hline,
    fun i a h ht => r.inside i (qmem i a h ht),
    fun i a h ht => qsub i (qmem i a h ht),?_,r.outside,
    fun _ _ h => r.leg_disjoint h,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl,?_⟩
  · intro i a h₁ h₂ j c h₃ h₄ hne he
    exact Finset.disjoint_left.mp (r.disjoint hne) (qmem i a h₁ h₂) (he.symm ▸ qmem j c h₃ h₄)
  · intro i x hx
    exact on_rise_iff.mp ((r.cover x).mpr ⟨i,.inr hx⟩)
  · intro x hx
    obtain ⟨i,hx'⟩ := (r.cover x).mp (on_rise_iff.mpr hx)
    refine ⟨i,hx'.symm.imp_right (fun h => ?_)⟩
    rw [← hq i] at h
    exact mem_image.mp h
  · intro i
    rw [ha]
    exact r.leg i
  · intro i
    rw [hl]
    exact r.enter i
  · intro i hi v hv
    have he : f i 0 = none :=
      (mem_insert.mp (show f i 0 ∈ insert none (S.image some) by rw [ha]; exact r.leftS i)).resolve_right hi
    rw [he]
    exact free v hv
  · intro i j _ e
    rw [hl,hl] at e
    exact r.gate.independent _ (r.starts i) _ (r.starts j) e
  · intro W hsub hw x hx y hy hroute
    exact r.gate.no_route (sep hx) (sep hy) hroute (fun _ h => hsub (on_rise_iff.mp h))
      (fun _ h => (mem_union.mp (hw h)).imp_left on_rise_iff.mpr)
  · intro i a ha' ham v _ hv e e'
    have hvQ : v ∉ r.Q i := fun h => hv (qsub _ h)
    have hins := insert_at (hline i) (hq i) ha' ham hvQ e e'
    rw [hr,hl] at hins
    exact no_enlargement sub r hp hn i hv hins
  · intro i
    change ∃ v ∈ T.image some, Arc (rise p) (n+1) v (f i 0)
    rw [ha]
    exact ⟨r.R i,r.inside i (r.run i).last,r.route_arc i⟩
  intro i
  exact ⟨r.rightS i,r.L (i+1),r.inside _ (r.run _).first,r.enter_arc i⟩

theorem loom_marked {b : ℕ} [NeZero b] {F : SimpleGraph (Option V)}
    (sub : F ≤ K3.plus G) (free : ∀ v ∈ T.image some, F.Adj none v)
    (hp : Long G w p n) (hn : 0 < n)
    (gate : Gate F (rise p) (n+1) (insert none (S.image some)) (T.image some))
    (hb : 2 ≤ b)
    (hc : (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card = b) :
    ∃ l : Loom F (T.image some) (S.image some) b,
      (∀ i, ∃ v ∈ T.image some, Arc (rise p) (n+1) v (l.f i 0)) ∧
      l.P = insert none ((block p 0 n).image some) ∧
      ∀ i, l.exit i ∈ insert none (S.image some) ∧
        ∃ v ∈ T.image some, Arc (rise p) (n+1) (l.exit i) v :=
  loom_marked_max sub free (MaxLine.ofLong hp) hn gate hb hc

theorem loom_of_gate_in {b : ℕ} [NeZero b] {F : SimpleGraph (Option V)}
    (sub : F ≤ K3.plus G) (free : ∀ v ∈ T.image some, F.Adj none v)
    (hp : Long G w p n) (hn : 0 < n)
    (gate : Gate F (rise p) (n+1) (insert none (S.image some)) (T.image some))
    (hb : 2 ≤ b)
    (hc : (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card = b) :
    ∃ l : Loom F (T.image some) (S.image some) b,
      ∀ i, ∃ v ∈ T.image some, Arc (rise p) (n+1) v (l.f i 0) := by
  obtain ⟨l,exits,_⟩ := loom_marked sub free hp hn gate hb hc
  exact ⟨l,exits⟩

theorem loom_of_gate {b : ℕ} [NeZero b]
    (hp : Long G w p n) (hn : 0 < n)
    (gate : Gate (K3.plus G) (rise p) (n+1) (insert none (S.image some)) (T.image some))
    (hb : 2 ≤ b)
    (hc : (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card = b) :
    ∃ l : Loom (K3.plus G) (T.image some) (S.image some) b,
      ∀ i, ∃ v ∈ T.image some, Arc (rise p) (n+1) v (l.f i 0) := by
  apply loom_of_gate_in le_rfl _ hp hn gate hb hc
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  trivial

theorem make_loom (d : Configuration G p n k u R S Y I H) (hp : Long G w p n)
    (hn : 0 < n) (t : Piece G Y T) (hb : 2 ≤ (I ∩ T).card) [NeZero (I ∩ T).card] :
    Nonempty (Loom (K3.plus G) (T.image some) (S.image some) (I ∩ T).card) := by
  obtain ⟨l,_⟩ := loom_of_gate hp hn (d.gate hp hn t) hb (d.openers_card T)
  exact ⟨l⟩

end Wow199.Budget

end

/- Shift -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

/-- All displaced points of label j are inserted on edges in other
    runs. The edge indexed by (i,a) goes from a+1 to a. -/
def Placed (l : Loom G H S b) (m : Fin b → ℕ) (j : Fin b)
    (i : Fin b) (a : ℕ) (U : Finset V) : Prop :=
  U.Nonempty → i ≠ j ∧ a < m i ∧ ∃ y z, Six.Route G U y z ∧
    G.Adj (l.f i (a+1)) y ∧ G.Adj (l.f i a) z

structure Shift (l : Loom G H S b) (m : Fin b → ℕ) (j : Fin b) (x : V) where
  keep : Finset V
  bin : Fin b → ℕ → Finset V
  initial : (keep = ∅ ∧ x = l.f j (m j)) ∨
    ∃ z, Six.Route G keep x z ∧ G.Adj z (l.f j (m j))
  active : ∀ i a, Placed l m j i a (bin i a)
  keep_sub : keep ⊆ l.top m j
  bin_sub : ∀ i a, bin i a ⊆ l.top m j
  sep : ∀ i a, Disjoint keep (bin i a)
  diff : ∀ i a h c, i ≠ h ∨ a ≠ c → Disjoint (bin i a) (bin h c)
  full : ∀ v ∈ l.raw m j, v ∈ keep ∨ ∃ i a, v ∈ bin i a

def Shift.free (p : Shift l m j x) := ∀ i a, p.bin i a = ∅

theorem Shift.mem (p : Shift l m j x) (hx : x ∈ l.top m j)
    (hm : l.f j (m j) ∉ l.top m j) : x ∈ p.keep := by
  rcases p.initial with ⟨_,rfl⟩ | ⟨_,hp,_⟩
  · contradiction
  exact hp.first

theorem Shift.slot (p : Shift l m j x) (hb : (p.bin i a).Nonempty) :
    i ≠ j ∧ a < m i ∧ Hits G (l.f i (a+1)) (p.bin i a) ∧ Hits G (l.f i a) (p.bin i a) := by
  obtain ⟨ne,ha,y,z,hr,h1,h2⟩ := p.active i a hb
  exact ⟨ne,ha,⟨y,hr.first,h1⟩,⟨z,hr.last,h2⟩⟩

/-- These conditions allow several independent changes to the same
    cyclic arrangement. They apply before proving nonadjacency. -/
structure Team (l : Loom G H S b) (m : Fin b → ℕ) (F : Finset (Fin b))
    (X : Fin b → V) (A : ∀ i, Shift l m i (X i)) : Prop where
  valid : l.allows m
  back : ∀ i, i ∉ F → X i = l.first i
  separate : ∀ i j, i ≠ j → Disjoint (l.top m i) (l.top m j)
  unique : ∀ i a j h, ((A j).bin i a).Nonempty → ((A h).bin i a).Nonempty → j = h

def Fits (l : Loom G H S b) (m : Fin b → ℕ) (F : Finset (Fin b))
    (X : Fin b → V) (A : ∀ i, Shift l m i (X i))
    (p : Layout G l.P (l.P ∪ H) l.seps F) : Prop :=
  p.d = m ∧ (∀ i, p.tip i = X i) ∧
  (∀ i a, 0 < a → a ≤ m i → p.stop i a = l.f i a) ∧
  (∀ i a, a < m i → (∀ j, (A j).bin i a = ∅) → p.start i a = l.f i a)

end Wow199.Budget

end

/- ShiftLayout -/
section
/- Each location is the union of its old base and a new front.
   Contributions to the front are indexed by their original labels.
   A location receiving an insertion starts at the inserted path,
   but the last vertex of every location is unchanged. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget.Team

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j k : Fin b} {a c : ℕ} {x v : V}
    {l : Loom G H S b} {m : Fin b → ℕ} {F : Finset (Fin b)} {X : Fin b → V}
    {A : ∀ i, Shift l m i (X i)}

private def base (l : Loom G H S b) (i : Fin b) (a : ℕ) : Finset V :=
  if a = 0 then l.Z i else {l.f i a}

private def finish (l : Loom G H S b) (i : Fin b) (a : ℕ) : V :=
  if a = 0 then l.exit i else l.f i a

private theorem base_route (l : Loom G H S b) (i : Fin b) (a : ℕ) :
    Six.Route G (base l i a) (l.f i a) (finish l i a) := by
  by_cases ha : a = 0
  · subst a
    simpa [base,finish] using l.leg i
  simpa [base,finish,ha] using Six.Route.one G (l.f i a)

private theorem base_apart (l : Loom G H S b) (ha : a ≤ l.n i) (hc : c ≤ l.n j)
    (hne : i ≠ j ∨ a ≠ c) : Disjoint (base l i a) (base l j c) := by
  by_cases ha0 : a = 0
  · subst a
    by_cases hc0 : c = 0
    · subst c
      simpa [base] using l.apart i j (hne.resolve_right (by simp))
    have hh := l.inward j c (Nat.pos_of_ne_zero hc0) hc
    simp only [base,ite_true,ite_eq_right hc0,disjoint_singleton_right]
    exact fun h => Finset.disjoint_left.mp (l.outer i) h hh
  by_cases hc0 : c = 0
  · subst c
    have hh := l.inward i a (Nat.pos_of_ne_zero ha0) ha
    simp only [base,ite_true,ite_eq_right ha0,disjoint_singleton_left]
    exact fun h => Finset.disjoint_left.mp (l.outer j) h hh
  have he : l.f i a ≠ l.f j c := by
    by_cases hij : i = j
    · subst j
      exact fun e => hne.resolve_left (by simp) ((l.path i).inj ha hc e)
    exact l.diff i a (Nat.pos_of_ne_zero ha0) ha j c (Nat.pos_of_ne_zero hc0) hc hij
  simp [base,ha0,hc0,he]

private def portion (p : Shift l m j x) (i : Fin b) (a : ℕ) : Finset V :=
  if i = j ∧ a = m i then p.keep else p.bin i a

private theorem portion_sub (p : Shift l m j x) (i : Fin b) (a : ℕ) :
    portion p i a ⊆ l.top m j := by
  unfold portion
  split
  · exact p.keep_sub
  exact p.bin_sub i a

private theorem portion_apart (p : Shift l m k x) (hne : i ≠ j ∨ a ≠ c) :
    Disjoint (portion p i a) (portion p j c) := by
  unfold portion
  split
  · rename_i hi
    split
    · rename_i hj
      have hij := hi.1.trans hj.1.symm
      have he := hi.2.trans ((congrArg m hij).trans hj.2.symm)
      exact (hne.elim (fun h => h hij) (fun h => h he)).elim
    exact p.sep j c
  split
  · exact (p.sep i a).symm
  exact p.diff i a j c hne

private def front (A : ∀ i, Shift l m i (X i)) (i : Fin b) (a : ℕ) : Finset V :=
  univ.biUnion fun k => portion (A k) i a

private theorem front_top (A : ∀ i, Shift l m i (X i)) (i : Fin b) :
    front A i (m i) = (A i).keep := by
  ext v
  constructor
  · intro hv
    obtain ⟨k,_,hv⟩ := mem_biUnion.mp hv
    by_cases he : i = k
    · subst k
      simpa [portion] using hv
    have hbin : v ∈ (A k).bin i (m i) := by simpa [portion,he] using hv
    exact (lt_irrefl _ ((A k).slot (i := i) (a := m i) ⟨v,hbin⟩).2.1).elim
  intro hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [portion] using hv⟩

private theorem front_lower (A : ∀ i, Shift l m i (X i)) (ha : a < m i) :
    v ∈ front A i a ↔ ∃ k, v ∈ (A k).bin i a := by
  simp [front,portion,ha.ne]

private theorem front_eq (t : Team l m F X A) (ha : a < m i)
    (hk : ((A k).bin i a).Nonempty) : front A i a = (A k).bin i a := by
  ext v
  rw [front_lower A ha]
  constructor
  · rintro ⟨j,hj⟩
    have he := t.unique i a j k ⟨v,hj⟩ hk
    exact he ▸ hj
  exact fun hv => ⟨k,hv⟩

private theorem fronts_apart (t : Team l m F X A) (hne : i ≠ j ∨ a ≠ c) :
    Disjoint (front A i a) (front A j c) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hw
  by_cases hku : k = u
  · subst u
    exact Finset.disjoint_left.mp (portion_apart (A k) hne) hk hu
  exact Finset.disjoint_left.mp (t.separate k u hku)
    (portion_sub (A k) i a hk) (portion_sub (A u) j c hu)

private theorem front_base (t : Team l m F X A) (i : Fin b) (a : ℕ)
    (hc : c ≤ m j) : Disjoint (front A i a) (base l j c) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv
  have hm := portion_sub (A k) i a hk
  by_cases h : c = 0
  · have hz : v ∈ l.Z j := by simpa [base,h] using hw
    exact Finset.disjoint_left.mp (l.outer j) hz (l.top_sub k m hm)
  have he : v = l.f j c := by simpa [base,h] using hw
  exact l.away hc t.valid k (he ▸ hm)

private def cell (A : ∀ i, Shift l m i (X i)) (i : Fin b) (a : ℕ) : Finset V :=
  front A i a ∪ base l i a

private theorem cells_apart (t : Team l m F X A) (ha : a ≤ m i) (hc : c ≤ m j)
    (hne : i ≠ j ∨ a ≠ c) : Disjoint (cell A i a) (cell A j c) :=
  disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨t.fronts_apart hne,t.front_base i a hc⟩,
     disjoint_union_right.mpr ⟨(t.front_base j c ha).symm,
       base_apart l (ha.trans (t.valid i).le) (hc.trans (t.valid j).le) hne⟩⟩

private theorem cells_cover (A : ∀ i, Shift l m i (X i)) (hv : v ∈ l.P) :
    ∃ i a, a ≤ m i ∧ v ∈ cell A i a := by
  obtain ⟨i,hz | ⟨a,ha,rfl⟩⟩ := l.cover v hv
  · exact ⟨i,0,Nat.zero_le _,mem_union_right _ (by simpa [base] using hz)⟩
  obtain ⟨ha0,han⟩ := mem_Icc.mp ha
  rcases le_or_gt a (m i) with ham | ham
  · exact ⟨i,a,ham,mem_union_right _ (base_route l i a).first⟩
  have hraw : l.f i a ∈ l.raw m i := l.mem_raw.mpr ⟨a,ham,han,rfl⟩
  rcases (A i).full _ hraw with hk | ⟨j,c,hc⟩
  · refine ⟨i,m i,le_rfl,mem_union_left _ ?_⟩
    rwa [front_top]
  have hc' := ((A i).slot (i := j) (a := c) ⟨_,hc⟩).2.1
  exact ⟨j,c,hc'.le,mem_union_left _ ((front_lower A hc').mpr ⟨i,hc⟩)⟩

private theorem cells_sub (t : Team l m F X A) (ha : a ≤ m i) :
    cell A i a ⊆ l.P ∪ H := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    exact mem_union_right _ (l.top_sub k m (portion_sub (A k) i a hk))
  by_cases he : a = 0
  · exact mem_union_left _ (l.subset i (by simpa [base,he] using h))
  have heq : v = l.f i a := by simpa [base,he] using h
  exact mem_union_left _ (heq.symm ▸ l.used i a (Nat.pos_of_ne_zero he)
    (ha.trans (t.valid i).le))

/-- Traversing a cell fixes its last vertex. Its initial vertex is the
    exposed tip at the top, or a suitable neighbor of the next higher
    position. At an unoccupied lower position the old start is kept. -/
private theorem entry (t : Team l m F X A) (i : Fin b) (a : ℕ) :
    ∃ y, a ≤ m i → Six.Route G (cell A i a) y (finish l i a) ∧
      (a = m i → y = X i) ∧ (a < m i → G.Adj (l.f i (a+1)) y) ∧
      (a < m i → (∀ k, (A k).bin i a = ∅) → y = l.f i a) := by
  by_cases ha : a ≤ m i
  · have hd := t.front_base i a ha
    have hr := base_route l i a
    rcases eq_or_lt_of_le ha with he | hlt
    · subst a
      refine ⟨X i,fun _ => ⟨?_,fun _ => rfl,fun h => (lt_irrefl _ h).elim,
        fun h => (lt_irrefl _ h).elim⟩⟩
      unfold cell
      rw [front_top] at hd ⊢
      rcases (A i).initial with ⟨h0,hx⟩ | ⟨z,hz,e⟩
      · rw [h0,empty_union,hx]
        exact hr
      exact hz.join hr hd e
    by_cases hempty : ∀ k, (A k).bin i a = ∅
    · have h0 : front A i a = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨k,hk⟩ := (front_lower A hlt).mp hv
        rw [hempty k] at hk
        exact notMem_empty _ hk
      refine ⟨l.f i a,fun _ => ⟨?_,fun h => (hlt.ne h).elim,?_,fun _ _ => rfl⟩⟩
      · rwa [cell,h0,empty_union]
      exact fun _ => ((l.path i).adj a (hlt.trans (t.valid i))).symm
    obtain ⟨k,hk⟩ := not_forall.mp hempty
    have hk' := nonempty_iff_ne_empty.mpr hk
    have he := t.front_eq hlt hk'
    obtain ⟨_,_,y,z,hy,ey,ez⟩ := (A k).active i a hk'
    refine ⟨y,fun _ => ⟨?_,fun h => (hlt.ne h).elim,fun _ => ey,
      fun _ h => (hempty h).elim⟩⟩
    unfold cell
    rw [he] at hd ⊢
    exact hy.join hr hd ez.symm
  exact ⟨X i,fun h => (ha h).elim⟩

/-- Execute all the shifts at once, retaining the fixed ends of the
    old cells, every required vertex, and all joins outside F. -/
theorem layout_with (t : Team l m F X A) :
    ∃ p : Layout G l.P (l.P ∪ H) l.seps F, (∀ i, p.stop i 0 = l.exit i) ∧ Fits l m F X A p := by
  choose start hs using t.entry
  have htop (i : Fin b) : start i (m i) = X i := (hs i (m i) le_rfl).2.1 rfl
  have hlast (i : Fin b) (a : ℕ) (ha : 0 < a) : finish l i a = l.f i a := by
    simp [finish,ha.ne']
  have hstep (i : Fin b) (a : ℕ) (ha : a < m i) :
      G.Adj (finish l i (a+1)) (start i a) := by
    rw [hlast i _ (Nat.succ_pos _)]
    exact (hs i a ha.le).2.2.1 ha
  have hjoin (i : Fin b) (hi : i+1 ∉ F) :
      G.Adj (finish l i 0) (start (i+1) (m (i+1))) := by
    rw [htop,t.back _ hi]
    exact l.enter i
  have hend (i : Fin b) : finish l i 0 ∈ l.seps :=
    mem_union_left _ (mem_image_of_mem l.exit (mem_univ i))
  let p : Layout G l.P (l.P ∪ H) l.seps F := {
    d := m
    atom := cell A
    start := start
    stop := finish l
    route := fun i a ha => (hs i a ha).1
    sep := fun _ _ ha _ _ hc hne => t.cells_apart ha hc hne
    full := fun _ hv => cells_cover A hv
    sub := fun _ _ ha => t.cells_sub ha
    edge := hstep
    join := hjoin
    ends := hend
    blocked := l.blocked }
  exact ⟨p,fun i => by simp [p,finish],rfl,htop,fun i a ha _ => hlast i a ha,
    fun i a ha => (hs i a ha.le).2.2.2 ha⟩

theorem layout (t : Team l m F X A) :
    ∃ p : Layout G l.P (l.P ∪ H) l.seps F, Fits l m F X A p := by
  obtain ⟨p,_,h⟩ := t.layout_with
  exact ⟨p,h⟩

end Wow199.Budget.Team

end

/- ShiftPack -/
section
/- Transfer a whole class to one edge or place its members separately
   at chosen edges. In either case the receiving sets are the fibers
   of a single assignment, so their disjointness is automatic. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}

theorem clique_ends {D : Finset V} (hc : K3.Clique G D)
    (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) : Six.Route G D x y := by
  have hcl : K3.Clique G (D.erase y) :=
    fun a ha b hb => hc a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  obtain ⟨z,hz⟩ := Arm.clique_rooted hcl (mem_erase.mpr ⟨hne,hx⟩)
  obtain ⟨hzy,hzD⟩ := mem_erase.mp hz.last
  have h := hz.after (notMem_erase y D) (hc _ hzD _ hy hzy)
  rwa [insert_erase hy] at h

variable {b : ℕ} [NeZero b] {H S : Finset V} {i j : Fin b} {a : ℕ}
  {l : Loom G H S b} {m : Fin b → ℕ}

theorem Shift.empty_at_base (p : Shift l m j (l.f j (m j))) (hm : l.allows m) :
    p.keep = ∅ := by
  rcases p.initial with ⟨he,_⟩ | ⟨_,hr,_⟩
  · exact he
  exact (l.away le_rfl hm j (p.keep_sub hr.first)).elim

private theorem pack_slots (hm : l.allows m) (slot : V → Fin b × ℕ)
    (active : ∀ i a, Placed l m j i a ((l.top m j).filter (fun v => slot v = (i,a)))) :
    ∃ p : Shift l m j (l.f j (m j)), p.keep = ∅ := by
  let bin := fun i a => (l.top m j).filter (fun v => slot v = (i,a))
  have feasible : Nonempty (Shift l m j (l.f j (m j))) := by
    refine ⟨⟨∅,bin,.inl ⟨rfl,rfl⟩,active,empty_subset _,
      fun _ _ => filter_subset ..,fun _ _ => disjoint_empty_left _,?_,?_⟩⟩
    · intro i a h c ne
      apply Finset.disjoint_left.mpr
      intro v hv hw
      have he := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
      obtain ⟨hi,ha⟩ := Prod.mk.inj he
      exact ne.elim (fun h => h hi) (fun h => h ha)
    intro v hv
    exact .inr ⟨(slot v).1,(slot v).2,mem_filter.mpr ⟨mem_union_left _ hv,rfl⟩⟩
  obtain ⟨p⟩ := feasible
  exact ⟨p,p.empty_at_base hm⟩

theorem transfer_one (hm : l.allows m) (hc : K3.Clique G (l.top m j))
    (hne : i ≠ j) (ha : a < m i) (hx : x ∈ l.top m j) (hy : y ∈ l.top m j)
    (hxy : x ≠ y) (ex : G.Adj (l.f i (a+1)) x) (ey : G.Adj (l.f i a) y) :
    ∃ p : Shift l m j (l.f j (m j)), p.keep = ∅ := by
  apply pack_slots hm (fun _ => (i,a))
  intro h c hn
  obtain ⟨v,hv⟩ := hn
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp hv).2
  refine ⟨hne,ha,x,y,?_,ex,ey⟩
  simpa using clique_ends hc hx hy hxy

theorem transfer_all (hm : l.allows m)
    (h : ∀ x ∈ l.top m j, ∃ i a, i ≠ j ∧ a < m i ∧
      G.Adj (l.f i (a+1)) x ∧ G.Adj (l.f i a) x)
    (only : ∀ i a, i ≠ j → a < m i → ∀ x ∈ l.top m j, ∀ y ∈ l.top m j,
      G.Adj (l.f i a) x → G.Adj (l.f i (a+1)) y → x = y) :
    ∃ p : Shift l m j (l.f j (m j)), p.keep = ∅ := by
  choose! r t diff bound left right using h
  apply pack_slots hm (fun v => (r v,t v))
  intro i a hn
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hvT,hvslot⟩ := mem_filter.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hvslot
  have hi := diff v hvT
  have ha := bound v hvT
  refine ⟨hi,ha,v,v,?_,left v hvT,right v hvT⟩
  have eq : (l.top m j).filter (fun w => (r w,t w) = (r v,t v)) = {v} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hv)
    intro w hw
    obtain ⟨hwT,hwslot⟩ := mem_filter.mp hw
    obtain ⟨hr,ht⟩ := Prod.mk.inj hwslot
    apply mem_singleton.mpr
    apply only _ _ hi ha _ hwT _ hvT _ (left v hvT)
    have := right w hwT
    rwa [hr,ht] at this
  rw [eq]
  exact Six.Route.one G v

end Wow199.Budget

end
