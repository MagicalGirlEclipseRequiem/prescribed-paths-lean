import PrescribedPaths.GapBalance

/- Road -/
section
/- Crossings without an independence hypothesis. The endpoint
   exclusions and the shortest choice only use the actual path,
   the contact set of the missed component and the tree-free
   path exchanges. -/
open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross
namespace Wow199.Alpha

structure Road {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : V)
    (p : ℕ → V) (n : ℕ) (R S Y : Finset V) : Prop where
  path : MaxLine G w p n
  sides : Sides G R S Y (Plus p n S)
  missed : ∀ z ∈ R, ¬On p n z
  onPath : ∀ s ∈ S, On p n s

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x : V}
    {p q : ℕ → V} {n i j : ℕ} {R S Y I H : Finset V}

namespace Road

omit [Fintype V] in
theorem inY (d : Road G w p n R S Y) (hon : On p n x) (hout : x ∉ S) : x ∈ Y :=
  (d.sides.cover x).resolve_right (fun h => d.missed _ (h.resolve_left hout) hon)

omit [Fintype V] in
theorem attach (d : Road G w p n R S Y) (hx : x ∈ S) : ∃ z ∈ R, G.Adj z x := by
  obtain ⟨z,hz,e⟩ := d.sides.hit x hx
  exact ⟨z,hz,e.symm⟩

omit [Fintype V] in
theorem first (d : Road G w p n R S Y) : p 0 ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  exact d.path.head (d.missed _ hz) e

omit [Fintype V] in
theorem last (d : Road G w p n R S Y) : p n ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  apply d.path.flip.head (v := z) (mt rev_on.mp (d.missed z hz))
  simpa [rev] using e

theorem pair (d : Road G w p n R S Y) (hij : i < j) (hj : j ≤ n)
    (ha : p i ∈ S) (hb : p j ∈ S) :
    i+2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)) ∧ ¬G.Adj (p (i+1)) (p (j+1)) :=
  exterior_pair_max d.path d.sides.connected d.missed hij hj (d.attach ha) (d.attach hb)

theorem reorder (d : Road G w p n R S Y) (l : Line G q n)
    (same : ∀ z, On q n z ↔ On p n z) : Road G w q n R S Y := by
  have hp := d.path.again l same
  have hm : ∀ z ∈ R, ¬On q n z := fun z hz => mt (same z).mp (d.missed z hz)
  have hon : ∀ z ∈ S, On q n z := fun z hz => (same z).mpr (d.onPath z hz)
  have first : q 0 ∉ S := by
    intro h
    obtain ⟨z,hz,e⟩ := d.attach h
    exact hp.head (hm _ hz) e
  have last : q n ∉ S := by
    intro h
    obtain ⟨z,hz,e⟩ := d.attach h
    apply hp.flip.head (v := z) (mt rev_on.mp (hm z hz))
    simpa [rev] using e
  have hh {i j : ℕ} (hij : i < j) (hj : j ≤ n) (ha : q i ∈ S) (hb : q j ∈ S) :=
    exterior_pair_max hp d.sides.connected hm hij hj (d.attach ha) (d.attach hb)
  refine ⟨hp,⟨d.sides.exterior,d.sides.connected,d.sides.hit,d.sides.split,
    d.sides.left,d.sides.right,d.sides.cover,?_,hp.plus_size hon last,?_⟩,
    hm,hon⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact d.inY ((same _).mp (hp.mem (Nat.zero_le _))) first
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp hz
    refine d.inY ((same _).mp (hp.mem hi)) ?_
    intro h
    have := (hh (Nat.lt_succ_self i) hi hs h).1
    omega
  have miss {i : ℕ} (hi : i < n) (hs : q i ∈ S) : ¬G.Adj (q 0) (q (i+1)) := by
    obtain ⟨z,hz,e⟩ := d.attach hs
    exact hp.prev (hm z hz) hi e
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · exact e.ne rfl
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp hb
    exact miss hi hs e
  obtain ⟨i,hi,hs,rfl⟩ := ahead.mp ha
  rcases mem_insert.mp hb with rfl | hb
  · exact miss hi hs e.symm
  obtain ⟨j,hj,ht,rfl⟩ := ahead.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hh h hj.le hs ht).2.2 e
  · exact e.ne rfl
  exact (hh h hi.le ht hs).2.2 e.symm

theorem reach (d : Road G w p n R S Y) (h : Reach G p n q) : Road G w q n R S Y :=
  d.reorder (h.line d.path.toLine) (fun _ => h.same)

theorem flip (d : Road G w p n R S Y) : Road G w (rev p n) n R S Y :=
  d.reach (.flip .base)

theorem rotate (d : Road G w p n R S Y) (hj : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Road G w (turn p j) n R S Y := d.reach (.rotate .base hj e)

variable {r : ℕ}

/-- At a place strictly after a separator, every tip of a run misses
    the first vertex. The separator need not be the first one. -/
theorem tip (d : Road G w p n R S Y) (hr : p r ∈ S) (hri : r < i)
    (hi : i ≤ n) (ht : i = n ∨ p (i+1) ∈ S ∨ p (i-1) ∈ S) :
    Miss G (p 0) (p i) := by
  refine ⟨d.path.ne (Nat.zero_le _) hi (by omega),?_⟩
  by_cases he : i = n
  · subst i
    intro e
    obtain ⟨q,hq,eq⟩ := (Reach.base (G := G) (p := p) (n := n)).cycle_start
      d.path.toLine e hri.le
    exact (d.reach hq).first (eq.symm ▸ hr)
  rcases ht.resolve_left he with hs | hs
  · simpa using (d.pair (j := i+1) (by omega) (by omega) hr hs).2.1
  have h : p i ∈ Plus p n S := mem_insert_of_mem (ahead.mpr
    ⟨i-1,by omega,hs,by rw [Nat.sub_add_cancel (by omega)]⟩)
  exact d.sides.stable _ (mem_insert_self ..) _ h

/-- The first vertex of any ordering agreeing on the suffix misses
    the old tips after the separator. -/
theorem fixed_tip (d : Road G w q n R S Y) (hr : p r ∈ S)
    (fix : ∀ t, r ≤ t → q t = p t) (hri : r < i) (hi : i ≤ n)
    (ht : i = n ∨ p (i+1) ∈ S ∨ p (i-1) ∈ S) :
    Miss G (q 0) (p i) := by
  rw [← fix i hri.le]
  apply tip d (r := r) (by rwa [fix r le_rfl]) hri hi
  rwa [fix (i+1) (by omega),fix (i-1) (by omega)]

theorem inside (d : Road G w p n R S Y) (hr : p r ∈ S)
    (hrj : r < j) (hj : j ≤ n) (hy : p j ∈ Y) (e : G.Adj (p 0) (p j)) :
    Inside p n Y r j := by
  have no : ¬(j = n ∨ p (j+1) ∈ S ∨ p (j-1) ∈ S) :=
    fun h => (tip d hr hrj hj h).2 e
  have hprev : p (j-1) ∉ S := fun h => no (.inr (.inr h))
  have hnext : p (j+1) ∉ S := fun h => no (.inr (.inl h))
  have lt : j < n := lt_of_le_of_ne hj (fun h => no (.inl h))
  have : j-1 ≠ r := fun h => hprev (h.symm ▸ hr)
  exact ⟨by omega,lt,d.inY (d.path.mem (by omega)) hprev,hy,
    d.inY (d.path.mem lt) hnext⟩

/-- A turn at j makes the old ends before j into starts, and leaves
    the later ends after a separator. -/
theorem predecessor (d : Road G w p n R S Y) (hr : p r ∈ S)
    (hrj : r < j) (hj : j ≤ n) (hy : p j ∈ Y) (e : G.Adj (p 0) (p j)) :
    Free G Y (Minus p n S) (p (j-1)) := by
  have h := inside d hr hrj hj hy e
  have hnot : p j ∉ S := Finset.disjoint_left.mp d.sides.left hy
  have dq := d.rotate hj e
  have hzero : turn p j 0 = p (j-1) := by simp [turn,show 0 < j by omega]
  have hs : turn p j (j-1-r) ∈ S := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-r) = r by omega]
    exact hr
  have late {t : ℕ} (ha : j ≤ t) (hb : t ≤ n)
      (ht : t = n ∨ p (t+1) ∈ S) : Miss G (p (j-1)) (p t) := by
    rw [← hzero,← show turn p j t = p t by rw [turn,ite_eq_right (by omega)]]
    apply tip dq hs (by omega) hb
    rw [show turn p j (t+1) = p (t+1) by rw [turn,ite_eq_right (by omega)]]
    exact ht.imp_right Or.inl
  refine ⟨h.prev,?_⟩
  intro z hz
  rcases minus.mp hz with rfl | ⟨t,ht,hts,rfl⟩
  · exact late hj le_rfl (.inl rfl)
  by_cases ha : j ≤ t
  · exact late ha ht.le (.inr hts)
  have hne : t+1 ≠ j := fun h => hnot (h ▸ hts)
  have a : turn p j (j-1-(t+1)) ∈ S := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-(t+1)) = t+1 by omega]
    exact hts
  have b : turn p j (j-1-(t+1)+1) = p t := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-(t+1)+1) = t by omega]
  have htip := tip dq a (Nat.lt_succ_self _) (by omega)
    (Or.inr (Or.inr (by simpa using a)))
  rwa [hzero,b] at htip

/-- Minimize among reorderings of the current support. The same
    support is needed when the path carries prescribed vertices. -/
def Minimal (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) (R S Y : Finset V) (r : ℕ) : Prop :=
  ∀ q, Road G w q n R S Y → (∀ v, On q n v ↔ On p n v) →
    ∀ a b, a < b → b ≤ n → q a ∈ S → q b ∈ Y → G.Adj (q 0) (q b) → r ≤ a

omit [Fintype V] in
theorem Minimal.transfer (mn : Minimal G w p n R S Y r)
    (same : ∀ v, On q n v ↔ On p n v) : Minimal G w q n R S Y r :=
  fun u d eq => mn u d (fun v => (eq v).trans (same v))

omit [Fintype V] in
theorem select_support (d : Road G w p n R S Y) (h : Crossing G p n S) :
    ∃ q r j, Road G w q n R S Y ∧ First q n S r ∧
      Minimal G w q n R S Y r ∧ Contact G q n Y r j (q 0) ∧ (∀ v, On q n v ↔ On p n v) := by
  classical
  let P := fun a => ∃ q b, Road G w q n R S Y ∧ (∀ v, On q n v ↔ On p n v) ∧
    q a ∈ S ∧ Contact G q n Y a b (q 0)
  have hex : ∃ a, P a := by
    obtain ⟨a,b,hab,hb,ha,hs,e⟩ := h
    exact ⟨a,p,b,d,fun _ => Iff.rfl,ha,hab,hb,d.inY (d.path.mem hb) hs,e⟩
  let r := Nat.find hex
  have hr : P r := Nat.find_spec hex
  obtain ⟨q,j,dq,same,hs,hj⟩ := hr
  have min : Minimal G w q n R S Y r :=
    fun u du sub a b hab hb ha hy e => Nat.find_min' hex
      ⟨u,b,du,fun v => (sub v).trans (same v),ha,hab,hb,hy,e⟩
  have pos : 0 < r := Nat.pos_of_ne_zero (fun e => dq.first (e ▸ hs))
  refine ⟨q,r,j,dq,⟨pos,hj.later.le.trans hj.le,hs,?_⟩,min,hj,same⟩
  intro a ha hsa
  exact ha.not_ge (min q dq (fun _ => Iff.rfl) a j (ha.trans hj.later) hj.le hsa hj.mem hj.edge)

omit [Fintype V] in
theorem select_cross (d : Road G w p n R S Y) (h : Crossing G p n S) :
    ∃ q r j, Road G w q n R S Y ∧ First q n S r ∧
      Minimal G w q n R S Y r ∧ Contact G q n Y r j (q 0) := by
  obtain ⟨q,r,j,dq,f,mn,hj,_⟩ := d.select_support h
  exact ⟨q,r,j,dq,f,mn,hj⟩

end Road
end Wow199.Alpha


namespace Wow199.Alpha.Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p q : ℕ → V} {n r i j a : ℕ} {w x y : V} {R S Y : Finset V}

omit [Fintype V] in
theorem part_sub (d : Road G w p n R S Y) (f : First p n S r) :
    run p r ⊆ Y := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := f.index hv
  exact d.inY (d.path.mem (hi.le.trans f.le)) (f.early _ hi)

/-- Every edge from the initial vertex across a separator has to
    land beyond the first r positions after it. Turning at the edge
    makes the deleted edge into the next crossing. -/
theorem Minimal.distance (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (ha : p a ∈ S) (lt : a < j) (le : j ≤ n) (hy : p j ∈ Y)
    (e : G.Adj (p 0) (p j)) : a+r < j := by
  have dq := d.rotate le e
  have rt : turn p j (j-1-a) ∈ S := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-a) = a by omega]
    exact ha
  have y : turn p j j ∈ Y := by simpa [turn] using hy
  have h : G.Adj (turn p j 0) (turn p j j) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,turn,ite_eq_right (Nat.lt_irrefl _)]
    simpa [Nat.sub_add_cancel (show 0 < j by omega)] using d.path.adj (j-1) (by omega)
  have same : Reach G p n (turn p j) := .rotate .base le e
  have := mn _ dq (fun _ => same.same) _ _ (by omega : j-1-a < j) le rt y h
  omega

theorem Minimal.block (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (dq : Road G w q n R S Y) (same : ∀ v, On q n v ↔ On p n v) (hr : r < j) (hj : j ≤ n)
    (f : First p n S r) (back : ∀ i, i ≤ r → q (j-1-i) = p i) :
    ¬Hits G (q 0) (run p r) := by
  rintro ⟨v,hv,e⟩
  obtain ⟨i,hi,rfl⟩ := f.index hv
  have sep : q (j-1-r) ∈ S := by rw [back _ le_rfl]; exact f.sep
  have y : q (j-1-i) ∈ Y := by rw [back _ hi.le]; exact d.part_sub f hv
  rw [← back _ hi.le] at e
  have := (mn.transfer same).distance dq sep (by omega : j-1-r < j-1-i) (by omega) y e
  omega

theorem local_order (d : Road G w p n R S Y) (f : First p n S r)
    (h : LeftReach G p r q) :
    Road G w q n R S Y ∧ First q n S r ∧ run q r = run p r := by
  have eq : run q r = run p r := by
    have := ShortHead.front_same h (ShortHead.line_part d.path.toLine f.le)
    rwa [ShortHead.front_block f.pos,ShortHead.front_block f.pos] at this
  refine ⟨d.reach ((h.extend f.le .base).reach .base),⟨f.pos,f.le,by rw [h.last]; exact f.sep,?_⟩,eq⟩
  intro i hi hS
  have mem : q i ∈ run q r := block_mem (Nat.zero_le _) (by omega)
  rw [eq] at mem
  exact Finset.disjoint_left.mp d.sides.left (d.part_sub f mem) hS

end Wow199.Alpha.Road
namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n r i j : ℕ} {w : V} {R S Y : Finset V}

/-- The old tips outside the first run. -/
def remaining (p : ℕ → V) (n : ℕ) (S : Finset V) (r : ℕ) : Finset V :=
  (Minus p n S).erase (p (r-1))

/-- Indices of all actual contacts of the initial rotation family
    with ordinary vertices after the first separator. -/
noncomputable def chances (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (Y : Finset V)
    (r : ℕ) : Finset ℕ := by
  classical
  exact (Ioc r n).filter fun j => p j ∈ Y ∧ Hits G (p j) (moving G p r)

theorem mem_chances : j ∈ chances G p n Y r ↔
    r < j ∧ j ≤ n ∧ p j ∈ Y ∧ Hits G (p j) (moving G p r) := by
  classical
  simp only [chances,mem_filter,mem_Ioc,and_assoc]

noncomputable def sent (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (Y : Finset V)
    (r : ℕ) : Finset V := (chances G p n Y r).image fun j => p (j-1)

theorem in_sent {x : V} : x ∈ sent G p n Y r ↔
    ∃ j ∈ chances G p n Y r, p (j-1) = x := mem_image

theorem move_inside (d : Road G w p n R S Y) (f : First p n S r) :
    moving G p r ⊆ run p r := by
  have sub := ShortHead.moving_front (ShortHead.line_part d.path.toLine f.le) f.pos
  rwa [ShortHead.front_block f.pos] at sub

end Wow199.Alpha.Road

end

/- SecondTip -/
section
/- After turning at a contact, the old earlier terminals become
   successors of roots. A contact with an old later terminal would
   close an initial interval into a circuit. Opening it at an earlier
   root and attaching the unused suffix via the universal vertex gives
   a route between roots. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha

/-- A terminal preceding a root cannot close a circuit through an
    earlier root. The route from the later root visits the suffix,
    the universal vertex, and then the opened circuit. -/
theorem gate_later_tip {V : Type} [DecidableEq V] {F : SimpleGraph V}
    {q : ℕ → V} {n a i : ℕ} {T W : Finset V}
    (l : Line F q n)
    (g : Gate (K3.plus F) (rise q) (n+1) (insert none (T.image some)) (W.image some))
    (ai : a ≤ i) (hi : i < n) (ha : q a ∈ T) (ht : q (i+1) ∈ T) :
    ¬F.Adj (q 0) (q i) := by
  intro close
  have cycle : Circuit F q i := ⟨ShortHead.line_part l hi.le,close.symm⟩
  obtain ⟨r,cr,finish,same,_⟩ := cycle.cut (show On q i (q a) from ⟨a,ai,rfl⟩)
  let A := block (rise q) (i+2) (n+1)
  let B := block (rise r) 0 (i+1)
  have memB (v : Option V) : v ∈ B ↔ On (rise q) (i+1) v := by
    have eq : v ∈ B ↔ On (rise r) (i+1) v := by
      refine ⟨block_on le_rfl,?_⟩
      rintro ⟨j,hj,rfl⟩
      exact block_mem (Nat.zero_le _) hj
    rw [eq]
    cases v with
    | none => exact ⟨fun _ => ⟨0,Nat.zero_le _,rfl⟩,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
    | some v => rw [on_rise_some,on_rise_some,same]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v av bv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp av
    obtain ⟨lo,up⟩ := mem_Icc.mp hj
    obtain ⟨t,ti,eq⟩ := (memB _).mp bv
    have := g.inj (by omega) up eq
    omega
  have suffix : Six.Route (K3.plus F) A (some (q (i+1))) (some (q n)) :=
    block_route g.toLine (by omega) le_rfl
  have front : Six.Route (K3.plus F) B none (some (q a)) := by
    rw [← finish]
    exact block_route (rise_circuit cr.toLine).toLine (Nat.zero_le _) le_rfl
  have both := suffix.join front dis trivial
  apply g.no_route (mem_insert_of_mem (mem_image_of_mem _ ht))
    (mem_insert_of_mem (mem_image_of_mem _ ha)) both
  · rintro v ⟨j,hj,rfl⟩
    by_cases low : j ≤ i+1
    · exact mem_union_right _ ((memB _).mpr ⟨_,low,rfl⟩)
    exact mem_union_left _ (block_mem (by omega) hj)
  intro v hv
  left
  rcases mem_union.mp hv with av | bv
  · exact block_on le_rfl av
  obtain ⟨j,hj,rfl⟩ := (memB v).mp bv
  exact ⟨j,by omega,rfl⟩

/-- A single turn suffices. Only the gate of the turned order is used.
    In fact all old terminals are excluded, including the last vertex
    whether or not it lies in the active region. -/
theorem second_tip_all {V : Type} [DecidableEq V] [Fintype V] {F : SimpleGraph V}
    {p : ℕ → V} {n a j : ℕ} {T W : Finset V}
    (hp : Line F p n) (root : ∀ q, Reach F p n q → q 0 ∉ T)
    (turned : Gate (K3.plus F) (rise (turn p j)) (n+1)
      (insert none (T.image some)) (W.image some))
    (room : 0 < a ∧ a < j-1) (le : j ≤ n) (hs : p a ∈ T) (out : p j ∉ T)
    (hit : F.Adj (p 0) (p j)) :
    Apart F {p (j-1)} (Minus p n T) := by
  have reach : Reach F p n (turn p j) := .rotate .base le hit
  have first : turn p j 0 = p (j-1) := by rw [turn,ite_eq_left (by omega),Nat.sub_zero]
  have early : turn p j (j-1-a) ∈ T := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-a) = a by omega]
    exact hs
  have late {i : ℕ} (ji : j ≤ i) (hi : i ≤ n)
      (ht : i = n ∨ p (i+1) ∈ T) : ¬F.Adj (p (j-1)) (p i) := by
    rw [← first,← show turn p j i = p i by rw [turn,ite_eq_right (by omega)]]
    rcases hi.eq_or_lt with rfl | lt
    · intro edge
      obtain ⟨q,hq,eq⟩ := reach.cycle_start hp edge (show j-1-a ≤ i by omega)
      exact root _ hq (eq.symm ▸ early)
    apply gate_later_tip (reach.line hp) turned (by omega) lt early
    rw [turn,ite_eq_right (by omega)]
    exact ht.resolve_left lt.ne
  have noRoot : ∀ x ∈ ends F p n, x ∉ T := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
    exact root _ hq
  constructor
  · apply Finset.disjoint_singleton_left.mpr
    intro hm
    rcases minus.mp hm with eq | ⟨i,hi,si,eq⟩
    · exact line_ne hp (by omega) le_rfl (by omega) eq
    have := hp.inj hi.le (by omega) eq
    exact out ((show i+1 = j by omega) ▸ si)
  intro x hx y hy edge
  obtain rfl := mem_singleton.mp hx
  rcases minus.mp hy with rfl | ⟨i,hi,si,rfl⟩
  · exact late le le_rfl (.inl rfl) edge
  by_cases ji : j ≤ i
  · exact late ji hi.le (.inr si) edge
  have ne : i+1 ≠ j := fun eq => out (eq ▸ si)
  have pivot : F.Adj (turn p j 0) (turn p j (j-1-i)) := by
    rw [first,turn,ite_eq_left (by omega),show j-1-(j-1-i) = i by omega]
    exact edge
  have en := reach.prev_mem (by omega) pivot
  rw [turn,ite_eq_left (by omega),show j-1-(j-1-i-1) = i+1 by omega] at en
  exact noRoot _ en si

theorem second_tip {V : Type} [DecidableEq V] [Fintype V] {F : SimpleGraph V}
    {p : ℕ → V} {n a j : ℕ} {T W : Finset V}
    (hp : Line F p n) (root : ∀ q, Reach F p n q → q 0 ∉ T)
    (gate : ∀ q, Reach F p n q → Gate (K3.plus F) (rise q) (n+1)
      (insert none (T.image some)) (W.image some))
    (start : p 0 ∈ W) (ha : a < j) (le : j ≤ n) (hs : p a ∈ T)
    (hj : p j ∈ W) (pre : p (j-1) ∈ W) (hit : F.Adj (p 0) (p j)) :
    Apart F {p (j-1)} (Minus p n T ∩ W) := by
  have out {v : V} (h : v ∈ W) : v ∉ T := fun m =>
    Finset.disjoint_left.mp (gate p .base).split (mem_image_of_mem some h)
      (mem_insert_of_mem (mem_image_of_mem _ m))
  have pos : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact out start hs)
  have room : a < j-1 := lt_of_le_of_ne (by omega) (fun e => out pre (e ▸ hs))
  have h := second_tip_all hp root (gate _ (.rotate .base le hit))
    ⟨pos,room⟩ le hs (out hj) hit
  exact ⟨h.1.mono_right inter_subset_left,fun x hx y hy => h.2 x hx y (mem_inter.mp hy).1⟩

end Wow199.Alpha

end

/- ManyRoots -/
section
/- Freeze the first run and declare a set of further real vertices
   to be roots. The route obstruction is supplied separately. The
   counting statements use only the placement of the roots. -/

open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

structure ExtraRoots {V : Type} [DecidableEq V] (p : ℕ → V) (n : ℕ)
    (S Y U : Finset V) (r : ℕ) : Prop where
  sub : U ⊆ Y \ run p r
  onPath : ∀ v ∈ U, On p n v
  last : p n ∉ U
  gap : ∀ i, i < n → p i ∈ S ∪ U → p (i+1) ∉ S ∪ U

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x : V}
  {p : ℕ → V} {n r i : ℕ} {R S Y U : Finset V}

theorem run_index (d : Road G w p n R S Y) (f : First p n S r)
    (hi : i ≤ n) : p i ∈ run p r ↔ i < r := by
  refine ⟨?_,fun h => f.mem h⟩
  intro hx
  obtain ⟨j,hj,eq⟩ := f.index hx
  exact d.path.inj (hj.le.trans f.le) hi eq ▸ hj

/-- The two permitted doors at the first run are enough to close
    the lifted line. -/
theorem closed_run (d : Road G w p n R S Y) (f : First p n S r) :
    Circuit (mask G (run p r) (p r)) (rise p) (n+1) := by
  have l := rise_circuit d.path.toLine
  refine ⟨⟨l.inj,?_⟩,l.close,fun _ => mem_insert_self ..,by simp [rise]⟩
  intro i hi
  refine ⟨l.adj i hi,?_,?_⟩
  · cases i with
    | zero => simp [rise]
    | succ i =>
      have step : p i ∈ run p r → p (i+1) = p r ∨ p (i+1) ∈ run p r := by
        rw [d.run_index f (by omega),d.run_index f (by omega)]
        intro h
        rcases lt_or_eq_of_le (show i+1 ≤ r from h) with lt | eq
        · exact .inr lt
        exact .inl (congrArg p eq)
      simpa [rise,doors] using step
  cases i with
  | zero => exact fun _ => mem_insert_self ..
  | succ i =>
    have step : p (i+1) ∈ run p r → p i = p r ∨ p i ∈ run p r := by
      rw [d.run_index f (by omega),d.run_index f (by omega)]
      omega
    simpa [rise,doors] using step

/-- Reversal starting at the universal vertex is a cyclic shift of
    reversal starting at the last real vertex. -/
theorem closed_rev_run (d : Road G w p n R S Y) (f : First p n S r) :
    Circuit (mask G (run p r) (p r)) (rise (rev p n)) (n+1) := by
  have l := d.closed_run f
  refine ⟨⟨(rise_circuit d.path.flip.toLine).inj,?_⟩,?_⟩
  · intro i hi
    cases i with
    | zero => simpa [rise,rev] using l.close.symm
    | succ i =>
      have e := (l.adj (n-(i+1)+1) (by omega)).symm
      simp only [rise] at e
      rw [show n-(i+1)+1 = n-i by omega] at e
      exact e
  simpa [rise,rev] using (l.adj 0 (by omega)).symm

namespace ExtraRoots

theorem first (a : ExtraRoots p n S Y U r) (f : First p n S r) : First p n (S ∪ U) r := by
  refine ⟨f.pos,f.le,mem_union_left _ f.sep,?_⟩
  intro i hi h
  exact (mem_union.mp h).elim (f.early _ hi) (fun hu => (mem_sdiff.mp (a.sub hu)).2 (f.mem hi))

theorem label_on (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (hx : x ∈ S ∪ U) : On p n x :=
  (mem_union.mp hx).elim (d.onPath x) (a.onPath x)

theorem not_last (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y) : p n ∉ S ∪ U :=
  fun h => (mem_union.mp h).elim d.last a.last

theorem disjoint (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y) :
    Disjoint S U := Finset.disjoint_left.mpr
  (fun _ hs hu => Finset.disjoint_left.mp d.sides.left (mem_sdiff.mp (a.sub hu)).1 hs)

theorem root_out (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    Disjoint (insert none ((S ∪ U).image some)) ((run p r).image some) := by
  apply Finset.disjoint_left.mpr
  intro z hz hQ
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hQ
  have h : v ∈ S ∪ U := by simpa using hz
  rcases mem_union.mp h with hs | hu
  · exact Finset.disjoint_left.mp d.sides.left (d.part_sub f hv) hs
  exact (mem_sdiff.mp (a.sub hu)).2 hv

theorem region_out (_a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y) :
    Disjoint ((Y \ (run p r ∪ U)).image some) (insert none ((S ∪ U).image some)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  have h : v ∈ S ∪ U := by simpa using hr
  obtain ⟨hy,out⟩ := mem_sdiff.mp hv
  exact (mem_union.mp h).elim (Finset.disjoint_left.mp d.sides.left hy)
    (fun hu => out (mem_union_right _ hu))

theorem no_none (_a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y) (f : First p n S r)
    {v : Option V} (hv : v ∈ (Y \ (run p r ∪ U)).image some) :
    ¬Arc (rise p) (n+1) none v := by
  intro e
  have first : Arc (rise p) (n+1) none (some (p 0)) := .inl ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩
  obtain rfl := (d.closed_run f).out_eq e first
  have hm : p 0 ∈ Y \ (run p r ∪ U) := by simpa using hv
  exact (mem_sdiff.mp hm).2 (mem_union_left _ (f.mem f.pos))

theorem no_s (_a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y) (f : First p n S r)
    {v : Option V} (hv : v ∈ (Y \ (run p r ∪ U)).image some) :
    ¬Arc (rise p) (n+1) v (some (p r)) := by
  intro e
  have := f.pos
  have := f.le
  have step : Arc (rise p) (n+1) (some (p (r-1))) (some (p r)) := by
    refine .inl ⟨r-1+1,by omega,rfl,?_⟩
    exact congrArg some (by rw [Nat.sub_add_cancel f.pos])
  rw [(d.closed_run f).in_eq e step] at hv
  have hm : p (r-1) ∈ Y \ (run p r ∪ U) := by simpa using hv
  exact (mem_sdiff.mp hm).2 (mem_union_left _ (f.mem (by omega)))

/-- Freeze the initial interval, retaining both of its doors in the
    graph. The active region excludes the interval and all new roots. -/
theorem chamber (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r)
    (blocked : ∀ {A : Finset (Option V)} {x z : Option V},
      base p n ⊆ A → A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some →
      x ∈ insert none ((S ∪ U).image some) → z ∈ insert none ((S ∪ U).image some) →
      Six.Route (mask G (run p r) (p r)) A x z → False) :
    Gate (mask G (run p r) (p r)) (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((Y \ (run p r ∪ U)).image some) := by
  refine ⟨d.closed_run f,a.region_out d,?_,?_⟩
  · intro x hx z hz e
    cases z with
    | none => exact .inr (mem_insert_self ..)
    | some v =>
      by_cases hv : v ∈ S ∪ U
      · exact .inr (mem_insert_of_mem (mem_image_of_mem _ hv))
      have noS : v ∉ S := fun h => hv (mem_union_left _ h)
      have hy := d.inY (on_rise_some.mp hz) noS
      refine .inl (mem_image_of_mem some (mem_sdiff.mpr ⟨hy,?_⟩))
      intro hit
      have hQ := (mem_union.mp hit).resolve_right (fun hu => hv (mem_union_right _ hu))
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have door := e.2.2 (mem_image_of_mem _ hQ)
      have h : u = p r ∨ u ∈ run p r := by simpa [doors] using door
      obtain ⟨hu,out⟩ := mem_sdiff.mp hu
      have eq := h.resolve_right (fun mem => out (mem_union_left _ mem))
      exact Finset.disjoint_left.mp d.sides.left hu (eq.symm ▸ f.sep)
  intro q m l cover allow hx hy
  apply blocked (A := (lineList q m).toFinset) _ _ hx hy
    ⟨_,lineList_path l,rfl,lineList_ends ..⟩
  · exact fun _ hz => List.mem_toFinset.mpr (mem_lineList.mpr (cover _ (mem_base.mp hz)))
  intro z hz
  exact mem_union.mpr ((allow _ (mem_lineList.mp (List.mem_toFinset.mp hz))).imp_left mem_base.mpr)

/-- The same route obstruction works after reversing the real line.
    In this order none still occurs at position zero. -/
theorem reverse_chamber (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r)
    (blocked : ∀ {A : Finset (Option V)} {x z : Option V},
      base p n ⊆ A → A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some →
      x ∈ insert none ((S ∪ U).image some) → z ∈ insert none ((S ∪ U).image some) →
      Six.Route (mask G (run p r) (p r)) A x z → False) :
    Gate (mask G (run p r) (p r)) (rise (rev p n)) (n+1)
      (insert none ((S ∪ U).image some)) ((Y \ (run p r ∪ U)).image some) := by
  have g := a.chamber d f blocked
  have same (v : Option V) : On (rise (rev p n)) (n+1) v ↔ On (rise p) (n+1) v := by
    cases v with
    | none => exact ⟨fun _ => ⟨0,Nat.zero_le _,rfl⟩,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
    | some v => rw [on_rise_some,on_rise_some,rev_on]
  refine ⟨d.closed_rev_run f,g.split,?_,?_⟩
  · exact fun x hx y hy => g.border _ hx _ ((same y).mp hy)
  intro q m l cover allow
  exact g.blocked q m l (fun v hv => cover _ ((same v).mpr hv))
    (fun v hv => (allow _ hv).imp_left (same v).mp)

/-- The vertices of the line in the active region are precisely the
    positions beyond the first run which are not real roots. -/
theorem in_region (_a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) (hi : i ≤ n) :
    p i ∈ Y \ (run p r ∪ U) ↔ r ≤ i ∧ p i ∉ S ∪ U := by
  rw [mem_sdiff,mem_union,d.run_index f hi,mem_union]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨le_of_not_gt (fun lt => h (.inl lt)),
      fun m => m.elim (Finset.disjoint_left.mp d.sides.left hy) (fun hu => h (.inr hu))⟩
  rintro ⟨ri,out⟩
  exact ⟨d.inY (d.path.mem hi) (fun hs => out (.inl hs)),
    fun m => m.elim ri.not_gt (fun hu => out (.inr hu))⟩

/-- All real roots contribute a successor, while the successor of
    the universal vertex belongs to the frozen run. -/
theorem starts (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    Plus p n (S ∪ U) ∩ (Y \ (run p r ∪ U)) = Ahead p n (S ∪ U) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact (mem_insert.mp hx).resolve_left (fun e =>
      (mem_sdiff.mp hy).2 (mem_union_left _ (e.symm ▸ f.mem f.pos)))
  intro x hx
  refine mem_inter.mpr ⟨mem_insert_of_mem hx,?_⟩
  obtain ⟨i,hi,hs,rfl⟩ := ahead.mp hx
  exact (a.in_region d f hi).mpr
    ⟨Nat.le_succ_of_le ((a.first f).ge hs),a.gap i hi hs⟩

theorem count (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    (openers (rise p) (n+1) (insert none ((S ∪ U).image some))
      ((Y \ (run p r ∪ U)).image some)).card = (S ∪ U).card := by
  rw [openers_rise,card_image_of_injective _ (Option.some_injective V),a.starts d f]
  exact d.path.ahead_size (fun _ h => a.label_on d h) (a.not_last d)

/-- The terminal tip of the frozen run is the only lost predecessor.
    The predecessor of the universal vertex contributes the final
    real vertex of the original ordering. -/
theorem finishes (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    Minus p n (S ∪ U) ∩ (Y \ (run p r ∪ U)) =
      (Minus p n (S ∪ U)).erase (p (r-1)) := by
  have := f.pos
  apply Subset.antisymm
  · intro x hx
    obtain ⟨mx,hy⟩ := mem_inter.mp hx
    refine mem_erase.mpr ⟨?_,mx⟩
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_union_left _ (f.mem (by omega)))
  intro x hx
  obtain ⟨ne,mx⟩ := mem_erase.mp hx
  refine mem_inter.mpr ⟨mx,?_⟩
  rcases minus.mp mx with rfl | ⟨i,hi,root,rfl⟩
  · exact (a.in_region d f le_rfl).mpr ⟨f.le,a.not_last d⟩
  have ri := (a.first f).ge root
  have ij : i ≠ r-1 := fun e => ne (congrArg p e)
  exact (a.in_region d f hi.le).mpr ⟨by omega,fun h => a.gap _ hi h root⟩

theorem reverse_count (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    (openers (rise (rev p n)) (n+1) (insert none ((S ∪ U).image some))
      ((Y \ (run p r ∪ U)).image some)).card = (S ∪ U).card := by
  have start := a.first f
  have size := d.path.minus_size (s := S ∪ U) (fun _ h => a.label_on d h)
    (start.early _ start.pos)
  have terminal : p (r-1) ∈ Minus p n (S ∪ U) := by
    have := f.pos
    have := f.le
    exact minus.mpr (.inr ⟨r-1,by omega,by rw [Nat.sub_add_cancel f.pos]; exact start.sep,rfl⟩)
  rw [openers_rise,card_image_of_injective _ (Option.some_injective V)]
  change (Minus p n (S ∪ U) ∩ (Y \ (run p r ∪ U))).card = _
  rw [a.finishes d f,card_erase_of_mem terminal,size,Nat.add_sub_cancel]

/-- The equality also holds for the reversed circuit returned by the
    general gate reversal operation. -/
theorem closer_count (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    (openers (rev (rise p) (n+1)) (n+1) (insert none ((S ∪ U).image some))
      ((Y \ (run p r ∪ U)).image some)).card = (S ∪ U).card := by
  rw [closers_rise]
  have h := a.reverse_count d f
  rw [openers_rise] at h
  exact h

end ExtraRoots
end Wow199.Alpha.Road

end

/- BackThrough -/
section
/- Reinsert the initial run immediately after its original separator,
   in reverse order, between two given pieces of a covering path. -/
open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {w v t z : V} {p : ℕ → V} {n r : ℕ} {R S Y : Finset V}
    {L H : Finset (Option V)}

private theorem plain_left (a : Six.Route (K3.plus G) L (some v) (some z))
    (absent : none ∉ L) :
    ∃ l : List V, K3.PathList G l ∧ l.head? = some v ∧ l.getLast? = some z ∧
      ∀ x, x ∈ l.toFinset ↔ some x ∈ L := by
  obtain ⟨l,hl,rfl,hv,hz⟩ := a
  obtain ⟨q,rfl⟩ := K3.CoverProof.list_eq_map_some l (mt List.mem_toFinset.mpr absent)
  refine ⟨q,K3.CoverProof.pathList_of_map_some G q hl,?_,?_,?_⟩
  · simpa [List.head?_map] using hv
  · simpa [List.getLast?_map] using hz
  intro x
  simp

private theorem plain_right (b : Six.Route (K3.plus G) H (some t) none) :
    ∃ l : List V, K3.PathList G l ∧ l.head? = some t ∧
      ∀ x, x ∈ l.toFinset ↔ some x ∈ H := by
  obtain ⟨l,hl,rfl,ht,hz⟩ := b
  have eq : l.dropLast ++ [none] = l := List.dropLast_append_getLast? none hz
  have ht' : some t ∈ l.dropLast := List.mem_dropLast_of_mem_of_ne_getLast?
    (List.mem_of_mem_head? ht) (by simp [hz])
  have no : none ∉ l.dropLast := by
    have nd := hl.2.1
    rw [← eq,List.nodup_append] at nd
    exact fun h => nd.2.2 none h none (by simp) rfl
  have path : K3.PathList (K3.plus G) l.dropLast :=
    ⟨List.ne_nil_of_mem ht',hl.2.1.sublist (List.dropLast_sublist l),hl.2.2.dropLast⟩
  obtain ⟨q,hq⟩ := K3.CoverProof.list_eq_map_some l.dropLast no
  rw [← hq] at path eq
  have head : (q.map some).head? = some (some t) := by
    rw [← eq,List.head?_append] at ht
    rcases q with _ | ⟨u,q⟩
    · simp at ht
    exact ht
  refine ⟨q,K3.CoverProof.pathList_of_map_some G q path,?_,?_⟩
  · simpa [List.head?_map] using head
  intro x
  rw [← eq]
  simp

private theorem initial_size {m : ℕ} (l : Line G p n) (le : m ≤ n) :
    (block p 0 m).card = m+1 := by
  have inj : Set.InjOn p (↑(Icc 0 m) : Set ℕ) :=
    fun _ hi _ hj => l.inj ((mem_Icc.mp hi).2.trans le) ((mem_Icc.mp hj).2.trans le)
  rw [block,card_image_of_injOn inj,Nat.card_Icc]
  omega

variable [Fintype V]

/-- Covering the old vertices forces exact equality by longestness.
    Keep the indices of the input list in the resulting road. -/
private theorem covering_order (d : Road G w p n R S Y) {l : List V}
    (hl : K3.PathList G l) (cover : block p 0 n ⊆ l.toFinset) :
    ∃ q, Road G w q n R S Y ∧ (∀ v, On q n v ↔ On p n v) ∧ l.length = n+1 ∧
      ∀ i (hi : i < l.length), q i = l[i] := by
  obtain ⟨a,b,t,ht,hpath⟩ := K3.pathList_to_walk hl
  have line : Line G t.getVert t.length :=
    ⟨fun _ _ i j => hpath.getVert_injOn i j,fun _ h => t.adj_getVert_succ h⟩
  have mem (x : V) : On t.getVert t.length x ↔ x ∈ l.toFinset := by
    rw [List.mem_toFinset,← ht,Walk.mem_support_iff_exists_getVert]
    simp only [On,and_comm]
  have up : t.length ≤ n := by
    apply d.path.limit line
    rintro _ ⟨i,hi,rfl⟩
    exact (mem _).mpr (cover (block_mem (Nat.zero_le _) hi))
  have len : l.length = t.length+1 := by rw [← ht,Walk.length_support]
  have size := card_le_card cover
  rw [initial_size d.path.toLine le_rfl,List.toFinset_card_of_nodup hl.2.1] at size
  have eq : t.length = n := by omega
  have same : block p 0 n = l.toFinset := eq_of_subset_of_card_le cover (by
    rw [initial_size d.path.toLine le_rfl,List.toFinset_card_of_nodup hl.2.1]
    omega)
  have ho (x : V) : On t.getVert n x ↔ On p n x := by
    rw [← eq,mem,← same,eq]
    exact ⟨block_on le_rfl,fun ⟨i,hi,e⟩ => e ▸ block_mem (Nat.zero_le i) hi⟩
  rw [eq] at line
  refine ⟨_,d.reorder line ho,ho,by omega,?_⟩
  intro i hi
  have hi' : i < t.support.length := by rwa [ht]
  rw [← t.support_getElem_eq_getVert hi']
  simp only [ht]

/-- Traversing the whole old first run from its separator towards a
    moving contact puts every vertex of the run within r steps of that
    separator. Minimality rules out a contact from the new first vertex. -/
theorem Minimal.joined (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) {L H : Finset (Option V)} {v t : V}
    (cover : base p n ⊆ L ∪ (run p r).image some ∪ H)
    (left : Disjoint L ((run p r).image some))
    (right : Disjoint H ((run p r).image some)) (sep : Disjoint L H)
    (a : Six.Route (K3.plus G) L (some v) (some (p r)))
    (b : Six.Route (K3.plus G) H (some t) none)
    (hit : Hits G t (moving G p r)) : ¬Hits G v (run p r) := by
  obtain ⟨l,hl,head,stop,ml⟩ := plain_left a (Finset.disjoint_right.mp sep b.last)
  obtain ⟨u,hu,start,mu⟩ := plain_right b
  obtain ⟨z,hz,edge⟩ := hit
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hz
  obtain ⟨dq,_,eq⟩ := d.local_order f hq
  have pos := f.pos
  have path : Six.Route G (run p r) (q (r-1)) (q 0) := by
    rw [← eq]
    exact (block_route dq.path.toLine (Nat.zero_le _) (by have := f.le; omega)).back
  obtain ⟨m,hm,em,first,last⟩ := path
  have step : G.Adj (p r) (q (r-1)) := by
    have e := (dq.path.adj (r-1) (by have := f.le; omega)).symm
    rwa [Nat.sub_add_cancel pos,hq.last] at e
  have lm : Disjoint l.toFinset m.toFinset := by
    rw [em]
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp left ((ml x).mp hx) (mem_image_of_mem _ hy)
  have lu : Disjoint l.toFinset u.toFinset :=
    Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp sep ((ml x).mp hx) ((mu x).mp hy)
  have um : Disjoint u.toFinset m.toFinset := by
    rw [em]
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp right ((mu x).mp hx) (mem_image_of_mem _ hy)
  have startPath := K3.pathList_append hl hm lm stop first step
  have endMid : (l ++ m).getLast? = some (q 0) := by rw [List.getLast?_append,last]; rfl
  have total := K3.pathList_append startPath hu
    (by rw [List.toFinset_append]; exact disjoint_union_left.mpr ⟨lu,um.symm⟩)
    endMid start edge.symm
  have full : Wow190.block p 0 n ⊆ (l ++ m ++ u).toFinset := by
    intro x hx
    have h := cover (mem_insert_of_mem (mem_image_of_mem some hx))
    rw [List.toFinset_append,List.toFinset_append,em,mem_union,mem_union,ml,mu]
    simpa only [mem_union,mem_image,Option.some.injEq,exists_eq_right] using h
  obtain ⟨g,dg,same,length,atPos⟩ := covering_order d total full
  have lpos := List.length_pos_iff.mpr hl.1
  have mlen : m.length = r := by
    rw [← List.toFinset_card_of_nodup hm.2.1,em,run,initial_size d.path.toLine
      (by have := f.le; omega)]
    omega
  simp only [List.length_append] at length
  have onLeft (i : ℕ) (hi : i < l.length) : g i = l[i] := by
    rw [atPos _ (by simp only [List.length_append]; omega),
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_left hi]
  have zero : g 0 = v := by
    rw [onLeft 0 lpos]
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem lpos,Option.some.injEq] using head
  have cut : g (l.length-1) ∈ S := by
    have hi : l.length-1 < l.length := by omega
    have e : l[l.length-1] = p r := by
      simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hi,Option.some.injEq] using stop
    rw [onLeft _ hi,e]
    exact f.sep
  rintro ⟨x,hx,ex⟩
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (em.symm ▸ hx))
  have here : g (l.length+j) = x := by
    rw [atPos _ (by simp only [List.length_append]; omega),
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simpa using ej
  have y : g (l.length+j) ∈ Y := by rw [here]; exact d.part_sub f hx
  have e : G.Adj (g 0) (g (l.length+j)) := by rwa [zero,here]
  have := (mn.transfer same).distance dg cut (by omega : l.length-1 < l.length+j) (by omega) y e
  omega

end Wow199.Alpha.Road

end

/- BroadTips -/
section
/- Possible tips of traversals of the first run, with neither endpoint
   prescribed. In the universal extension a later terminal cannot touch
   such a tip, since joining there would expose the first separator. -/
open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {w x y z : V} {p q : ℕ → V} {n r i j : ℕ} {R S Y T : Finset V}

/-- All possible ends of spanning paths of the first run. -/
noncomputable def loose (G : SimpleGraph V) (p : ℕ → V) (r : ℕ) : Finset V := by
  classical
  exact (run p r).filter (fun v => ∃ y, Six.Route G (run p r) v y)

theorem mem_loose : x ∈ loose G p r ↔ ∃ y, Six.Route G (run p r) x y := by
  classical
  rw [loose,mem_filter]
  exact ⟨And.right,fun ⟨y,h⟩ => ⟨h.first,y,h⟩⟩

theorem loose_sub : loose G p r ⊆ run p r := by
  intro x hx
  obtain ⟨_,h⟩ := mem_loose.mp hx
  exact h.first

private theorem loose_reach (l : Line G p (r-1)) (h : Reach G p (r-1) q) :
    q 0 ∈ loose G p r := by
  have same : block q 0 (r-1) = run p r := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := h.same.mp (block_on le_rfl hx)
      exact block_mem (Nat.zero_le _) hi
    intro hx
    obtain ⟨i,hi,rfl⟩ := h.same.mpr (block_on le_rfl hx)
    exact block_mem (Nat.zero_le _) hi
  apply mem_loose.mpr
  rw [← same]
  exact ⟨_,block_route (h.line l) (Nat.zero_le _) le_rfl⟩

private theorem two_tips (hx : x ∈ loose G p r) (hy : y ∈ loose G p r)
    (ne : x ≠ y) (no : ¬G.Adj x y) :
    ∃ A ⊆ loose G p r, Stable G A ∧ 2 ≤ A.card := by
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,(card_pair ne).ge⟩
  intro a ha b hb e
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact e.ne rfl
  · exact no e
  · exact no e.symm
  exact e.ne rfl

/-- If the path closes, any vertex of the run can be exposed. Otherwise
    its two original endpoints already give the independent pair. -/
theorem loose_card_pair (d : Road G w p n R S Y) (f : First p n S r)
    (no : ¬K3.Clique G (run p r)) :
    ∃ A ⊆ loose G p r, Stable G A ∧ 2 ≤ A.card := by
  unfold K3.Clique at no
  push Not at no
  obtain ⟨x,hx,y,hy,ne,miss⟩ := no
  have pos := f.pos
  have le := f.le
  have l : Line G p (r-1) := ShortHead.line_part d.path.toLine (by omega)
  have path := block_route l (Nat.zero_le _) le_rfl
  by_cases edge : G.Adj (p 0) (p (r-1))
  · have all {v : V} (hv : v ∈ run p r) : v ∈ loose G p r := by
      obtain ⟨i,hi,rfl⟩ := f.index hv
      have h : Reach G p (r-1) p := .base
      obtain ⟨q,hq,eq⟩ := h.cycle_start l edge (show i ≤ r-1 by omega)
      exact eq ▸ loose_reach l hq
    exact two_tips (all hx) (all hy) ne miss
  have longer : r ≠ 1 := by
    intro he
    rw [f.singleton he,mem_singleton] at hx hy
    exact ne (hx.trans hy.symm)
  exact two_tips (mem_loose.mpr ⟨_,path⟩) (mem_loose.mpr ⟨_,path.back⟩)
    (line_ne l (Nat.zero_le _) le_rfl (by omega)) edge

private theorem cut_blocks (hp : MaxLine G w p n) (pos : 0 < r) (ri : r ≤ i) (hi : i ≤ n) :
    Disjoint (block p 0 (r-1)) (block p r i) ∧
    block p 0 (r-1) ∪ block p r i = block p 0 i := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,up⟩ := mem_Icc.mp ha
    have := ((hp.block_iff (by omega) (up.trans hi)).mp hx).2
    omega
  ext x
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp h <;>
      obtain ⟨lo,up⟩ := mem_Icc.mp ha <;> exact block_mem (Nat.zero_le _) (by omega)
  intro h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have up := (mem_Icc.mp ha).2
  rcases lt_or_ge a r with h | h
  · exact mem_union_left _ (block_mem (Nat.zero_le _) (by omega))
  exact mem_union_right _ (block_mem h up)

private theorem lift_route (path : Six.Route G T x y) :
    Six.Route (K3.plus G) (T.image some) (some x) (some y) := by
  obtain ⟨l,hl,rfl,hx,hy⟩ := path
  refine ⟨l.map some,K3.pathList_plus_map hl,?_,?_,?_⟩
  · ext z
    simp only [List.mem_toFinset,List.mem_map,mem_image]
  · rw [List.head?_map,hx]
    rfl
  rw [List.getLast?_map,hy]
  rfl

private theorem later_tip (f : First p n S r)
    (hz : z ∈ remaining p n S r) :
    ∃ i, r ≤ i ∧ i ≤ n ∧ p i = z ∧ (i = n ∨ p (i+1) ∈ S) := by
  obtain ⟨ne,hm⟩ := mem_erase.mp hz
  rcases minus.mp hm with rfl | ⟨i,hi,hs,rfl⟩
  · exact ⟨n,f.le,le_rfl,rfl,.inl rfl⟩
  have h := f.ge hs
  have hne : i ≠ r-1 := fun e => ne (congrArg p e)
  exact ⟨i,by omega,hi.le,rfl,.inr hs⟩

variable [Fintype V]

/-- A path starting at the first separator cannot cover the initial
    interval through a later terminal. Join its free end to the universal
    vertex and then follow the unused suffix backwards. -/
private theorem deny_initial (d : Road G w p n R S Y) (f : First p n S r)
    (hi : i ≤ n) (tip : i = n ∨ p (i+1) ∈ S)
    (path : Six.Route G (block p 0 i) (p r) y) : False := by
  have blocked {z : Option V} (hz : z ∈ insert none (S.image some))
      (h : Six.Route (K3.plus G) (insert none ((block p 0 n).image some)) (some (p r)) z) :
      False := by
    obtain ⟨l,hl,eq,he⟩ := h
    refine no_outer_path_max d.path (f.pos.trans_le f.le) d.sides.connected d.missed
      d.sides.hit hl (by rw [eq]) ?_ he (mem_insert_of_mem (mem_image_of_mem _ f.sep)) hz
    intro v hv hvl
    have mem := List.mem_toFinset.mpr hvl
    rw [eq] at mem
    exact d.missed _ hv (block_on le_rfl (by simpa using mem : v ∈ block p 0 n))
  have cap := (lift_route path).join (Six.Route.one (K3.plus G) none)
    (disjoint_singleton_right.mpr (by simp)) trivial
  rw [union_comm,singleton_union] at cap
  rcases hi.eq_or_lt with rfl | lt
  · exact blocked (mem_insert_self ..) cap
  obtain ⟨dis,full⟩ := cut_blocks d.path (Nat.zero_lt_succ i) lt le_rfl
  rw [Nat.succ_sub_one] at dis full
  have suffix := lift_route (block_route d.path.toLine lt le_rfl).back
  have both := cap.join suffix (disjoint_insert_left.mpr
    ⟨by simp,(disjoint_image (Option.some_injective V)).mpr dis⟩) trivial
  rw [insert_union,← image_union,full] at both
  exact blocked (mem_insert_of_mem (mem_image_of_mem _ (tip.resolve_left lt.ne))) both

/-- The freely traversable tips of the first run miss all the old
    terminals outside that run. -/
theorem loose_miss (d : Road G w p n R S Y) (f : First p n S r) :
    Apart G (loose G p r) (remaining p n S r) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨i,ri,hi,rfl,_⟩ := later_tip f hz
    obtain ⟨j,hj,eq⟩ := f.index (loose_sub hx)
    have := d.path.inj (hj.le.trans f.le) hi eq
    omega
  intro x hx z hz e
  obtain ⟨i,ri,hi,rfl,tip⟩ := later_tip f hz
  obtain ⟨y,route⟩ := mem_loose.mp hx
  obtain ⟨dis,full⟩ := cut_blocks d.path f.pos ri hi
  have path := (block_route d.path.toLine ri hi).join route dis.symm e.symm
  rw [run,union_comm,full] at path
  exact deny_initial d f hi tip path

end Wow199.Alpha.Road

end

/- NextBlock -/
section
/- Shift the first j+1 vertices cyclically past a cut at i. The
   unchanged suffix connects to the old vertex at position i. -/
open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} {G : SimpleGraph V} {p : ℕ → V} {n i j t : ℕ} {v : V}

/-- Read the three intervals [i+1,j], [0,i], [j+1,n] in that order. -/
def cycleBlock (p : ℕ → V) (i j t : ℕ) : V :=
  if t < j-i then p (i+1+t) else if t ≤ j then p (t-(j-i)) else p t

theorem cycleBlock_left (hi : i < t) (hj : t ≤ j) :
    cycleBlock p i j (t-(i+1)) = p t := by
  rw [cycleBlock,ite_eq_left (by omega),show i+1+(t-(i+1)) = t by omega]

theorem cycleBlock_right (hij : i < j) (ht : t ≤ i) :
    cycleBlock p i j (j-i+t) = p t := by
  rw [cycleBlock,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem cycleBlock_fixed (h : j < t) : cycleBlock p i j t = p t := by
  rw [cycleBlock,ite_eq_right (by omega),ite_eq_right h.not_ge]

theorem cycleBlock_first (h : i < j) : cycleBlock p i j 0 = p (i+1) := by
  simpa using (cycleBlock_left (p := p) (Nat.lt_succ_self i) h)

theorem cycleBlock_last (h : i < j) : cycleBlock p i j j = p i := by
  simpa only [Nat.sub_add_cancel h.le] using
    (cycleBlock_right (p := p) h (le_refl i))

theorem cycleBlock_on (hij : i < j) (hjn : j ≤ n) :
    On (cycleBlock p i j) n v ↔ On p n v := by
  constructor
  · rintro ⟨a,ha,he⟩
    unfold cycleBlock at he
    split_ifs at he <;> exact ⟨_,by omega,he⟩
  rintro ⟨a,ha,rfl⟩
  rcases le_or_gt a i with h | h
  · exact ⟨j-i+a,by omega,cycleBlock_right hij h⟩
  rcases le_or_gt a j with hj | hj
  · exact ⟨a-(i+1),by omega,cycleBlock_left h hj⟩
  exact ⟨a,ha,cycleBlock_fixed hj⟩

/-- Both joins are checked separately. If j is the last position,
    no condition at the second join is needed. -/
theorem cycleBlock_line (l : Line G p n) (hij : i < j) (hjn : j ≤ n)
    (close : G.Adj (p 0) (p j)) (exit : j < n → G.Adj (p i) (p (j+1))) :
    Line G (cycleBlock p i j) n := by
  constructor
  · intro a b ha hb he
    simp only [cycleBlock] at he
    split_ifs at he <;> have := l.inj (by omega) (by omega) he <;> omega
  intro a ha
  by_cases first : a < j-i
  · rw [cycleBlock,ite_eq_left first,cycleBlock]
    by_cases same : a+1 < j-i
    · rw [ite_eq_left same]
      exact l.adj _ (by omega)
    rw [ite_eq_right same,ite_eq_left (by omega),show i+1+a = j by omega,
      show a+1-(j-i) = 0 by omega]
    exact close.symm
  rcases lt_trichotomy a j with lt | rfl | gt
  · rw [cycleBlock,ite_eq_right first,ite_eq_left lt.le,cycleBlock,
      ite_eq_right (by omega),ite_eq_left (show a+1 ≤ j from lt),show a+1-(j-i) = a-(j-i)+1 by omega]
    exact l.adj _ (by omega)
  · rw [cycleBlock_last hij,cycleBlock_fixed (Nat.lt_succ_self _)]
    exact exit ha
  rw [cycleBlock_fixed gt,cycleBlock_fixed (by omega)]
  exact l.adj _ ha

variable [Fintype V] [DecidableEq V] {w : V} {r : ℕ} {R S Y : Finset V}

theorem cycle_order (d : Road G w p n R S Y) (hij : i < j) (hjn : j ≤ n)
    (close : G.Adj (p 0) (p j)) (exit : j < n → G.Adj (p i) (p (j+1))) :
    Road G w (cycleBlock p i j) n R S Y :=
  d.reorder (cycleBlock_line d.path.toLine hij hjn close exit)
    (fun _ => cycleBlock_on hij hjn)

/-- A contact from a locally movable end leaves its successor completely
    separated from the first run. The contact itself may be in S. -/
theorem Minimal.successor (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (hj : r < j) (hn : j < n)
    (hit : Hits G (p j) (moving G p r)) :
    ¬ Hits G (p (j+1)) (run p r) := by
  obtain ⟨x,hx,e⟩ := hit
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hx
  obtain ⟨dq,fq,eq⟩ := d.local_order f hq
  rintro ⟨y,hy,ey⟩
  rw [← eq] at hy
  obtain ⟨i,hi,rfl⟩ := fq.index hy
  have ij := hi.trans hj
  have close : G.Adj (q 0) (q j) := by rw [hq.fixed hj.le]; exact e.symm
  have exit : G.Adj (q i) (q (j+1)) := by rw [hq.fixed (by omega : r ≤ j+1)]; exact ey.symm
  have shifted := dq.cycle_order ij hn.le close (fun _ => exit)
  have sep : cycleBlock q i j (r-(i+1)) ∈ S := by
    rw [cycleBlock_left hi hj.le]
    exact fq.sep
  have inside : cycleBlock q i j j ∈ Y := by
    rw [cycleBlock_last ij]
    exact dq.part_sub fq hy
  have cross : G.Adj (cycleBlock q i j 0) (cycleBlock q i j j) := by
    rw [cycleBlock_first ij,cycleBlock_last ij]
    exact (dq.path.adj i (by omega)).symm
  have lifted := hq.extend f.le .base
  have := mn _ shifted (fun _ => (cycleBlock_on ij hn.le).trans lifted.same) _ _ (by omega : r-(i+1) < j) hn.le sep inside cross
  omega

end Wow199.Alpha.Road

end

/- ExtraContacts -/
section
/- Minimality applies to every later contact, including the ones
   made after rearranging the first run. These contacts give as
   many new stable vertices as they have distinct positions. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n r i j : ℕ} {w x y : V} {R S Y A : Finset V}

theorem Minimal.contact (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (tj : r < j) (jn : j ≤ n) (hit : Hits G (p j) (moving G p r)) :
    r < j-1 ∧ p (j-1) ∈ moving G p n ∧ ¬Hits G (p (j-1)) (run p r) ∧
      ∀ i, r < i → i < j → Hits G (p i) (moving G p r) →
        ¬G.Adj (p (i-1)) (p (j-1)) := by
  obtain ⟨x,hx,e⟩ := hit
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  obtain ⟨dv,fv,eq⟩ := d.local_order f hv
  have adj : G.Adj (v 0) (v j) := by rw [hv.fixed tj.le]; exact e.symm
  have hr := (hv.extend f.le .base).rotate jn adj
  have first : turn v j 0 = p (j-1) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,hv.fixed (by omega)]
  have en : p (j-1) ∈ moving G p n := first ▸ hr.first
  have gap : r < j-1 := lt_of_le_of_ne (by omega) (by
    intro he
    have h0 := (d.reach (hr.reach .base)).first
    rw [first,← he] at h0
    exact h0 f.sep)
  have back : ∀ a, a ≤ r → turn v j (j-1-a) = v a := by
    intro a ha
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-a) = a by omega]
  have mv := mn.transfer (q := v) (fun _ => (hv.extend f.le .base).same)
  refine ⟨gap,en,?_,?_⟩
  · rw [← first,← eq]
    exact mv.block dv (dv.rotate jn adj) (fun _ => (Reach.rotate .base jn adj).same) tj jn fv back
  intro i ti ij contact' bad
  have adj' : G.Adj (turn v j 0) (turn v j (j-i)) := by
    rw [first,turn,ite_eq_left (by omega),show j-1-(j-i) = i-1 by omega,hv.fixed (by omega)]
    exact bad.symm
  have dr := (dv.rotate jn adj).rotate (by omega : j-i ≤ n) adj'
  have first' : turn (turn v j) (j-i) 0 = p i := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,turn,ite_eq_left (by omega),
      show j-1-(j-i-1) = i by omega,hv.fixed ti.le]
  apply mv.block dv dr (fun _ => ((Reach.rotate .base jn adj).rotate (by omega : j-i ≤ n) adj').same) tj jn fv (fun a ha => by
    rw [turn,ite_eq_right (by omega),back a ha])
  rw [eq,first']
  obtain ⟨y,hy,ey⟩ := contact'
  exact ⟨y,d.move_inside f hy,ey⟩

theorem Minimal.info (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (hj : j ∈ chances G p n Y r) :
    Inside p n Y r j ∧ Free G Y (Minus p n S) (p (j-1)) ∧ 2*r < j := by
  obtain ⟨lt,jn,hy,hit⟩ := mem_chances.mp hj
  obtain ⟨room,_,miss,_⟩ := mn.contact d f lt jn hit
  obtain ⟨v,hv,e⟩ := hit
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hv
  obtain ⟨dq,fq,eq⟩ := d.local_order f hq
  have y' : q j ∈ Y := by rwa [hq.fixed lt.le]
  have e' : G.Adj (q 0) (q j) := by rw [hq.fixed lt.le]; exact e.symm
  have no := dq.predecessor fq.sep lt jn y' e'
  rw [hq.fixed room.le] at no
  have hi := dq.inside fq.sep lt jn y' e'
  have far := (mn.transfer (q := q) (fun _ => (hq.extend f.le .base).same)).distance dq fq.sep lt jn y' e'
  have le := hi.lt
  have pos := f.pos
  have prev := hi.prev
  have next := hi.next
  rw [hq.fixed room.le] at prev
  rw [hq.fixed (by omega : r ≤ j+1)] at next
  refine ⟨⟨room,le,prev,hy,next⟩,f.transfer (fun _ h => hq.fixed h) no ?_,by omega⟩
  exact ⟨d.path.ne (by omega) (by omega) (by omega),fun h => miss ⟨_,f.last,h⟩⟩

theorem sent_count (d : Road G w p n R S Y) :
    (sent G p n Y r).card = (chances G p n Y r).card := by
  refine card_image_of_injOn ?_
  intro i hi j hj eq
  obtain ⟨lt,il,_⟩ := mem_chances.mp hi
  obtain ⟨lt',jl,_⟩ := mem_chances.mp hj
  have := d.path.inj (by omega : i-1 ≤ n) (by omega : j-1 ≤ n) eq
  omega

theorem Minimal.sent_stable (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) : Stable G (sent G p n Y r) := by
  have ordered : ∀ i ∈ chances G p n Y r, ∀ j ∈ chances G p n Y r, i < j →
      ¬G.Adj (p (i-1)) (p (j-1)) := by
    intro i hi j hj ij
    obtain ⟨ti,_,_,a⟩ := mem_chances.mp hi
    obtain ⟨tj,jn,_,b⟩ := mem_chances.mp hj
    exact (mn.contact d f tj jn b).2.2.2 i ti ij a
  intro a ha b hb e
  obtain ⟨i,hi,rfl⟩ := in_sent.mp ha
  obtain ⟨j,hj,rfl⟩ := in_sent.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact ordered i hi j hj h e
  · exact e.ne rfl
  exact ordered j hj i hi h e.symm

theorem Minimal.sent_off (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) : Apart G (sent G p n Y r) (run p r) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,rfl⟩ := in_sent.mp hx
    obtain ⟨lt,jn,_,_⟩ := mem_chances.mp hj
    obtain ⟨i,hi,eq⟩ := f.index hy
    have := d.path.inj (by omega : i ≤ n) (by omega : j-1 ≤ n) eq
    omega
  intro a ha b hb e
  obtain ⟨j,hj,rfl⟩ := in_sent.mp ha
  obtain ⟨lt,jn,_,h⟩ := mem_chances.mp hj
  exact (mn.contact d f lt jn h).2.2.1 ⟨_,hb,e⟩

theorem Minimal.sent_ends (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    sent G p n Y r ⊆ Y ∧ Apart G (sent G p n Y r) (Minus p n S) := by
  have can : ∀ x ∈ sent G p n Y r, Free G Y (Minus p n S) x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := in_sent.mp hx
    exact (mn.info d f hj).2.1
  exact ⟨fun _ h => (can _ h).1,Finset.disjoint_left.mpr (fun _ h a =>
    ((can _ h).2 _ a).1 rfl),fun _ h _ a => ((can _ h).2 _ a).2⟩

end Wow199.Alpha.Road


namespace Wow199.Alpha.Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n r i j : ℕ} {w x y : V} {R S Y A : Finset V}

theorem move_loose (d : Road G w p n R S Y) (f : First p n S r) :
    moving G p r ⊆ loose G p r := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hx
  obtain ⟨dq,_,eq⟩ := d.local_order f hq
  apply mem_loose.mpr
  rw [← eq]
  exact ⟨_,block_route dq.path.toLine (Nat.zero_le _) (by have := f.le; omega)⟩

theorem Minimal.extend (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (sub : A ⊆ loose G p r) (hi : Stable G A) :
    ∃ B ⊆ Y, Stable G B ∧ B.card = S.card + (chances G p n Y r).card + A.card := by
  let T := remaining p n S r
  let P := sent G p n Y r
  have incl : T ⊆ Minus p n S := erase_subset _ _
  have size : T.card = S.card := by
    rw [show T = (Minus p n S).erase (p (r-1)) from rfl,card_erase_of_mem f.last_tip,
      show (Minus p n S).card = S.card+1 from d.flip.sides.size,Nat.add_sub_cancel]
  have st : Stable G T := fun _ h _ g => d.flip.sides.stable _ (incl h) _ (incl g)
  have ap : Apart G T A := by
    have h := d.loose_miss f
    exact ⟨h.1.symm.mono_right sub,fun _ hu _ hv e => h.2 _ (sub hv) _ hu e.symm⟩
  obtain ⟨pY,mp⟩ := mn.sent_ends d f
  have q := mn.sent_off d f
  have lt : A ⊆ run p r := sub.trans loose_sub
  have sep : Apart G P (T ∪ A) := by
    refine ⟨disjoint_union_right.mpr ⟨mp.1.mono_right incl,q.1.mono_right lt⟩,?_⟩
    intro u hu v hv
    exact (mem_union.mp hv).elim (fun a => mp.2 _ hu _ (incl a)) (fun a => q.2 _ hu _ (lt a))
  refine ⟨P ∪ (T ∪ A),union_subset pY (union_subset (incl.trans d.flip.sides.inner)
    (lt.trans (d.part_sub f))),sep.join_stable (mn.sent_stable d f) (ap.join_stable st hi),?_⟩
  rw [card_union_of_disjoint sep.1,card_union_of_disjoint ap.1,size,show P = sent G p n Y r from rfl,
    d.sent_count]
  omega

theorem Minimal.shortfall (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) :
    S.card + (chances G p n Y r).card + K3.independenceNumber G (loose G p r) ≤
      K3.independenceNumber G Y := by
  obtain ⟨A,ha,hi,eq⟩ := maximum_stable G (loose G p r)
  obtain ⟨B,hb,hb',sz⟩ := mn.extend d f ha hi
  rw [← eq,← sz]
  exact stable_le_independence hb hb'

theorem Minimal.tight (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (h : Contact G p n Y r j (p 0))
    (ha : ∀ B ⊆ Y, Stable G B → B.card ≤ S.card+3) :
    1 ≤ (chances G p n Y r).card ∧ (chances G p n Y r).card ≤ 2 ∧
      ((chances G p n Y r).card = 2 → K3.Clique G (run p r)) := by
  have pos : j ∈ chances G p n Y r :=
    mem_chances.mpr ⟨h.later,h.le,h.mem,_,LeftReach.first .base,h.edge.symm⟩
  have sub : ({p 0} : Finset V) ⊆ loose G p r :=
    singleton_subset_iff.mpr (d.move_loose f (LeftReach.first .base))
  have hi : Stable G {p 0} := fun _ a _ b e =>
    e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
  obtain ⟨B,hb,hb',sz⟩ := mn.extend d f sub hi
  have := ha B hb hb'
  rw [card_singleton] at sz
  refine ⟨card_pos.mpr ⟨j,pos⟩,by omega,?_⟩
  intro eq
  by_contra no
  obtain ⟨A,hA,st,gt⟩ := d.loose_card_pair f no
  obtain ⟨C,hc,hc',len⟩ := mn.extend d f hA st
  have := ha C hc hc'
  omega

end Wow199.Alpha.Road

end

/- Advance -/
section
/- Promote all later ordinary contacts of the locally movable end.
   The precise set is independent of the choice of witnesses. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n r i j : ℕ} {w x y : V} {R S U Y A : Finset V}

noncomputable def advance (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (Y : Finset V) (r : ℕ) := (chances G p n Y r).image p

theorem mem_advance : x ∈ advance G p n Y r ↔ ∃ j ∈ chances G p n Y r, p j = x := mem_image

theorem advance_size (d : Road G w p n R S Y) :
    (advance G p n Y r).card = (chances G p n Y r).card := by
  exact card_image_of_injOn (fun _ a _ b e => d.path.inj (mem_chances.mp a).2.1
    (mem_chances.mp b).2.1 e)

theorem advance_at (d : Road G w p n R S Y) (hi : i ≤ n) :
    p i ∈ advance G p n Y r ↔ i ∈ chances G p n Y r := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := mem_advance.mp h
    exact d.path.inj (mem_chances.mp hj).2.1 hi eq ▸ hj
  exact fun h => mem_advance.mpr ⟨_,h,rfl⟩

theorem advance_hit (hx : x ∈ advance G p n Y r) : Hits G x (moving G p r) := by
  obtain ⟨i,hi,rfl⟩ := mem_advance.mp hx
  exact (mem_chances.mp hi).2.2.2

theorem advance_apart (d : Road G w p n R S Y) (f : First p n S r) :
    Apart G (moving G p r) (Y \ (run p r ∪ advance G p n Y r)) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx h
    exact (mem_sdiff.mp h).2 (mem_union_left _ (d.move_inside f hx))
  intro x hx y hy e
  obtain ⟨yin,yout⟩ := mem_sdiff.mp hy
  have on : On p n y := by
    obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
    exact ((hv.extend f.le .base).reach .base).stays (d.path.toSealed) e
  obtain ⟨i,hi,rfl⟩ := on
  have lt : r < i := by
    rcases lt_trichotomy i r with h | rfl | h
    · exact (yout (mem_union_left _ (f.mem h))).elim
    · exact (Finset.disjoint_left.mp d.sides.left yin f.sep).elim
    exact h
  exact yout (mem_union_right _ ((d.advance_at hi).mpr
    (mem_chances.mpr ⟨lt,hi,yin,_,hx,e.symm⟩)))

theorem Minimal.promote (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) : ExtraRoots p n S Y (advance G p n Y r) r := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_advance.mp hx
    obtain ⟨lt,hin,hy,_⟩ := mem_chances.mp hi
    exact mem_sdiff.mpr ⟨hy,fun h => lt.not_ge ((d.run_index f hin).mp h).le⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_advance.mp hx
    exact d.path.mem (mem_chances.mp hi).2.1
  · intro h
    exact (Nat.lt_irrefl n) (mn.info d f ((d.advance_at le_rfl).mp h)).1.lt
  intro i hi h h'
  rcases mem_union.mp h with hiS | hiU
  · rcases mem_union.mp h' with hs | hu
    · have := (d.pair (Nat.lt_succ_self _) hi hiS hs).1
      omega
    have prev := (mn.info d f ((d.advance_at hi).mp hu)).1.prev
    exact Finset.disjoint_left.mp d.sides.left prev hiS
  have ci := (d.advance_at hi.le).mp hiU
  rcases mem_union.mp h' with hs | hu
  · exact Finset.disjoint_left.mp d.sides.left (mn.info d f ci).1.next hs
  obtain ⟨ri,_,_,hit⟩ := mem_chances.mp ci
  have no := mn.successor d f ri hi hit
  obtain ⟨x,hx,e⟩ := advance_hit hu
  exact no ⟨_,d.move_inside f hx,e⟩

theorem advance_surplus (d : Road G w p n R S Y)
    (f : First p n S r) (sub : A ⊆ Y \ (run p r ∪ advance G p n Y r)) (hi : Stable G A) :
    A.card + K3.independenceNumber G (moving G p r) ≤ K3.independenceNumber G Y := by
  obtain ⟨B,hb,st,eq⟩ := maximum_stable G (moving G p r)
  have ap := d.advance_apart f
  have sep : Apart G B A :=
    ⟨ap.1.mono hb sub,fun _ h _ g => ap.2 _ (hb h) _ (sub g)⟩
  have bound := stable_le_independence
    (union_subset ((hb.trans (d.move_inside f)).trans (d.part_sub f))
      (sub.trans sdiff_subset)) (sep.join_stable st hi)
  rw [card_union_of_disjoint sep.1,eq,Nat.add_comm] at bound
  exact bound

end Wow199.Alpha.Road

end
