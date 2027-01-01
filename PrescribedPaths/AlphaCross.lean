import PrescribedPaths.AlphaBase

/- AlphaCrossEnds -/
section
/- Endpoint restrictions for a contact with a later run.  We use the
   independent sets of starts and ends in both the old and the turned
   ordering. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha.Cross

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x y z : V}
  {p q : ℕ → V} {n k r i j : ℕ} {R S Y C : Finset V}

/-- Index of the first separator. -/
structure First (p : ℕ → V) (n : ℕ) (S : Finset V) (r : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ n
  sep : p r ∈ S
  early : ∀ i, i < r → p i ∉ S

/-- The vertices of the first run. -/
def run (p : ℕ → V) (r : ℕ) : Finset V := block p 0 (r-1)

def Miss (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ¬ G.Adj x y

def Free (G : SimpleGraph V) (Y C : Finset V) (x : V) : Prop :=
  x ∈ Y ∧ ∀ z ∈ C, Miss G x z

omit [DecidableEq V] in
theorem Miss.symm (h : Miss G x y) : Miss G y x :=
  ⟨Ne.symm h.1,fun e => h.2 e.symm⟩

theorem First.mem (_f : First p n S r) (hi : i < r) : p i ∈ run p r :=
  block_mem (Nat.zero_le _) (by omega)

theorem First.index (f : First p n S r) (hx : x ∈ run p r) :
    ∃ i, i < r ∧ p i = x := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  have := (mem_Icc.mp hi).2
  have := f.pos
  exact ⟨i,by omega,he⟩

theorem First.sub (f : First p n S r) (d : Board G w p n k R S Y) : run p r ⊆ Y := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := f.index hx
  exact d.inY (d.path.mem (hi.le.trans f.le)) (f.early i hi)

theorem First.outside (f : First p n S r) (d : Board G w p n k R S Y)
    (hr : r ≤ i) (hi : i ≤ n) : p i ∉ run p r := by
  intro h
  obtain ⟨j,hj,e⟩ := f.index h
  have := d.path.inj (hj.le.trans f.le) hi e
  omega

omit [DecidableEq V] in
theorem First.ge (f : First p n S r) (h : p i ∈ S) : r ≤ i :=
  le_of_not_gt (fun h' => f.early _ h' h)

private theorem enlarge (h : Stable G C) (hx : ∀ z ∈ C, ¬ G.Adj x z) :
    Stable G (insert x C) := by
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha'
  · rcases mem_insert.mp hb with rfl | hb
    · exact e.ne rfl
    exact hx _ hb e
  rcases mem_insert.mp hb with rfl | hb
  · exact hx _ ha' e.symm
  exact h _ ha' _ hb e

variable [Fintype V]

/-- The common non-neighbours in Y of all ends of runs form a clique. -/
theorem together (d : Board G w p n k R S Y) (hx : Free G Y (Minus p n S) x)
    (hy : Free G Y (Minus p n S) y) (hne : x ≠ y) : G.Adj x y := by
  by_contra hn
  have h1 : y ∉ Minus p n S := fun h => (hy.2 _ h).1 rfl
  have h2 : x ∉ insert y (Minus p n S) := fun h =>
    (hx.2 _ ((mem_insert.mp h).resolve_left hne)).1 rfl
  have sub : Minus p n S ⊆ Y := d.flip.sides.inner
  have size : (Minus p n S).card = S.card + 1 := d.flip.sides.size
  have hs : Stable G (Minus p n S) := d.flip.sides.stable
  have hs' := enlarge hs (x := y) (fun z hz => (hy.2 _ hz).2)
  have hs'' := enlarge hs' (x := x) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hn
    exact (hx.2 _ hz).2)
  have h := d.bound _ (insert_subset hx.1 (insert_subset hy.1 sub)) hs''
  rw [card_insert_of_notMem h2,card_insert_of_notMem h1,size,d.size] at h
  omega

/-- At a place strictly after a separator, every tip of a run misses
    the first vertex. The separator need not be the first one. -/
theorem tip (d : Board G w p n k R S Y) (hr : p r ∈ S) (hri : r < i)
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
theorem fixed_tip (d : Board G w q n k R S Y) (hr : p r ∈ S)
    (fix : ∀ t, r ≤ t → q t = p t) (hri : r < i) (hi : i ≤ n)
    (ht : i = n ∨ p (i+1) ∈ S ∨ p (i-1) ∈ S) :
    Miss G (q 0) (p i) := by
  rw [← fix i hri.le]
  apply tip d (r := r) (by rwa [fix r le_rfl]) hri hi
  rwa [fix (i+1) (by omega),fix (i-1) (by omega)]

/-- The contact lies strictly inside its run. -/
structure Inside (p : ℕ → V) (n : ℕ) (Y : Finset V) (r j : ℕ) : Prop where
  room : r < j-1
  lt : j < n
  prev : p (j-1) ∈ Y
  here : p j ∈ Y
  next : p (j+1) ∈ Y

theorem inside (d : Board G w p n k R S Y) (hr : p r ∈ S)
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
theorem predecessor (d : Board G w p n k R S Y) (hr : p r ∈ S)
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

/-- In the turned ordering every end is an old tip after the first
    separator. This is the independent set used for the first clique. -/
theorem turned_free (f : First p n S r) (dq : Board G w q n k R S Y)
    (fix : ∀ t, r ≤ t → q t = p t) (hrj : r < j) (hj : j ≤ n)
    (hnot : p j ∉ S) :
    Free G Y (Minus (turn p j) n S) (q 0) := by
  refine ⟨dq.inY (dq.path.mem (Nat.zero_le _)) dq.first,?_⟩
  intro z hz
  rcases minus.mp hz with rfl | ⟨t,ht,hts,rfl⟩
  · rw [turn,ite_eq_right (by omega)]
    exact fixed_tip dq f.sep fix (by omega) le_rfl (.inl rfl)
  by_cases ha : j ≤ t
  · rw [turn,ite_eq_right (by omega)]
    rw [turn,ite_eq_right (by omega)] at hts
    exact fixed_tip dq f.sep fix (by omega) ht.le (.inr (.inl hts))
  have hne : t+1 ≠ j := by
    intro he
    rw [he,turn,ite_eq_right (lt_irrefl _)] at hts
    exact hnot hts
  rw [turn,ite_eq_left (by omega)] at hts
  have hidx := f.ge hts
  rw [turn,ite_eq_left (by omega)]
  apply fixed_tip dq f.sep fix (by omega) (by omega)
  exact .inr (.inr (by rwa [show j-1-t-1 = j-1-(t+1) by omega]))

end Wow199.Alpha.Cross

end

/- AlphaCrossFront -/
section
/- A first run with a cross edge is a clique. The last vertex of that
   run stays fixed while we expose all the other vertices. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha.Cross

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x y z : V}
  {p q : ℕ → V} {n k r i j : ℕ} {R S Y : Finset V}
  {d : Board G w p n k R S Y}

/-- The portion to be protected from all but one later contact. -/
def part (p : ℕ → V) (r : ℕ) : Finset V :=
  if r = 1 then run p r else (run p r).erase (p (r-1))

theorem part_sub : part p r ⊆ run p r := by
  unfold part
  split
  · exact Subset.rfl
  exact erase_subset _ _

theorem First.last (f : First p n S r) : p (r-1) ∈ run p r := by
  have := f.pos
  exact f.mem (by omega)

theorem First.singleton (f : First p n S r) (hr : r = 1) :
    run p r = {p (r-1)} := by
  subst r
  simp [run,block]

theorem First.trivial (f : First p n S r) (heq : part p r = run p r) :
    run p r = {p (r-1)} := by
  by_cases h : r = 1
  · exact f.singleton h
  rw [part,ite_eq_right h] at heq
  exact (notMem_erase _ _ (heq.symm ▸ f.last : p (r-1) ∈ (run p r).erase (p (r-1)))).elim

theorem First.initial (f : First p n S r) (d : Board G w p n k R S Y) :
    p 0 ∈ part p r := by
  have h := f.pos
  unfold part
  split
  · exact f.mem h
  exact mem_erase.mpr ⟨d.path.ne (Nat.zero_le _) (by have := f.le; omega) (by omega),
    f.mem h⟩

theorem First.last_tip (f : First p n S r) : p (r-1) ∈ Minus p n S := by
  obtain ⟨ha,hb,hc,_⟩ := f
  exact minus.mpr (.inr ⟨r-1,by omega,by rwa [Nat.sub_add_cancel ha],rfl⟩)

omit [DecidableEq V] in
theorem First.turn (f : First p n S r) (hi : i ≤ r) :
    First (Wow190.turn p i) n S r := by
  refine ⟨f.pos,f.le,?_,?_⟩
  · rw [Wow190.turn,ite_eq_right (by omega)]
    exact f.sep
  intro t ht
  rw [Wow190.turn]
  split <;> exact f.early _ (by omega)

/-- Comparing two end sets needs only the terminal of the first run
    and the suffix beginning at the first separator. -/
theorem First.transfer (f : First p n S r) (fix : ∀ t, r ≤ t → q t = p t)
    (free : Free G Y (Minus q n S) x) (hl : Miss G x (p (r-1))) :
    Free G Y (Minus p n S) x := by
  refine ⟨free.1,?_⟩
  intro z hz
  rcases minus.mp hz with rfl | ⟨t,ht,hs,rfl⟩
  · rw [← fix n f.le]
    exact free.2 _ (minus.mpr (.inl rfl))
  have h := f.ge hs
  by_cases htr : t = r-1
  · rwa [htr]
  rw [← fix t (by omega)]
  exact free.2 _ (minus.mpr (.inr ⟨t,ht,by rwa [fix _ h],rfl⟩))

/-- A possible first vertex with the suffix fixed starting at the
    terminal of the first run. -/
def Can (_d : Board G w p n k R S Y) (r : ℕ) (x : V) : Prop :=
  ∃ q, Board G w q n k R S Y ∧ First q n S r ∧ q 0 = x ∧
    (∀ z, On q n z ↔ On p n z) ∧ ∀ t, r-1 ≤ t → q t = p t

structure Contact (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (Y : Finset V)
    (r j : ℕ) (x : V) : Prop where
  later : r < j
  le : j ≤ n
  mem : p j ∈ Y
  edge : G.Adj x (p j)

theorem Can.base (d : Board G w p n k R S Y) (f : First p n S r) :
    Can d r (p 0) :=
  ⟨p,d,f,rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩

variable [Fintype V]

theorem Can.step (d : Board G w p n k R S Y) (f : First p n S r)
    (hi : i < r-1) (e : G.Adj (p 0) (p (i+1))) : Can d r (p i) := by
  have := f.le
  refine ⟨_,d.rotate (by omega) e,f.turn (by omega),?_,fun _ => turn_on (by omega),?_⟩
  · simp [Wow190.turn]
  intro t ht
  rw [Wow190.turn,ite_eq_right (by omega)]

/-- Contacts are internal and their predecessors miss all the old ends. -/
theorem Can.info (cx : Can d r x) (f : First p n S r) (h : Contact G p n Y r j x) :
    Inside p n Y r j ∧ Free G Y (Minus p n S) (p (j-1)) := by
  obtain ⟨q,dq,fq,rfl,_,fix⟩ := cx
  obtain ⟨hr,hj,hy,e⟩ := h
  have hq : q j ∈ Y := by rwa [fix _ (by omega)]
  have eq : G.Adj (q 0) (q j) := by rwa [fix j (by omega)]
  have hi := inside dq fq.sep hr hj hq eq
  have hf := predecessor dq fq.sep hr hj hq eq
  rw [fix (j-1) (by omega)] at hf
  refine ⟨⟨hi.room,hi.lt,?_,hy,?_⟩,f.transfer (fun t ht => fix t (by omega)) hf ?_⟩
  · rw [← fix _ (by omega)]
    exact hi.prev
  · rw [← fix _ (by omega)]
    exact hi.next
  rw [← fix (r-1) le_rfl]
  exact hf.2 _ fq.last_tip

/-- The rotated independent end set avoids all exposed first vertices. -/
theorem Can.adjacent (cx : Can d r x) (cy : Can d r y) (f : First p n S r)
    (h : Contact G p n Y r j (p 0)) (hne : x ≠ y) : G.Adj x y := by
  have free {z : V} (cz : Can d r z) : Free G Y (Minus (turn p j) n S) z := by
    obtain ⟨q,dq,_,rfl,_,fix⟩ := cz
    exact turned_free f dq (fun t ht => fix _ (by omega)) h.later h.le
      (Finset.disjoint_left.mp d.sides.left h.mem)
  exact together (d.rotate h.le h.edge) (free cx) (free cy) hne

/-- Choose the earliest later contact among the attainable first vertices.
    Its predecessor misses every such vertex. This forces them all to see
    the fixed terminal, apart from the terminal itself. -/
theorem Can.sees_last (cx : Can d r x) (f : First p n S r)
    (h : Contact G p n Y r j (p 0)) (hx : x ∈ run p r) (hne : x ≠ p (r-1)) :
    G.Adj x (p (r-1)) := by
  classical
  let P := fun t => ∃ v, Can d r v ∧ Contact G p n Y r t v
  have hex : ∃ t, P t := ⟨j,p 0,Can.base d f,h⟩
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  obtain ⟨v,cv,hv⟩ := hm
  obtain ⟨hin,hfree⟩ := cv.info f hv
  have room := hin.room
  have le := hv.le
  have nd : x ≠ p (m-1) := fun e => f.outside d room.le (by omega) (e ▸ hx)
  have no : ¬ G.Adj x (p (m-1)) := by
    intro e
    exact Nat.find_min hex (show m-1 < m by omega) ⟨x,cx,room,by omega,hin.prev,e⟩
  by_contra hn
  have fx : Free G Y (Minus p n S) x := by
    obtain ⟨q,dq,_,rfl,_,fix⟩ := cx
    refine ⟨f.sub d hx,?_⟩
    intro z hz
    rcases minus.mp hz with rfl | ⟨t,ht,hs,rfl⟩
    · have hr : r < n := h.later.trans_le h.le
      exact fixed_tip dq f.sep (fun t ht => fix t (by omega)) hr le_rfl (.inl rfl)
    have hrt := f.ge hs
    by_cases htr : t = r-1
    · rw [htr]
      exact ⟨hne,hn⟩
    have hr : r < t+1 := by omega
    have := (d.pair hr ht f.sep hs).1
    exact fixed_tip dq f.sep (fun t ht => fix t (by omega)) (by omega) ht.le
      (.inr (.inl hs))
  exact no (together d fx hfree nd)

/-- Working backwards, the predecessor of each newly available vertex
    can be exposed by turning the original path. -/
theorem fill (d : Board G w p n k R S Y) (f : First p n S r)
    (h : Contact G p n Y r j (p 0)) :
    K3.Clique G (run p r) ∧ ∀ x ∈ part p r, Can d r x := by
  have hp := f.pos
  have hl := f.le
  have initial := Can.base d f
  have available {i : ℕ} (hi : i ≤ r-1) (hne : i ≠ r-1) : Can d r (p i) := by
    induction hi using Nat.decreasingInduction with
    | self => exact (hne rfl).elim
    | of_succ i hi ih =>
      apply Can.step d f hi
      by_cases he : i+1 = r-1
      · rw [he]
        exact initial.sees_last f h (f.mem hp) (d.path.ne (Nat.zero_le _)
          (by omega) (by omega))
      exact initial.adjacent (ih he) f h (d.path.ne (Nat.zero_le _) (by omega) (by omega))
  have before {x : V} (hx : x ∈ run p r) (hne : x ≠ p (r-1)) : Can d r x := by
    obtain ⟨i,hi,rfl⟩ := f.index hx
    exact available (by omega) (fun e => hne (congrArg p e))
  constructor
  · intro x hx y hy hxy
    by_cases ex : x = p (r-1)
    · subst x
      exact ((before hy hxy.symm).sees_last f h hy hxy.symm).symm
    by_cases ey : y = p (r-1)
    · subst y
      exact (before hx ex).sees_last f h hx ex
    exact (before hx ex).adjacent (before hy ey) f h hxy
  intro x hx
  unfold part at hx
  split at hx
  · rename_i hr
    rw [f.singleton hr,mem_singleton] at hx
    rw [hx,show r-1 = 0 by omega]
    exact initial
  exact before (mem_erase.mp hx).2 (mem_erase.mp hx).1

end Wow199.Alpha.Cross

end

/- AlphaCrossSplice -/
section
/- Cut the two incoming edges of distinct contacts, reverse the interval
   between the cuts, and insert a route through some or all of the first
   run. Inserting the whole run exposes a separator. Inserting a single
   vertex shortens the first run while keeping a crossing. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha.Cross

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x y z u v : V}
  {p : ℕ → V} {n k r i j a b : ℕ} {R S Y T A B : Finset V}

private theorem add_head (cl : K3.Clique G A) (hx : x ∈ A)
    (h : Six.Route G (A.erase x) z y) : Six.Route G A x y := by
  obtain ⟨hne,hz⟩ := mem_erase.mp h.first
  have e := cl x hx z hz hne.symm
  have h' := (Six.Route.one G x).join h (disjoint_singleton_left.mpr (notMem_erase _ _)) e
  rwa [singleton_union,insert_erase hx] at h'

private theorem smaller (cl : K3.Clique G A) (x : V) : K3.Clique G (A.erase x) :=
  fun a ha b hb => cl a (mem_erase.mp ha).2 b (mem_erase.mp hb).2

private theorem finish (cl : K3.Clique G A) (hy : y ∈ A) : ∃ x, Six.Route G A x y := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ x ∈ A, x ≠ y
    · obtain ⟨x,hx,hxy⟩ := h
      obtain ⟨z,hz⟩ := ih (A.erase x) (erase_ssubset hx) (smaller cl x)
        (mem_erase.mpr ⟨hxy.symm,hy⟩)
      exact ⟨x,add_head cl hx hz⟩
    have he : A = {y} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => by_contra (fun hn => h ⟨x,hx,hn⟩),fun e => e.symm ▸ hy⟩
    rw [he]
    exact ⟨y,Six.Route.one G y⟩

private theorem traverse (cl : K3.Clique G A) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : Six.Route G A x y := by
  obtain ⟨z,hz⟩ := finish (smaller cl x) (mem_erase.mpr ⟨hne.symm,hy⟩)
  exact add_head cl hx hz

private theorem merge (p : ℕ → V) (ha : a ≤ i) (hi : 0 < i) (hb : i ≤ b) :
    block p a (i-1) ∪ block p i b = block p a b := by
  ext z
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp h <;>
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht <;> exact block_mem (by omega) (by omega)
  intro h
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp ht
  rcases lt_or_ge t i with h | h
  · exact mem_union_left _ (block_mem h1 (by omega))
  exact mem_union_right _ (block_mem h h2)

private theorem separate (d : Board G w p n k R S Y) (h : b < i) (hj : j ≤ n) :
    Disjoint (block p a b) (block p i j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hx'
  obtain ⟨hi,hj'⟩ := mem_Icc.mp hv
  have := (mem_Icc.mp hu).2
  have := d.path.inj (hj'.trans hj) (by omega) he
  omega

private theorem splice_lt (d : Board G w p n k R S Y) (f : First p n S r)
    (hi : Contact G p n Y r i x) (hj : Contact G p n Y r j y) (hij : i < j)
    (e : G.Adj (p (i-1)) (p (j-1))) (sub : T ⊆ run p r) (route : Six.Route G T x y) :
    Six.Route G (block p r n ∪ T) (p r) (p n) := by
  have hpos := f.pos
  have hri := hi.later
  have hjn := hj.le
  have left := block_route d.path.toLine (show r ≤ i-1 by omega) (by omega)
  have mid := (block_route d.path.toLine (show i ≤ j-1 by omega) (by omega)).back
  have right := block_route d.path.toLine hjn le_rfl
  have h1 := left.join mid (separate d (by omega) (by omega)) e
  rw [merge p hri.le (by omega) (show i ≤ j-1 by omega)] at h1
  have h2 := h1.join route ((separate d (a := 0) (b := r-1) (i := r)
    (j := j-1) (by omega) (by omega)).mono_left
    sub).symm hi.edge.symm
  have h3 := h2.join right (disjoint_union_left.mpr
    ⟨separate d (by omega) le_rfl,(separate d (a := 0) (b := r-1) (i := j)
      (by omega) le_rfl).mono_left sub⟩) hj.edge
  rwa [union_right_comm,merge p hj.later.le (by omega) hjn] at h3

private theorem splice (d : Board G w p n k R S Y) (f : First p n S r)
    (hi : Contact G p n Y r i x) (hj : Contact G p n Y r j y)
    (e : G.Adj (p (i-1)) (p (j-1))) (sub : T ⊆ run p r) (route : Six.Route G T x y) :
    Six.Route G (block p r n ∪ T) (p r) (p n) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact splice_lt d f hi hj h e sub route
  · exact (e.ne rfl).elim
  exact splice_lt d f hj hi h e.symm sub route.back

private theorem count (d : Board G w p n k R S Y) (hi : i ≤ n) :
    (block p 0 i).card = i + 1 := by
  have h : Set.InjOn p (↑(Icc 0 i) : Set ℕ) :=
    fun _ ha _ hb => d.path.inj ((mem_Icc.mp ha).2.trans hi) ((mem_Icc.mp hb).2.trans hi)
  rw [block,card_image_of_injOn h,Nat.card_Icc]
  omega

variable [Fintype V]

private theorem reorder_list (d : Board G w p n k R S Y) {l : List V}
    (hl : K3.PathList G l) (he : l.toFinset = block p 0 n) :
    ∃ q, Board G w q n k R S Y ∧ ∀ i (hi : i < l.length), q i = l[i] := by
  obtain ⟨a,b,t,ht,hpath⟩ := K3.pathList_to_walk hl
  have hlen : l.length = n + 1 := by
    rw [← List.toFinset_card_of_nodup hl.2.1,he,count d le_rfl]
  have hm : t.length = n := by
    rw [← ht,Walk.length_support] at hlen
    omega
  have hline : Line G t.getVert n := by
    rw [← hm]
    exact ⟨fun _ _ i j => hpath.getVert_injOn i j,fun _ h => t.adj_getVert_succ h⟩
  have same (z : V) : On t.getVert n z ↔ On p n z := by
    have h1 : On t.getVert n z ↔ z ∈ l.toFinset := by
      rw [← hm,List.mem_toFinset,← ht,Walk.mem_support_iff_exists_getVert]
      simp only [On,and_comm]
    rw [h1,he]
    exact ⟨block_on le_rfl,fun ⟨i,hi,e⟩ => e ▸ block_mem (Nat.zero_le i) hi⟩
  refine ⟨_,d.reorder hline same,?_⟩
  intro i hi
  have hi' : i < t.support.length := by rwa [ht]
  rw [← t.support_getElem_eq_getVert hi']
  simp only [ht]

/-- A covering route starting at the first separator would extend into R. -/
private theorem forbidden (d : Board G w p n k R S Y) (f : First p n S r)
    (h : Six.Route G (block p r n ∪ run p r) (p r) (p n)) : False := by
  obtain ⟨l,hl,he,hx,_⟩ := h
  rw [union_comm,run,merge p (Nat.zero_le r) f.pos f.le] at he
  obtain ⟨q,dq,hq⟩ := reorder_list d hl he
  rcases l with _ | ⟨z,l⟩
  · exact (hl.1 rfl).elim
  have h0 : q 0 = p r := (hq 0 (by simp)).trans (Option.some.inj hx)
  exact dq.first (h0.symm ▸ f.sep)

/-- Record the position of the first vertex of the second route. -/
private theorem combine (d : Board G w p n k R S Y) (ha : Six.Route G A u x)
    (hb : Six.Route G B y v) (hd : Disjoint A B) (e : G.Adj x y)
    (he : A ∪ B = block p 0 n) :
    ∃ q, Board G w q n k R S Y ∧ q 0 ∈ A ∧ q A.card = y ∧
      ∀ t, t < A.card → q t ∈ A := by
  obtain ⟨a,hpa,ea,_,xa⟩ := ha
  obtain ⟨b,hpb,eb,yb,_⟩ := hb
  rcases b with _ | ⟨z,b⟩
  · exact (hpb.1 rfl).elim
  have hz : z = y := Option.some.inj yb
  subst z
  have hl := K3.pathList_append hpa hpb (by rwa [ea,eb]) xa yb e
  obtain ⟨q,dq,hq⟩ := reorder_list d hl (by rwa [List.toFinset_append,ea,eb])
  have ca : A.card = a.length := by rw [← ea,List.toFinset_card_of_nodup hpa.2.1]
  have inside (t : ℕ) (ht : t < A.card) : q t ∈ A := by
    rw [ca] at ht
    rw [hq t (by simp only [List.length_append]; omega),List.getElem_append_left ht,← ea]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have pos : 0 < A.card := by
    rw [ca]
    exact List.length_pos_iff.mpr hpa.1
  refine ⟨q,dq,inside 0 pos,?_,inside⟩
  rw [ca,hq _ (by simp),List.getElem_append_right le_rfl]
  simp

/-- Distinct vertices in the first clique cannot be used at the two cuts. -/
theorem no_two (d : Board G w p n k R S Y) (f : First p n S r)
    (cl : K3.Clique G (run p r)) (hx : x ∈ run p r) (hy : y ∈ run p r)
    (hne : x ≠ y) (hi : Contact G p n Y r i x) (hj : Contact G p n Y r j y)
    (e : G.Adj (p (i-1)) (p (j-1))) : False :=
  forbidden d f (splice d f hi hj e Subset.rfl (traverse cl hx hy hne))

/-- The chosen first separator is as early as possible among all boards
    with a crossing. -/
def Minimal (G : SimpleGraph V) (w : V) (n k : ℕ) (R S Y : Finset V) (r : ℕ) : Prop :=
  ∀ q, Board G w q n k R S Y → ∀ a b, a < b → b ≤ n → q a ∈ S → q b ∈ Y →
    G.Adj (q 0) (q b) → r ≤ a

theorem no_repeat (d : Board G w p n k R S Y) (f : First p n S r)
    (min : Minimal G w n k R S Y r) (cl : K3.Clique G (run p r)) (hx : x ∈ part p r)
    (hi : Contact G p n Y r i x) (hj : Contact G p n Y r j x)
    (e : G.Adj (p (i-1)) (p (j-1))) : False := by
  have hpos := f.pos
  have hle := f.le
  have hx' := part_sub hx
  have route := splice d f hi hj e (singleton_subset_iff.mpr hx') (Six.Route.one G x)
  by_cases hs : r = 1
  · have he : run p r = {x} := by
      have := f.singleton hs
      rw [this] at hx' ⊢
      rw [mem_singleton.mp hx']
    rw [← he] at route
    exact forbidden d f route
  rw [part,ite_eq_right hs] at hx
  let U := (run p r).erase x
  have hc : p (r-1) ∈ U := mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,f.last⟩
  obtain ⟨u,hp⟩ := finish (smaller cl x) hc
  have hd : Disjoint U (block p r n ∪ {x}) :=
    disjoint_union_right.mpr ⟨(separate d (a := 0) (b := r-1) (i := r) (by omega) le_rfl).mono_left
      (erase_subset _ _),disjoint_singleton_right.mpr (notMem_erase _ _)⟩
  have ec : G.Adj (p (r-1)) (p r) := by
    simpa only [Nat.sub_add_cancel hpos] using d.path.adj (r-1) (by omega)
  have he : U ∪ (block p r n ∪ {x}) = block p 0 n := by
    rw [← union_assoc,union_right_comm,union_comm U,singleton_union,
      show U = (run p r).erase x from rfl,
      insert_erase hx',run,merge p (Nat.zero_le r) hpos hle]
  obtain ⟨q,dq,hq,hsep,hbefore⟩ := combine d hp route hd ec he
  have ex := cl _ (mem_erase.mp hq).2 _ hx' (mem_erase.mp hq).1
  obtain ⟨b,hb,hxq⟩ := dq.path.head_on ex
  have hxs : x ∈ Y := f.sub d hx'
  have hs' : q U.card ∈ S := hsep.symm ▸ f.sep
  have hab : U.card < b := by
    rcases lt_trichotomy U.card b with h | h | h
    · exact h
    · have : q U.card = x := h.symm ▸ hxq
      exact (Finset.disjoint_left.mp d.sides.left hxs (this ▸ hs')).elim
    exact ((mem_erase.mp (hbefore b h)).1 hxq).elim
  have tiny := min q dq U.card b hab hb hs' (hxq.symm ▸ hxs) (hxq.symm ▸ ex)
  have len : U.card = r-1 := by
    rw [show U = (run p r).erase x from rfl,card_erase_of_mem hx',run,count d (i := r-1) (by omega)]
    omega
  omega

end Wow199.Alpha.Cross

end

/- AlphaCross -/
section
/- Reduction of a cross edge to a unique contact of the first run. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha
namespace Cross

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x y z : V}
  {p q : ℕ → V} {n k r i j : ℕ} {R S Y : Finset V}

theorem choose_board (d : Board G w p n k R S Y) (h : Crossing G p n S) :
    ∃ q r j, Board G w q n k R S Y ∧ First q n S r ∧
      Minimal G w n k R S Y r ∧ Contact G q n Y r j (q 0) := by
  classical
  let P := fun a => ∃ q b, Board G w q n k R S Y ∧ q a ∈ S ∧ Contact G q n Y a b (q 0)
  have hex : ∃ a, P a := by
    obtain ⟨a,b,hab,hb,ha,hs,e⟩ := h
    exact ⟨a,p,b,d,ha,hab,hb,d.inY (d.path.mem hb) hs,e⟩
  let r := Nat.find hex
  have hr : P r := Nat.find_spec hex
  obtain ⟨q,j,dq,hs,hj⟩ := hr
  have min : Minimal G w n k R S Y r :=
    fun q dq a b hab hb ha hy e => Nat.find_min' hex ⟨q,b,dq,ha,hab,hb,hy,e⟩
  have pos : 0 < r := Nat.pos_of_ne_zero (fun e => dq.first (e ▸ hs))
  refine ⟨q,r,j,dq,⟨pos,hj.later.le.trans hj.le,hs,?_⟩,min,hj⟩
  intro a ha hsa
  exact ha.not_ge (min q dq a j (ha.trans hj.later) hj.le hsa hj.mem hj.edge)

private theorem locate (d : Board G w p n k R S Y) (f : First p n S r)
    (hz : z ∈ Y) (hout : z ∉ run p r) (e : G.Adj x z) (hon : On p n z) :
    ∃ i, p i = z ∧ Contact G p n Y r i x := by
  obtain ⟨i,hi,rfl⟩ := hon
  refine ⟨i,rfl,?_,hi,hz,e⟩
  rcases lt_trichotomy i r with h | rfl | h
  · exact (hout (f.mem h)).elim
  · exact (Finset.disjoint_left.mp d.sides.left hz f.sep).elim
  exact h

private theorem pred_ne (d : Board G w p n k R S Y)
    (hi : Contact G p n Y r i x) (hj : Contact G p n Y r j y) (hne : p i ≠ p j) :
    p (i-1) ≠ p (j-1) := by
  have hi' := hi.later
  have hj' := hj.later
  have hin := hi.le
  have hjn := hj.le
  exact d.path.ne (by omega) (by omega) (fun he => hne (congrArg p (by omega)))

variable [Fintype V]

/-- Either possibility for two contacts is impossible: a route through
    the whole clique or a move shortening the first run. -/
theorem unique (d : Board G w p n k R S Y) (f : First p n S r)
    (min : Minimal G w n k R S Y r) (cl : K3.Clique G (run p r))
    (can : ∀ v ∈ part p r, Can d r v) (hj : Contact G p n Y r j (p 0))
    (x : V) (hx : x ∈ part p r) (z : V) (hz : z ∈ Y) (e : G.Adj x z) :
    z ∈ run p r ∨ z = p j := by
  by_cases hout : z ∈ run p r
  · exact .inl hout
  right
  by_contra hn
  have cx := can x hx
  have hon : On p n z := by
    obtain ⟨q,dq,_,he,same,_⟩ := cx
    exact (same _).mp (dq.path.head_on (he.symm ▸ e))
  obtain ⟨i,rfl,hi⟩ := locate d f hz hout e hon
  have fi := (cx.info f hi).2
  have fj := ((Can.base d f).info f hj).2
  have pre := together d fi fj (pred_ne d hi hj hn)
  by_cases he : x = p 0
  · subst x
    exact no_repeat d f min cl hx hi hj pre
  exact no_two d f cl (part_sub hx) (f.mem f.pos) he hi hj pre

/-- If the separator sees the protected portion, expose the old terminal
    by turning at the separator. The predecessor of the unique contact
    misses the new terminal by uniqueness. -/
theorem terminal (d : Board G w p n k R S Y) (f : First p n S r)
    (cl : K3.Clique G (run p r)) (can : ∀ v ∈ part p r, Can d r v)
    (hj : Contact G p n Y r j (p 0))
    (only : ∀ v ∈ part p r, ∀ z ∈ Y, G.Adj v z → z ∈ run p r ∨ z = p j)
    (hit : Hits G (p r) (part p r)) (z : V) (hz : z ∈ Y) (hout : z ∉ run p r)
    (hne : z ≠ p j) : ¬ G.Adj (p (r-1)) z := by
  intro e
  by_cases hs : r = 1
  · have hc : p (r-1) ∈ part p r := by rw [part,ite_eq_left hs]; exact f.last
    exact hne ((only _ hc _ hz e).resolve_left hout)
  obtain ⟨x,hx,ex⟩ := hit
  obtain ⟨q,dq,fq,h0,same,fix⟩ := can x hx
  have pos := f.pos
  have le := f.le
  have eq : G.Adj (q 0) (q r) := by
    rw [h0,fix r (by omega)]
    exact ex.symm
  let u := turn q r
  have du : Board G w u n k R S Y := dq.rotate le eq
  have fu : First u n S r := fq.turn le_rfl
  have start : u 0 = p (r-1) := by
    simp only [u,turn,ite_eq_left pos,Nat.sub_zero,fix (r-1) le_rfl]
  have stop : u (r-1) = x := by
    simp only [u,turn,ite_eq_left (show r-1 < r by omega),Nat.sub_self,h0]
  have fixed (t : ℕ) (ht : r ≤ t) : u t = p t := by
    rw [show u = turn q r from rfl,turn,ite_eq_right ht.not_gt,fix t (by omega)]
  have hon : On p n z := (same _).mp ((turn_on le).mp (du.path.head_on (start.symm ▸ e)))
  obtain ⟨i,rfl,hi⟩ := locate d f hz hout e hon
  have hri := hi.later
  have ze : G.Adj (u 0) (u i) := by rwa [start,fixed i hri.le]
  have zu : u i ∈ Y := by rwa [fixed i hri.le]
  have fi := predecessor du fu.sep hri hi.le zu ze
  rw [fixed (i-1) (by omega)] at fi
  obtain ⟨roomj,fj⟩ := (Can.base d f).info f hj
  have hroom := roomj.room
  have hjn := hj.le
  have free : Free G Y (Minus u n S) (p (j-1)) := by
    apply fu.transfer (fun t ht => (fixed t ht).symm) fj
    rw [stop]
    have hnot := f.outside d hroom.le (by omega)
    have hdiff : p (j-1) ≠ p j := d.path.ne (by omega) hjn (by omega)
    exact ⟨fun he => hnot (he.symm ▸ part_sub hx),
      fun en => hdiff ((only x hx _ roomj.prev en.symm).resolve_left hnot)⟩
  have pre := together du fi free (pred_ne d hi hj hne)
  exact no_two d f cl f.last (f.mem f.pos)
    (d.path.ne (by omega) (Nat.zero_le _) (by omega)) hi hj pre

end Cross

open Wow199.Alpha.Cross

/-- From any crossing, choose a path order whose first clique has a
    nonempty protected portion with just one later contact. -/
theorem Board.to_pin {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V} {p : ℕ → V} {n k : ℕ} {R S Y : Finset V}
    (d : Board G w p n k R S Y) (h : Crossing G p n S) :
    ∃ q Q W c s y r j, Board G w q n k R S Y ∧ Pin G q n S Y Q W c s y r j := by
  obtain ⟨q,r,j,dq,f,min,hj⟩ := choose_board d h
  obtain ⟨cl,can⟩ := fill dq f hj
  have hi := ((Can.base dq f).info f hj).1
  have only := Cross.unique dq f min cl can hj
  refine ⟨q,run q r,part q r,q (r-1),q r,q j,r,j,dq,
    f.pos,hj.later,hi.lt,rfl,rfl,rfl,f.sep,f.sub dq,cl,?_,
    ⟨q 0,f.initial dq,hj.edge.symm⟩,rfl,⟨hi.prev,hi.here,hi.next⟩,
    only,terminal dq f cl can hj only,f.trivial⟩
  unfold part
  split
  · exact .inl rfl
  exact .inr rfl

end Wow199.Alpha

end
