import PrescribedPaths.ArmStrike

/- StrikeEnds -/
section
/- The second initial run lies in the active region. Every possible
   beginning of a traversal of that run misses all active terminal
   tips except the one belonging to the run itself. -/

open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w x y z : V}
  {p q : ℕ → V} {n r t j i : ℕ} {R S Y U A : Finset V}

private theorem partition_at (hp : MaxLine G w q n) (pos : 0 < t) (ti : t ≤ i) (hi : i ≤ n) :
    Disjoint (run q t) (block q t i) ∧ run q t ∪ block q t i = block q 0 i := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨tb,bi⟩ := mem_Icc.mp hb
    have := ((hp.block_iff (by omega) (bi.trans hi)).mp hv).2
    omega
  ext v
  constructor
  · intro hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp h <;>
      obtain ⟨lo,up⟩ := mem_Icc.mp hb <;> exact block_mem (Nat.zero_le _) (by omega)
  intro hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨lo,up⟩ := mem_Icc.mp hb
  rcases lt_or_ge b t with lt | le
  · exact mem_union_left _ (block_mem lo (by omega))
  exact mem_union_right _ (block_mem le up)

variable [Fintype V]

theorem run_sub (a : Strike G w p q n r t j R S Y U) :
    run q t ⊆ Y \ (run p r ∪ U) := by
  have side := (a.guard.end_block a.reach a.start).2
  intro v hv
  obtain ⟨i,hi,rfl⟩ := a.first.index hv
  have in' := hi.le.trans a.first.le
  have stop := a.first.early i hi
  have on : On p n (q i) := a.reach.same.mp ⟨i,in',rfl⟩
  have bound := hi.trans (a.later.trans a.before)
  refine mem_sdiff.mpr ⟨a.guard.road.inY on (fun s => stop (mem_union_left _ s)),?_⟩
  intro h
  rcases mem_union.mp h with left | right
  · exact bound.not_ge ((side _ in').mp left).le
  exact stop (mem_union_right _ right)

theorem last_in_arm (a : Strike G w p q n r t j R S Y U) : q n ∈ run p r := by
  have side := (a.guard.end_block a.reach a.start).2
  have := a.guard.first.pos
  have := a.guard.first.le
  exact (side _ le_rfl).mpr (by omega)

theorem remain_position (a : Strike G w p q n r t j R S Y U)
    (hz : z ∈ (Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q (t-1))) :
    ∃ i, t < i ∧ i < n ∧ q i = z ∧ q (i+1) ∈ S ∪ U := by
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  obtain ⟨tip,active⟩ := mem_inter.mp hz
  rcases minus.mp tip with rfl | ⟨i,hi,ht,rfl⟩
  · exact ((mem_sdiff.mp active).2 (mem_union_left _ a.last_in_arm)).elim
  have le := a.first.ge ht
  have notPrev : i ≠ t-1 := fun e => ne (congrArg q e)
  have notSame : t ≠ i := by
    rintro rfl
    exact a.guard.turn_gap a.reach hi a.first.sep ht
  exact ⟨i,by omega,hi,rfl,ht⟩

private theorem active_edge (_a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ Y \ (run p r ∪ U)) (hy : y ∈ Y \ (run p r ∪ U))
    (e : G.Adj x y) : (shelter G p r).Adj x y :=
  ⟨e,fun h => ((mem_sdiff.mp hx).2 (mem_union_left _ h)).elim,
    fun h => ((mem_sdiff.mp hy).2 (mem_union_left _ h)).elim⟩

/-- A traversal inside the active region loses no edge when the
    original arm is frozen. -/
theorem active_route (a : Strike G w p q n r t j R S Y U)
    (sub : A ⊆ Y \ (run p r ∪ U)) (path : Six.Route G A x y) :
    Six.Route (shelter G p r) A x y := by
  obtain ⟨l,hl,rfl,ends⟩ := path
  refine ⟨l,⟨hl.1,hl.2.1,?_⟩,rfl,ends⟩
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact a.active_edge
    (sub (List.mem_toFinset.mpr (List.getElem_mem (by omega))))
    (sub (List.mem_toFinset.mpr (List.getElem_mem hi)))
    (List.isChain_iff_getElem.mp hl.2.2 i hi)

/-- The route starting at the first new separator would reach the
    next separator by way of the universal vertex and the unused tail. -/
theorem deny_initial (a : Strike G w p q n r t j R S Y U)
    (hi : i < n) (root : q (i+1) ∈ S ∪ U)
    (path : Six.Route (shelter G p r) (block q 0 i) (q t) y) : False := by
  have line := a.reach.maxLine a.guard.path
  obtain ⟨dis,full⟩ := partition_at line (Nat.zero_lt_succ i) hi le_rfl
  rw [run,Nat.succ_sub_one] at dis full
  have cap := (through path).join (Six.Route.one (K3.plus (shelter G p r)) none)
    (disjoint_singleton_right.mpr (by simp)) trivial
  rw [union_comm,singleton_union] at cap
  have tail := through (block_route line.toLine hi le_rfl).back
  have both := cap.join tail (disjoint_insert_left.mpr
    ⟨by simp,(disjoint_image (Option.some_injective V)).mpr dis⟩) trivial
  rw [insert_union,← image_union,full] at both
  exact (a.guard.turn_gate a.reach).no_route
    (mem_insert_of_mem (mem_image_of_mem _ a.first.sep))
    (mem_insert_of_mem (mem_image_of_mem _ root)) both
    (fun _ h => on_rise_iff.mp h) (fun _ h => .inl (on_rise_iff.mpr h))

theorem remain_loose (a : Strike G w p q n r t j R S Y U) :
    Apart G (loose G q t) ((Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q (t-1))) := by
  have line := a.reach.maxLine a.guard.path
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨i,ti,hi,rfl,_⟩ := a.remain_position hz
    obtain ⟨b,hb,eq⟩ := a.first.index (loose_sub hx)
    have := line.inj (hb.le.trans a.first.le) hi.le eq
    omega
  intro x hx z hz e
  have active := (mem_inter.mp (mem_erase.mp hz).2).2
  obtain ⟨i,ti,hi,rfl,root⟩ := a.remain_position hz
  obtain ⟨y,traversal⟩ := mem_loose.mp hx
  obtain ⟨dis,full⟩ := partition_at line a.first.pos ti.le hi.le
  have ed := a.active_edge active (a.run_sub (loose_sub hx)) e.symm
  have route := (block_route line.toLine ti.le hi.le).join
    (a.active_route a.run_sub traversal) dis.symm ed
  rw [union_comm,full] at route
  exact a.deny_initial hi root route

theorem remain_size (a : Strike G w p q n r t j R S Y U) :
    ((Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q (t-1))).card + 1 =
      (S ∪ U).card := by
  have tip := a.first.last_tip
  have active := a.run_sub (a.first.mem (show t-1 < t by have := a.first.pos; omega))
  exact (card_erase_add_one (mem_inter.mpr ⟨tip,active⟩)).trans (a.guard.turn_count a.reach)

theorem remain_stable (a : Strike G w p q n r t j R S Y U) :
    Stable G ((Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q (t-1))) := by
  have st := a.guard.active_stable inter_subset_right (a.guard.turn_stable a.reach)
  exact fun _ hx _ hy => st _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2

/-- An arbitrary independent family of traversable tips may be added
    to all remaining terminals. -/
theorem remain_total (a : Strike G w p q n r t j R S Y U) :
    K3.independenceNumber G (loose G q t) + (S ∪ U).card ≤
      K3.independenceNumber G (Y \ (run p r ∪ U)) + 1 := by
  let B := (Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))).erase (q (t-1))
  obtain ⟨L,sub,valid,eq⟩ := maximum_stable G (loose G q t)
  have left : L ⊆ Y \ (run p r ∪ U) := (sub.trans loose_sub).trans a.run_sub
  have right : B ⊆ Y \ (run p r ∪ U) := (erase_subset ..).trans inter_subset_right
  have apart : Apart G L B := ⟨a.remain_loose.1.mono_left sub,
    fun _ hx => a.remain_loose.2 _ (sub hx)⟩
  have size : B.card + 1 = (S ∪ U).card := a.remain_size
  have bound := stable_le_independence (union_subset left right)
    (apart.join_stable valid a.remain_stable)
  rw [card_union_of_disjoint apart.1,eq] at bound
  omega

end Wow199.Alpha.Road.Strike

end

/- StrikePivot -/
section
/- Local rotations may expose different witnesses for different contacts.
   The two turns below leave the whole locally reordered run in place
   behind its separator, which makes a second contact too close. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w x : V} {p q : ℕ → V} {n r t j i k : ℕ} {R S Y U : Finset V}

private theorem clear_roots (a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ Y \ (run p r ∪ U)) : x ∉ S ∪ U := by
  obtain ⟨hy,out⟩ := mem_sdiff.mp hx
  intro h
  exact (mem_union.mp h).elim (Finset.disjoint_left.mp a.guard.road.sides.left hy)
    (fun hu => out (mem_union_right _ hu))

private theorem ordered_miss (a : Strike G w p q n r t j R S Y U)
    (hi : i ∈ chances (shelter G p r) q n (Y \ (run p r ∪ U)) t)
    (hk : k ∈ chances (shelter G p r) q n (Y \ (run p r ∪ U)) t)
    (ik : i < k) : ¬G.Adj (q (i-1)) (q (k-1)) := by
  let F := shelter G p r
  obtain ⟨ti,_,_,y,hy,ey⟩ := mem_chances.mp hi
  obtain ⟨tk,kn,yk,z,hz,ez⟩ := mem_chances.mp hk
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hz
  have reach := (hv.extend a.first.le .base).reach a.reach
  have root : v t ∈ S ∪ U := by rw [hv.last]; exact a.first.sep
  have out : v k ∉ S ∪ U := by rw [hv.fixed tk.le]; exact a.clear_roots yk
  have edge : F.Adj (v 0) (v k) := by rw [hv.fixed tk.le]; exact ez.symm
  have active := (a.guard.cross_positions reach tk kn root out edge).2.2
  have first := reach.rotate kn edge
  have initial : turn v k 0 = v (k-1) := by simp [turn,show 0 < k by omega]
  have free : turn v k 0 ∉ run p r := by
    rw [initial]
    exact fun h => (mem_sdiff.mp active).2 (mem_union_left _ h)
  intro bad
  have next : F.Adj (turn v k 0) (turn v k (k-i)) := by
    apply a.guard.keep first.first free
    rw [initial,hv.fixed (by omega : t ≤ k-1),turn,ite_eq_left (by omega),
      show k-1-(k-i) = i-1 by omega,hv.fixed (by omega)]
    exact bad.symm
  let s := turn (turn v k) (k-i)
  have second : Reach F p n s := first.rotate (by omega : k-i ≤ n) next
  have newHead : s 0 = q i := by
    rw [show s = turn (turn v k) (k-i) from rfl,turn,ite_eq_left (by omega),Nat.sub_zero,
      turn,ite_eq_left (by omega),show k-1-(k-i-1) = i by omega,hv.fixed ti.le]
  have back (l : ℕ) (hl : l ≤ t) : s (k-1-l) = v l := by
    unfold s
    rw [turn,ite_eq_right (by omega),turn,ite_eq_left (by omega),
      show k-1-(k-1-l) = l by omega]
  have short := ShortHead.line_part (a.reach.line a.guard.path.toLine) a.first.le
  have front := ShortHead.moving_front short a.first.pos hy
  rw [← ShortHead.front_same hv short] at front
  obtain ⟨l,lt,eq⟩ := ShortHead.mem_front.mp front
  have sep : s (k-1-t) ∈ S ∪ U := by rw [back _ le_rfl]; exact root
  have notRoot : s (k-1-l) ∉ S ∪ U := by
    rw [back _ lt.le,eq]
    obtain ⟨u,hu,rfl⟩ := mem_moving.mp hy
    exact a.guard.no_root ((hu.extend a.first.le .base).reach a.reach)
  have close : F.Adj (s 0) (s (k-1-l)) := by rw [newHead,back _ lt.le,eq]; exact ey
  have := a.least.distance a.guard.path.toLine second sep
    (by omega : k-1-t < k-1-l) (by omega) notRoot close
  omega

/-- Predecessors of distinct later contacts are independent in G. -/
theorem sent_stable (a : Strike G w p q n r t j R S Y U) :
    Stable G (sent (shelter G p r) q n (Y \ (run p r ∪ U)) t) := by
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := in_sent.mp hx
  obtain ⟨k,hk,rfl⟩ := in_sent.mp hy
  rcases lt_trichotomy i k with lt | rfl | lt
  · exact a.ordered_miss hi hk lt e
  · exact e.ne rfl
  exact a.ordered_miss hk hi lt e.symm

theorem sent_size (a : Strike G w p q n r t j R S Y U) :
    (sent (shelter G p r) q n (Y \ (run p r ∪ U)) t).card =
      (chances (shelter G p r) q n (Y \ (run p r ∪ U)) t).card := by
  refine card_image_of_injOn ?_
  intro i hi k hk eq
  obtain ⟨ti,ni,_⟩ := mem_chances.mp hi
  obtain ⟨tk,nk,_⟩ := mem_chances.mp hk
  have := (a.reach.line a.guard.path.toLine).inj
    (by omega : i-1 ≤ n) (by omega : k-1 ≤ n) eq
  omega

theorem advance_size (a : Strike G w p q n r t j R S Y U) :
    (advance (shelter G p r) q n (Y \ (run p r ∪ U)) t).card =
      (chances (shelter G p r) q n (Y \ (run p r ∪ U)) t).card := by
  exact card_image_of_injOn (fun _ hi _ hk e => (a.reach.line a.guard.path.toLine).inj
    (mem_chances.mp hi).2.1 (mem_chances.mp hk).2.1 e)

/-- Every active neighbor of an exposed first point outside the local
    run occurs later on the path, hence is one of the promoted points. -/
theorem advance_apart (a : Strike G w p q n r t j R S Y U) :
    Apart G (moving (shelter G p r) q t)
      ((Y \ (run p r ∪ U)) \ (run q t ∪ advance (shelter G p r) q n (Y \ (run p r ∪ U)) t)) := by
  have inside := ShortHead.moving_front
    (ShortHead.line_part (a.reach.line a.guard.path.toLine) a.first.le) a.first.pos
  have away : ∀ x ∈ moving (shelter G p r) q t, x ∉ run p r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := ShortHead.mem_front.mp (inside hx)
    have outside : q 0 ∉ run p r :=
      fun h => (mem_sdiff.mp a.start).2 (mem_union_left _ h)
    obtain ⟨_,_,late⟩ := (a.guard.road.arm_shape a.guard.first a.reach).resolve_left
      (fun h => outside (h.1 _ a.guard.first.pos))
    have it := hi.trans (a.later.trans a.before)
    have miss := late (n-i) (by omega) (Nat.sub_le n i)
    rwa [rev,Nat.sub_sub_self (by omega : i ≤ n)] at miss
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := ShortHead.mem_front.mp (inside hx)
    exact (mem_sdiff.mp hy).2 (mem_union_left _ (a.first.mem hi))
  intro x hx y hy e
  obtain ⟨mem,out⟩ := mem_sdiff.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  have reach := (hv.extend a.first.le .base).reach a.reach
  have kept := a.guard.keep reach.first (away _ hx) e
  obtain ⟨i,hi,rfl⟩ := a.reach.same.mpr (reach.stays (a.guard.path.toSealed) kept)
  have ti : t < i := by
    rcases lt_trichotomy i t with lt | rfl | lt
    · exact (out (mem_union_left _ (a.first.mem lt))).elim
    · exact (a.clear_roots mem a.first.sep).elim
    exact lt
  exact out (mem_union_right _ (mem_advance.mpr
    ⟨i,mem_chances.mpr ⟨ti,hi,mem,_,hx,kept.symm⟩,rfl⟩))

end Wow199.Alpha.Road.Strike

end

/- StrikePred -/
section
/- A contact from a locally movable end can be used as a new strike.
   Its predecessor is a reachable end outside the frozen arm. Thus the
   shelter retains all its incident edges, even in the original graph. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Strike

private theorem compose_reach {V : Type} {F : SimpleGraph V} {p q v : ℕ → V} {n : ℕ}
    (h : Reach F p n q) (next : Reach F q n v) : Reach F p n v := by
  induction next with
  | base => exact h
  | flip _ ih => exact ih.flip
  | rotate _ hi e ih => exact ih.rotate hi e

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w x y : V} {p q : ℕ → V} {n r t j i : ℕ} {R S Y U : Finset V}

/-- Preserve the run as a set and all positions starting at its root. -/
theorem chance_order (a : Strike G w p q n r t j R S Y U)
    (hi : i ∈ chances (shelter G p r) q n (Y \ (run p r ∪ U)) t) :
    ∃ v, LeftReach (shelter G p r) q t v ∧
      Strike G w p v n r t i R S Y U ∧ run v t = run q t := by
  obtain ⟨ti,lim,hy,z,hz,e⟩ := mem_chances.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hz
  have eq : run v t = run q t := by
    have h := ShortHead.front_same hv
      (ShortHead.line_part (a.reach.line a.guard.path.toLine) a.first.le)
    rwa [ShortHead.front_block a.first.pos,ShortHead.front_block a.first.pos] at h
  have first : First v n (S ∪ U) t := by
    refine ⟨a.first.pos,a.first.le,by rw [hv.last]; exact a.first.sep,?_⟩
    intro m hm
    have h : v m ∈ run v t := block_mem (Nat.zero_le _) (by omega)
    rw [eq] at h
    obtain ⟨k,hk,he⟩ := a.first.index h
    rw [← he]
    exact a.first.early _ hk
  have out : q i ∉ S ∪ U := by
    obtain ⟨iy,iu⟩ := mem_sdiff.mp hy
    exact fun h => (mem_union.mp h).elim (Finset.disjoint_left.mp a.guard.road.sides.left iy)
      (fun hu => iu (mem_union_right _ hu))
  refine ⟨v,hv,⟨a.guard,(hv.extend a.first.le .base).reach a.reach,first,ti,lim,?_,?_,
    a.least⟩,eq⟩
  · rwa [hv.fixed ti.le]
  rw [hv.fixed ti.le]
  exact e.symm

theorem pred_in (a : Strike G w p q n r t j R S Y U) :
    q (j-1) ∈ Y \ (run p r ∪ U) :=
  (a.guard.cross_positions a.reach a.later a.le a.first.sep a.outside a.edge).2.2

/-- The reversed run follows its root in the turned order. Every vertex
    of the run is within t positions of that root, contrary to minimality
    if it sees the newly exposed end. -/
theorem pred_run (a : Strike G w p q n r t j R S Y U) :
    Apart G {q (j-1)} (run q t) := by
  have far := a.distance
  have pos := a.first.pos
  have le := a.le
  have line := a.reach.line a.guard.path.toLine
  constructor
  · apply disjoint_singleton_left.mpr
    intro h
    obtain ⟨k,hk,eq⟩ := a.first.index h
    have := line.inj (by omega) (by omega) eq
    omega
  intro x hx y hy e
  obtain rfl := mem_singleton.mp hx
  obtain ⟨m,hm,rfl⟩ := a.first.index hy
  have rotated := a.reach.rotate a.le a.edge
  have back (k : ℕ) (hk : k ≤ t) : turn q j (j-1-k) = q k := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-k) = k by omega]
  have sep : turn q j (j-1-t) ∈ S ∪ U := by rw [back _ le_rfl]; exact a.first.sep
  have out : turn q j (j-1-m) ∉ S ∪ U := by rw [back _ hm.le]; exact a.first.early m hm
  have edge : (shelter G p r).Adj (turn q j 0) (turn q j (j-1-m)) := by
    rw [back _ hm.le,turn,ite_eq_left (by omega),Nat.sub_zero]
    exact a.guard.keep (a.reach.prev_mem a.le a.edge)
      (fun h => (mem_sdiff.mp a.pred_in).2 (mem_union_left _ h)) e
  have := a.least.distance a.guard.path.toLine rotated sep
    (by omega : j-1-t < j-1-m) (by omega) out edge
  omega

/-- The turned gate excludes every terminal in this order. -/
theorem pred_minus (a : Strike G w p q n r t j R S Y U) :
    Apart G {q (j-1)} (Minus q n (S ∪ U)) := by
  have pos := a.first.pos
  have far := a.distance
  have ap := second_tip_all (a.reach.line a.guard.path.toLine)
    (fun _ h => a.guard.no_root (compose_reach a.reach h))
    (a.guard.turn_gate (a.reach.rotate a.le a.edge)) ⟨pos,by omega⟩
    a.le a.first.sep a.outside a.edge
  refine ⟨ap.1,?_⟩
  intro x hx y hy e
  obtain rfl := mem_singleton.mp hx
  exact ap.2 _ (mem_singleton_self _) _ hy
    (a.guard.keep (a.reach.prev_mem a.le a.edge)
      (fun h => (mem_sdiff.mp a.pred_in).2 (mem_union_left _ h)) e)

/-- A later terminal survives a local reordering. Any terminal which
    can change is inside the first run, already excluded separately. -/
private theorem one_pred (a : Strike G w p q n r t j R S Y U)
    (hx : x ∈ sent (shelter G p r) q n (Y \ (run p r ∪ U)) t) :
    x ∈ Y \ (run p r ∪ U) ∧ x ∈ ends (shelter G p r) p n ∧
      ∀ y ∈ run q t ∪ Minus q n (S ∪ U), x ≠ y ∧ ¬G.Adj x y := by
  obtain ⟨i,hi,rfl⟩ := in_sent.mp hx
  obtain ⟨v,hv,b,eq⟩ := a.chance_order hi
  have later := b.later
  rw [← hv.fixed (by omega : t ≤ i-1)]
  refine ⟨b.pred_in,b.reach.prev_mem b.le b.edge,?_⟩
  intro y hy
  have run_case (h : y ∈ run q t) : v (i-1) ≠ y ∧ ¬G.Adj (v (i-1)) y := by
    rw [← eq] at h
    exact ⟨fun e => disjoint_singleton_left.mp b.pred_run.1 (e.symm ▸ h),
      b.pred_run.2 _ (mem_singleton_self _) _ h⟩
  have end_case (h : y ∈ Minus v n (S ∪ U)) : v (i-1) ≠ y ∧ ¬G.Adj (v (i-1)) y :=
    ⟨fun e => disjoint_singleton_left.mp b.pred_minus.1 (e.symm ▸ h),
      b.pred_minus.2 _ (mem_singleton_self _) _ h⟩
  rcases mem_union.mp hy with h | h
  · exact run_case h
  rcases minus.mp h with rfl | ⟨m,hm,hs,rfl⟩
  · exact end_case (minus.mpr (.inl (hv.fixed a.first.le).symm))
  by_cases mt : m < t
  · exact run_case (a.first.mem mt)
  exact end_case (minus.mpr (.inr ⟨m,hm,by rwa [hv.fixed (by omega)],hv.fixed (by omega)⟩))

theorem sent_sub (a : Strike G w p q n r t j R S Y U) :
    sent (shelter G p r) q n (Y \ (run p r ∪ U)) t ⊆ Y \ (run p r ∪ U) :=
  fun _ h => (a.one_pred h).1

theorem sent_ends (a : Strike G w p q n r t j R S Y U) :
    sent (shelter G p r) q n (Y \ (run p r ∪ U)) t ⊆ ends (shelter G p r) p n :=
  fun _ h => (a.one_pred h).2.1

theorem sent_run (a : Strike G w p q n r t j R S Y U) :
    Apart G (sent (shelter G p r) q n (Y \ (run p r ∪ U)) t) (run q t) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · exact fun _ hx hy => ((a.one_pred hx).2.2 _ (mem_union_left _ hy)).1 rfl
  exact fun _ hx _ hy => ((a.one_pred hx).2.2 _ (mem_union_left _ hy)).2

theorem sent_minus (a : Strike G w p q n r t j R S Y U) :
    Apart G (sent (shelter G p r) q n (Y \ (run p r ∪ U)) t) (Minus q n (S ∪ U)) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · exact fun _ hx hy => ((a.one_pred hx).2.2 _ (mem_union_right _ hy)).1 rfl
  exact fun _ hx _ hy => ((a.one_pred hx).2.2 _ (mem_union_right _ hy)).2

theorem sent_empty (a : Strike G w p q n r t j R S Y U) :
    Apart G (sent (shelter G p r) q n (Y \ (run p r ∪ U)) t)
      (Minus q n (S ∪ U) ∩ (Y \ (run p r ∪ U))) :=
  ⟨a.sent_minus.1.mono_right inter_subset_left,
    fun _ hx _ hy => a.sent_minus.2 _ hx _ (mem_inter.mp hy).1⟩

end Wow199.Alpha.Road.Strike

end

/- StrikeCount -/
section
/- Simultaneous accounting for the second crossing. Work in G for
   independence, and in the shelter only for the order of the path. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w x : V} {p q : ℕ → V} {n r t j i k : ℕ} {R S Y U A : Finset V}

theorem chance (a : Strike G w p q n r t j R S Y U) :
    j ∈ chances (shelter G p r) q n (Y \ (run p r ∪ U)) t :=
  mem_chances.mpr ⟨a.later,a.le,a.inner,_,LeftReach.first .base,a.edge.symm⟩

theorem pathG (a : Strike G w p q n r t j R S Y U) : Road G w q n R S Y :=
  a.guard.road.reach (arm_reach a.reach)

theorem charge (a : Strike G w p q n r t j R S Y U)
    (sub : A ⊆ loose G q t) (st : Stable G A) :
    ∃ B ⊆ Y \ (run p r ∪ U), Stable G B ∧
      B.card + 1 = (S ∪ U).card +
        (advance (shelter G p r) q n (Y \ (run p r ∪ U)) t).card + A.card := by
  let W := Y \ (run p r ∪ U)
  let M := (Minus q n (S ∪ U) ∩ W).erase (q (t-1))
  let P := sent (shelter G p r) q n W t
  have ma : M ⊆ Minus q n (S ∪ U) ∩ W := erase_subset ..
  have ar := sub.trans loose_sub
  have am : Apart G A M := ⟨a.remain_loose.1.mono_left sub,
    fun _ h => a.remain_loose.2 _ (sub h)⟩
  have sep : Apart G P (A ∪ M) := by
    refine ⟨disjoint_union_right.mpr
      ⟨a.sent_run.1.mono_right ar,a.sent_empty.1.mono_right ma⟩,?_⟩
    intro v hv z hz
    exact (mem_union.mp hz).elim (fun h => a.sent_run.2 _ hv _ (ar h))
      (fun h => a.sent_empty.2 _ hv _ (ma h))
  refine ⟨P ∪ (A ∪ M),union_subset a.sent_sub
    (union_subset (ar.trans a.run_sub) (ma.trans inter_subset_right)),
    sep.join_stable a.sent_stable (am.join_stable st a.remain_stable),?_⟩
  have sz : M.card + 1 = (S ∪ U).card := a.remain_size
  have eq : P.card = (advance (shelter G p r) q n (Y \ (run p r ∪ U)) t).card :=
    a.sent_size.trans a.advance_size.symm
  rw [card_union_of_disjoint sep.1,card_union_of_disjoint am.1,eq,← sz]
  omega

/-- This bound uses no upper bound on the independence number. -/
theorem charge_total (a : Strike G w p q n r t j R S Y U) :
    (S ∪ U).card + (advance (shelter G p r) q n (Y \ (run p r ∪ U)) t).card +
      K3.independenceNumber G (loose G q t) ≤
      K3.independenceNumber G (Y \ (run p r ∪ U)) + 1 := by
  obtain ⟨A,hA,st,eq⟩ := maximum_stable G (loose G q t)
  obtain ⟨B,hB,hi,sz⟩ := a.charge hA st
  rw [← eq,← sz]
  exact Nat.add_le_add_right (stable_le_independence hB hi) _

theorem tight (a : Strike G w p q n r t j R S Y U)
    (bound : K3.independenceNumber G (Y \ (run p r ∪ U)) ≤ (S ∪ U).card + 1) :
    advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j} ∧
      K3.Clique G (loose G q t) := by
  have yes : q j ∈ advance (shelter G p r) q n (Y \ (run p r ∪ U)) t :=
    mem_advance.mpr ⟨_,a.chance,rfl⟩
  have pos := card_pos.mpr ⟨_,yes⟩
  have v : q 0 ∈ loose G q t := mem_loose.mpr
    ⟨_,block_route a.pathG.path.toLine (Nat.zero_le _) (by have := a.first.le; omega)⟩
  have one : 1 ≤ K3.independenceNumber G (loose G q t) := by
    have st : Stable G {q 0} := fun _ h _ g e =>
      e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
    simpa only [card_singleton] using stable_le_independence (singleton_subset_iff.mpr v) st
  have := a.charge_total
  refine ⟨?_,K3.clique_of_independence_le_one (by omega)⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr yes) (by rw [card_singleton]; omega)).symm

/- If every pair of possible ends of a traversal is adjacent, close
    the original traversal and break it anywhere. -/
omit [Fintype V] in
theorem complete_run (l : Line G q n) (f : First q n S t)
    (cl : K3.Clique G (loose G q t)) : K3.Clique G (run q t) := by
  have h := f.pos
  have line := ShortHead.line_part l (show t-1 ≤ n by have := f.le; omega)
  have path := block_route line (Nat.zero_le _) le_rfl
  by_cases eq : t = 1
  · rw [f.singleton eq]
    exact fun _ ha _ hb ne => (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  have e := cl _ (mem_loose.mpr ⟨_,path⟩) _ (mem_loose.mpr ⟨_,path.back⟩)
    (line_ne line (Nat.zero_le _) le_rfl (by omega))
  have all : run q t ⊆ loose G q t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := f.index hx
    have initial : Reach G q (t-1) q := .base
    obtain ⟨v,hv,first⟩ := initial.cycle_start line e (show i ≤ t-1 by omega)
    have same : block v 0 (t-1) = run q t := by
      ext z
      constructor
      · intro hz
        obtain ⟨b,hb,rfl⟩ := hv.same.mp (block_on le_rfl hz)
        exact block_mem (Nat.zero_le _) hb
      intro hz
      obtain ⟨b,hb,rfl⟩ := hv.same.mpr (block_on le_rfl hz)
      exact block_mem (Nat.zero_le _) hb
    apply mem_loose.mpr
    rw [← same,← first]
    exact ⟨_,block_route (hv.line line) (Nat.zero_le _) le_rfl⟩
  exact fun _ hx _ hy => cl _ (all hx) _ (all hy)

theorem second_clique (a : Strike G w p q n r t j R S Y U)
    (bound : K3.independenceNumber G (Y \ (run p r ∪ U)) ≤ (S ∪ U).card + 1) :
    K3.Clique G (run q t) :=
  complete_run a.pathG.path.toLine a.first (a.tight bound).2

theorem near_stable (a : Strike G w p q n r t j R S Y U) :
    ∃ B ⊆ (Y \ (run p r ∪ U)) \ (run q t ∪ {q j}),
      Stable G B ∧ B.card = (S ∪ U).card := by
  let W := Y \ (run p r ∪ U)
  let M := (Minus q n (S ∪ U) ∩ W).erase (q (t-1))
  let v := q (j-1)
  have right : M ⊆ W \ (run q t ∪ {q j}) := by
    intro z hz
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_erase.mp hz).2).2,?_⟩
    obtain ⟨i,ti,hi,rfl,root⟩ := a.remain_position hz
    intro h
    rcases mem_union.mp h with he | he
    · obtain ⟨b,hb,eq⟩ := a.first.index he
      have := a.pathG.path.inj (hb.le.trans a.first.le) hi.le eq
      omega
    have := a.pathG.path.inj hi.le a.le (mem_singleton.mp he)
    subst i
    obtain ⟨hy,out⟩ := mem_sdiff.mp a.after
    exact (mem_union.mp root).elim (Finset.disjoint_left.mp a.guard.road.sides.left hy)
      (fun hu => out (mem_union_right _ hu))
  have left : v ∈ W \ (run q t ∪ {q j}) := by
    refine mem_sdiff.mpr ⟨a.pred_in,fun h => (mem_union.mp h).elim
      (disjoint_singleton_left.mp a.pred_run.1) ?_⟩
    have h := a.later
    have hj := a.le
    exact fun he => line_ne a.pathG.path.toLine (by omega : j-1 ≤ n) hj (by omega)
      (mem_singleton.mp he)
  have ma : M ⊆ Minus q n (S ∪ U) := (erase_subset ..).trans inter_subset_left
  have ap : Apart G {v} M := ⟨a.pred_minus.1.mono_right ma,
    fun _ h _ g => a.pred_minus.2 _ h _ (ma g)⟩
  have st : Stable G {v} := fun _ h _ g e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
  refine ⟨{v} ∪ M,union_subset (singleton_subset_iff.mpr left) right,
    ap.join_stable st a.remain_stable,?_⟩
  rw [card_union_of_disjoint ap.1,card_singleton,Nat.add_comm]
  exact a.remain_size

theorem exact_rest (a : Strike G w p q n r t j R S Y U)
    (bound : K3.independenceNumber G (Y \ (run p r ∪ U)) ≤ (S ∪ U).card + 1) :
    K3.independenceNumber G ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j})) = (S ∪ U).card := by
  obtain ⟨B,hB,hi,sz⟩ := a.near_stable
  have lower := stable_le_independence hB hi
  rw [sz] at lower
  apply le_antisymm _ lower
  obtain ⟨C,hC,st,eq⟩ := maximum_stable G ((Y \ (run p r ∪ U)) \ (run q t ∪ {q j}))
  have ap := a.advance_apart
  rw [(a.tight bound).1] at ap
  have sub : ({q 0} : Finset V) ⊆ moving (shelter G p r) q t :=
    singleton_subset_iff.mpr (LeftReach.first .base)
  have sep : Apart G {q 0} C :=
    ⟨ap.1.mono sub hC,fun _ h _ g => ap.2 _ (sub h) _ (hC g)⟩
  have sing : Stable G {q 0} := fun _ h _ g e =>
    e.ne ((mem_singleton.mp h).trans (mem_singleton.mp g).symm)
  have upper := (stable_le_independence (union_subset (singleton_subset_iff.mpr a.start)
    (hC.trans sdiff_subset)) (sep.join_stable sing st)).trans bound
  rw [card_union_of_disjoint sep.1,card_singleton,eq] at upper
  omega

end Wow199.Alpha.Road.Strike

namespace Wow199.Alpha.OneContact
open Road
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p q : ℕ → V} {n r j k t i : ℕ} {R S Y : Finset V}

/-- The remaining independence allowance is spent exactly at the
    second crossing. All four conclusions concern the same ordering. -/
theorem double (d : OneContact G w p n k R S Y r j)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k)
    (a : Strike G w p q n r t i R S Y {p j}) :
    K3.Clique G (run p r) ∧ K3.Clique G (run q t) ∧
    advance (shelter G p r) q n (Y \ (run p r ∪ {p j})) t = {q i} ∧
    K3.independenceNumber G ((Y \ (run p r ∪ {p j})) \ (run q t ∪ {q i})) = k+1 := by
  have bound : K3.independenceNumber G (Y \ (run p r ∪ {p j})) ≤ (S ∪ {p j}).card + 1 :=
    by rw [d.count,(d.second hc hs ht).1]
  exact ⟨a.first_clique (by rw [d.count]; exact d.bound),a.second_clique bound,
    (a.tight bound).1,(a.exact_rest bound).trans d.count⟩

end Wow199.Alpha.OneContact

end
