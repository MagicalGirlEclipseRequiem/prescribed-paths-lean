import PrescribedPaths.FourthCase

/- ShortHeadChoice -/
section
/- Rotations with a fixed final vertex. At each stage stop just before
   the first vertex which cannot be exposed, minimizing its position
   over reachable orders. The same construction on the shorter line
   may change the initial order but preserves all later contacts. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q r v : ℕ → V}
  {n m t i j l : ℕ} {x : V}

namespace LeftReach

theorem extend (h : LeftReach G q t r) (ht : t ≤ n) (hq : LeftReach G p n q) :
    LeftReach G p n r := by
  induction h with
  | base => exact hq
  | rotate _ hi e ih => exact ih.rotate (hi.trans ht) e

theorem trans (h : LeftReach G p n q) (h' : LeftReach G q n r) :
    LeftReach G p n r := h'.extend le_rfl h

theorem fixed (h : LeftReach G p n q) (hi : n ≤ i) : q i = p i := by
  induction h with
  | base => rfl
  | rotate _ hj _ ih => rwa [turn,ite_eq_right (by omega)]

theorem line (h : LeftReach G p n q) (hp : Line G p n) : Line G q n :=
  (h.reach .base).line hp

theorem same (h : LeftReach G p n q) : On q n x ↔ On p n x := (h.reach .base).same

/-- A left rotation is undone at the same pivot. -/
theorem reverse (h : LeftReach G p n q) (hp : Line G p n) : LeftReach G q n p := by
  induction h with
  | base => exact .base
  | @rotate r h i hi e ih =>
    have pos : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
    have e' : G.Adj (turn r i 0) (turn r i i) := by
      simpa [turn,pos,Nat.sub_add_cancel pos] using (h.line hp).adj (i-1) (by omega)
    have eq : turn (turn r i) i = r := by
      funext a
      by_cases ha : a < i
      · simp only [turn,ite_eq_left ha,ite_eq_left (show i-1-a < i by omega)]
        rw [show i-1-(i-1-a)=a by omega]
      simp [turn,ha]
    have inv : LeftReach G (turn r i) n (turn (turn r i) i) := .rotate .base hi e'
    rw [eq] at inv
    exact inv.trans ih

variable [Fintype V]

theorem lift_moving (h : LeftReach G p n q) (ht : t ≤ n) :
    moving G q t ⊆ moving G p n := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_moving.mp ha
  exact (hr.extend ht h).first

theorem moving_eq (h : LeftReach G p n q) (hp : Line G p n) :
    moving G q n = moving G p n :=
  Subset.antisymm (h.lift_moving le_rfl) ((h.reverse hp).lift_moving le_rfl)

end LeftReach

variable [Fintype V]

theorem moving_on (hx : x ∈ moving G p n) : On p n x := by
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hx
  exact hq.same.mp ⟨0,Nat.zero_le _,rfl⟩

theorem moving_last (hp : Line G p n) (hn : 0 < n) : p n ∉ moving G p n := by
  intro hx
  obtain ⟨q,hq,eq⟩ := mem_moving.mp hx
  exact line_ne (hq.line hp) (Nat.zero_le _) le_rfl hn.ne (eq.trans hq.last.symm)

variable [DecidableEq V]

namespace ShortHead

/-- The first t vertices, with the pivot at position t excluded. -/
def front (q : ℕ → V) (t : ℕ) : Finset V := (range t).image q

omit [Fintype V] in
theorem mem_front : x ∈ front q t ↔ ∃ i, i < t ∧ q i = x := by
  simp only [front,mem_image,mem_range]

omit [Fintype V] in
theorem front_block (ht : 0 < t) : front q t = block q 0 (t-1) := by
  ext a
  simp only [mem_front,block,mem_image,mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,⟨Nat.zero_le _,by omega⟩,rfl⟩
  rintro ⟨i,⟨_,hi⟩,rfl⟩
  exact ⟨i,by omega,rfl⟩

omit [Fintype V] in
theorem front_iff (hp : Line G p n) (ht : t ≤ n) (hi : i ≤ n) :
    p i ∈ front p t ↔ i < t := by
  refine ⟨?_,fun h => mem_front.mpr ⟨i,h,rfl⟩⟩
  intro hm
  obtain ⟨j,hj,eq⟩ := mem_front.mp hm
  exact (hp.inj (by omega) hi eq) ▸ hj

omit [Fintype V] [DecidableEq V] in
theorem line_part (hp : Line G p n) (ht : t ≤ n) : Line G p t :=
  ⟨fun _ _ hi hj => hp.inj (hi.trans ht) (hj.trans ht),
   fun i hi => hp.adj i (lt_of_lt_of_le hi ht)⟩

theorem moving_front (hp : Line G q t) (ht : 0 < t) : moving G q t ⊆ front q t := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := moving_on ha
  exact mem_front.mpr ⟨i,lt_of_le_of_ne hi (by rintro rfl; exact moving_last hp ht ha),rfl⟩

omit [Fintype V] in
theorem front_same (h : LeftReach G p t q) (hp : Line G p t) :
    front q t = front p t := by
  have sub {v u : ℕ → V} (a : LeftReach G v t u) (l : Line G v t) :
      front u t ⊆ front v t := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_front.mp hy
    obtain ⟨j,hj,eq⟩ := a.same.mp (show On u t (u i) from ⟨i,hi.le,rfl⟩)
    have ne : j ≠ t := by
      rintro rfl
      exact line_ne (a.line l) hi.le le_rfl hi.ne (eq.symm.trans a.last.symm)
    exact mem_front.mpr ⟨j,lt_of_le_of_ne hj ne,eq⟩
  exact Subset.antisymm (sub h hp) (sub (h.reverse hp) (h.line hp))

end ShortHead

/-- A path order with a locally exposable first interval. All later
    contacts with it have independent predecessors which are attainable
    endpoints and which miss that entire interval. -/
structure ShortHead (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (q : ℕ → V) (t : ℕ) : Prop where
  path : Line G p n
  reach : LeftReach G p n q
  pos : 0 < t
  le : t ≤ n
  free : ShortHead.front q t ⊆ moving G q t
  later : ∀ j, t < j → j ≤ n → Hits G (q j) (ShortHead.front q t) →
    t < j-1 ∧ q (j-1) ∈ moving G p n ∧ ¬Hits G (q (j-1)) (ShortHead.front q t)
  pair : ∀ i j, t < i → i < j → j ≤ n →
    Hits G (q i) (ShortHead.front q t) → Hits G (q j) (ShortHead.front q t) →
    ¬G.Adj (q (i-1)) (q (j-1))

namespace ShortHead

theorem line (d : ShortHead G p n q t) : Line G q n := d.reach.line d.path

theorem inner (d : ShortHead G p n q t) : front q t ⊆ moving G p n :=
  d.free.trans (d.reach.lift_moving d.le)

theorem expose (d : ShortHead G p n q t) (hx : x ∈ front q t) :
    ∃ r, LeftReach G q t r ∧ LeftReach G p n r ∧ r 0 = x ∧
      (∀ j, t ≤ j → r j = q j) ∧ front r t = front q t := by
  obtain ⟨r,hr,eq⟩ := mem_moving.mp (d.free hx)
  exact ⟨r,hr,hr.extend d.le d.reach,eq,fun _ h => hr.fixed h,
    front_same hr (line_part d.line d.le)⟩

/-- The earliest occurrence of a vertex not in the set of reachable
    left ends, minimized over all left rotations. -/
structure Mark (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (q : ℕ → V) (t : ℕ) : Prop where
  path : Line G p n
  reach : LeftReach G p n q
  pos : 0 < t
  le : t ≤ n
  out : q t ∉ moving G p n
  early : ∀ r, LeftReach G p n r → ∀ i, i < t → r i ∈ moving G p n

namespace Mark

omit [DecidableEq V] in
theorem choose (hp : Line G p n) (hn : 0 < n) : ∃ q t, Mark G p n q t := by
  classical
  have hex : ∃ t, t ≤ n ∧ ∃ q, LeftReach G p n q ∧ q t ∉ moving G p n :=
    ⟨n,le_rfl,p,.base,moving_last hp hn⟩
  obtain ⟨le,q,hq,out⟩ := Nat.find_spec hex
  have pos : 0 < Nat.find hex := Nat.pos_of_ne_zero (by
    intro e
    rw [e] at out
    exact out hq.first)
  refine ⟨q,Nat.find hex,hp,hq,pos,le,out,?_⟩
  intro r hr i hi
  exact by_contra (fun ho => Nat.find_min hex hi ⟨hi.le.trans le,r,hr,ho⟩)

omit [DecidableEq V] in
theorem line (d : Mark G p n q t) : Line G q n := d.reach.line d.path

/-- If the marked vertex is followed by the entire first interval in
    reverse order, the free end cannot touch that interval. A rotation
    there would bring the marked vertex strictly closer than t. -/
theorem ban (d : Mark G p n q t) (hr : LeftReach G p n r) (hv : LeftReach G q t v)
    (tj : t < j) (jn : j ≤ n) (back : ∀ i, i ≤ t → r (j-1-i) = v i) :
    ¬Hits G (r 0) (front q t) := by
  rintro ⟨x,hx,e⟩
  rw [← front_same hv (line_part d.line d.le)] at hx
  obtain ⟨i,hi,rfl⟩ := mem_front.mp hx
  have adj : G.Adj (r 0) (r (j-1-i)) := by rwa [back i hi.le]
  have hm := d.early _ (hr.rotate (by omega) adj) (t-1-i) (by omega)
  rw [turn,ite_eq_left (by omega),show j-1-i-1-(t-1-i) = j-1-t by omega,
    back t le_rfl,hv.last] at hm
  exact d.out hm

/-- Each contact after the mark exposes its old predecessor. That
    predecessor misses the entire first interval; if it saw another
    such predecessor, a second rotation would expose the earlier
    contact with the reversed interval still in place. -/
theorem contact (d : Mark G p n q t) (tj : t < j) (jn : j ≤ n)
    (hit : Hits G (q j) (moving G q t)) :
    t < j-1 ∧ q (j-1) ∈ moving G p n ∧ ¬Hits G (q (j-1)) (front q t) ∧
      ∀ i, t < i → i < j → Hits G (q i) (moving G q t) →
        ¬G.Adj (q (i-1)) (q (j-1)) := by
  obtain ⟨x,hx,e⟩ := hit
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  have adj : G.Adj (v 0) (v j) := by rw [hv.fixed tj.le]; exact e.symm
  have hr := (hv.extend d.le d.reach).rotate jn adj
  have first : turn v j 0 = q (j-1) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,hv.fixed (by omega)]
  have en : q (j-1) ∈ moving G p n := first ▸ hr.first
  have gap : t < j-1 := lt_of_le_of_ne (by omega) (by
    intro eq
    rw [← eq] at en
    exact d.out en)
  have back : ∀ a, a ≤ t → turn v j (j-1-a) = v a := by
    intro a ha
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-a) = a by omega]
  refine ⟨gap,en,?_,?_⟩
  · rw [← first]
    exact d.ban hr hv tj jn back
  intro i ti ij contact' bad
  have adj' : G.Adj (turn v j 0) (turn v j (j-i)) := by
    rw [first,turn,ite_eq_left (by omega),show j-1-(j-i) = i-1 by omega,
      hv.fixed (by omega)]
    exact bad.symm
  have hr' := hr.rotate (by omega) adj'
  have first' : turn (turn v j) (j-i) 0 = q i := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,turn,ite_eq_left (by omega),
      show j-1-(j-i-1) = i by omega,hv.fixed ti.le]
  apply d.ban hr' hv tj jn (fun a ha => by
    rw [turn,ite_eq_right (by omega),back a ha])
  rw [first']
  obtain ⟨y,hy,ey⟩ := contact'
  exact ⟨y,moving_front (line_part d.line d.le) d.pos hy,ey⟩

/-- If the first inaccessible vertex is the last one, the entire
    interval before it is locally exposable. -/
theorem finish (d : Mark G p n q n) : ShortHead G p n q n := by
  refine ⟨d.path,d.reach,d.pos,le_rfl,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_front.mp hx
    rw [d.reach.moving_eq d.path]
    exact d.early q d.reach i hi
  · intro j hj jn
    omega
  intro i j hi ij jn
  omega

/-- Lift a solution for the shorter line. Its representatives lie in
    the old first interval, whereas every later representative misses
    that interval. -/
theorem lift (d : Mark G p n q t) (h : ShortHead G q t r m) :
    ShortHead G p n r m := by
  have mt := h.le
  have tn := d.le
  have inside : moving G q t ⊆ front q t := moving_front h.path d.pos
  have far {a : ℕ} (ta : t < a) (ha : Hits G (r a) (front r m)) :
      Hits G (q a) (moving G q t) := by
    rw [h.reach.fixed ta.le] at ha
    obtain ⟨y,hy,e⟩ := ha
    exact ⟨y,h.inner hy,e⟩
  refine ⟨d.path,h.reach.extend tn d.reach,h.pos,mt.trans tn,h.free,?_,?_⟩
  · intro j mj jn hit
    rcases le_or_gt j t with jt | tj
    · obtain ⟨gap,en,miss⟩ := h.later j mj jt hit
      exact ⟨gap,d.reach.lift_moving tn en,miss⟩
    obtain ⟨gap,en,miss,_⟩ := d.contact tj jn (far tj hit)
    rw [h.reach.fixed gap.le]
    refine ⟨mt.trans_lt gap,en,?_⟩
    rintro ⟨y,hy,e⟩
    exact miss ⟨y,inside (h.inner hy),e⟩
  intro i j mi ij jn hit₁ hit₂
  rcases le_or_gt j t with jt | tj
  · exact h.pair i j mi ij jt hit₁ hit₂
  obtain ⟨gap,_,miss,sep⟩ := d.contact tj jn (far tj hit₂)
  rw [h.reach.fixed gap.le]
  rcases le_or_gt i t with it | ti
  · have en := (h.later i mi it hit₁).2.1
    exact fun e => miss ⟨_,inside en,e.symm⟩
  rw [h.reach.fixed (by omega : t ≤ i-1)]
  exact sep i ti ij (far ti hit₁)

end Mark

/-- Every simple line of positive length has an order with a nonempty
    locally exposable initial interval and independent representatives
    of every neighbor outside the interval on the line. -/
theorem choose (hp : Line G p n) (hn : 0 < n) : ∃ q t, ShortHead G p n q t := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    obtain ⟨q,t,d⟩ := Mark.choose hp hn
    rcases d.le.eq_or_lt with rfl | ht
    · exact ⟨q,_,d.finish⟩
    obtain ⟨r,m,a⟩ := ih t ht (line_part d.line d.le) d.pos
    exact ⟨r,m,d.lift a⟩

end ShortHead
end Wow199

end

/- ShortHeadSet -/
section
/- The boundary vertices M of the first interval D on the line have a complete set P of independent predecessors. Exactly one
   of those predecessors belongs to D. The others miss D and can be
   combined with any independent set there. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} {G : SimpleGraph V} {I J : Finset V}

theorem maximum_stable (G : SimpleGraph V) (H : Finset V) :
    ∃ I ⊆ H, Stable G I ∧ I.card = K3.independenceNumber G H := by
  classical
  have h : (H.powerset.filter (K3.Independent G)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ hx => False.elim (notMem_empty _ hx)⟩⟩
  obtain ⟨I,hi,eq⟩ := exists_mem_eq_sup _ h Finset.card
  obtain ⟨sub,s⟩ := mem_filter.mp hi
  exact ⟨I,mem_powerset.mp sub,s,eq.symm⟩

theorem Apart.join_stable [DecidableEq V] (h : Apart G I J)
    (hi : Stable G I) (hj : Stable G J) : Stable G (I ∪ J) := by
  intro x hx y hy e
  rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hy with b | b
  · exact hi x a y b e
  · exact h.2 x a y b e
  · exact h.2 y b x a e.symm
  exact hj x a y b e

namespace ShortHead

variable [Fintype V] [DecidableEq V] {p q : ℕ → V} {n t i j : ℕ} {x y : V}

/-- First interval of the chosen ordering. -/
def D (_d : ShortHead G p n q t) := front q t

/-- Positions of neighbors of D outside D on the line. -/
noncomputable def indices (d : ShortHead G p n q t) : Finset ℕ := by
  classical
  exact (Icc t n).filter (fun i => Hits G (q i) d.D)

/-- Boundary within the line. -/
noncomputable def M (d : ShortHead G p n q t) := d.indices.image q

/-- The predecessor of each position in M. -/
noncomputable def P (d : ShortHead G p n q t) := d.indices.image (fun j => q (j-1))

/-- The representatives of the contacts other than the nearest one. -/
noncomputable def L (d : ShortHead G p n q t) := d.P.erase (q (t-1))

variable (d : ShortHead G p n q t)

theorem mem_D : x ∈ d.D ↔ ∃ i, i < t ∧ q i = x := mem_front

theorem in_D (hi : i ≤ n) : q i ∈ d.D ↔ i < t := front_iff d.line d.le hi

theorem expose_D (hx : x ∈ d.D) :
    ∃ r, LeftReach G q t r ∧ LeftReach G p n r ∧ r 0 = x ∧
      (∀ i, t ≤ i → r i = q i) ∧ front r t = d.D := d.expose hx

theorem first_D : q 0 ∈ d.D := d.mem_D.mpr ⟨0,d.pos,rfl⟩

theorem last_D : q (t-1) ∈ d.D := d.mem_D.mpr ⟨t-1,by have := d.pos; omega,rfl⟩

theorem sub_D : d.D ⊆ moving G p n := d.inner

theorem local_eq : moving G q t = d.D :=
  Subset.antisymm (moving_front (line_part d.line d.le) d.pos) d.free

theorem size_D : d.D.card = t := by
  have inj : Set.InjOn q (range t : Finset ℕ) := by
    intro i hi j hj
    exact d.line.inj ((mem_range.mp hi).le.trans d.le) ((mem_range.mp hj).le.trans d.le)
  rw [D,front,card_image_of_injOn inj,card_range]

theorem mem_indices : j ∈ d.indices ↔ t ≤ j ∧ j ≤ n ∧ Hits G (q j) d.D := by
  classical
  simp only [indices,mem_filter,mem_Icc,and_assoc]

theorem near : t ∈ d.indices := by
  have := d.pos
  have := d.le
  refine d.mem_indices.mpr ⟨le_rfl,d.le,_,d.last_D,?_⟩
  simpa [Nat.sub_add_cancel d.pos] using (d.line.adj (t-1) (by omega)).symm

theorem mem_M : x ∈ d.M ↔ x ∉ d.D ∧ On p n x ∧ Hits G x d.D := by
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨tj,jn,hit⟩ := d.mem_indices.mp hj
    exact ⟨fun h => tj.not_gt ((d.in_D jn).mp h),d.reach.same.mp ⟨j,jn,rfl⟩,hit⟩
  rintro ⟨out,on,hit⟩
  obtain ⟨j,hj,rfl⟩ := d.reach.same.mpr on
  exact mem_image.mpr ⟨j,d.mem_indices.mpr
    ⟨le_of_not_gt (fun h => out ((d.in_D hj).mpr h)),hj,hit⟩,rfl⟩

theorem in_M (hj : j ≤ n) : q j ∈ d.M ↔ j ∈ d.indices := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    exact d.line.inj (d.mem_indices.mp ha).2.1 hj eq ▸ ha
  exact fun h => mem_image_of_mem _ h

theorem first_M : q t ∈ d.M := (d.in_M d.le).mpr d.near

theorem mem_P : x ∈ d.P ↔ ∃ j ∈ d.indices, q (j-1) = x := mem_image

theorem pred_mem (hj : j ≤ n) (hm : q j ∈ d.M) : q (j-1) ∈ d.P :=
  d.mem_P.mpr ⟨j,(d.in_M hj).mp hm,rfl⟩

theorem first_P : q (t-1) ∈ d.P := d.pred_mem d.le d.first_M

theorem index_inj : Set.InjOn q (d.indices : Set ℕ) :=
  fun _ ha _ hb => d.line.inj (d.mem_indices.mp ha).2.1 (d.mem_indices.mp hb).2.1

/-- Every boundary vertex has a unique occurrence and is joined to
    its representative by the incoming edge of the line. -/
theorem locate (hy : y ∈ d.M) :
    ∃! i, i ∈ d.indices ∧ q i = y ∧ q (i-1) ∈ d.P ∧ G.Adj (q (i-1)) y := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨tj,jn,_⟩ := d.mem_indices.mp hj
  have pj := d.pos.trans_le tj
  refine ⟨j,⟨hj,rfl,d.mem_P.mpr ⟨j,hj,rfl⟩,?_⟩,fun _ h => d.index_inj h.1 hj h.2.1⟩
  simpa [Nat.sub_add_cancel pj] using d.line.adj (j-1) (by omega)

theorem pred_inj : Set.InjOn (fun j => q (j-1)) (d.indices : Set ℕ) := by
  intro i hi j hj eq
  obtain ⟨ti,in',_⟩ := d.mem_indices.mp hi
  obtain ⟨tj,jn,_⟩ := d.mem_indices.mp hj
  have := d.pos
  have := d.line.inj (by omega) (by omega) (show q (i-1) = q (j-1) from eq)
  omega

theorem card_P : d.P.card = d.M.card := by
  rw [P,M,card_image_of_injOn d.pred_inj,card_image_of_injOn d.index_inj]

theorem card_L : d.L.card + 1 = d.M.card :=
  (card_erase_add_one d.first_P).trans d.card_P

theorem sub_P : d.P ⊆ moving G p n := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := d.mem_P.mp hx
  obtain ⟨tj,jn,hit⟩ := d.mem_indices.mp hj
  rcases tj.eq_or_lt with rfl | h
  · exact d.sub_D d.last_D
  exact (d.later j h jn hit).2.1

theorem mem_L : x ∈ d.L ↔ ∃ j ∈ d.indices, t < j ∧ q (j-1) = x := by
  constructor
  · intro hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    obtain ⟨j,hj,rfl⟩ := d.mem_P.mp hx
    have tj := (d.mem_indices.mp hj).1
    exact ⟨j,hj,lt_of_le_of_ne tj (by rintro rfl; exact ne rfl),rfl⟩
  rintro ⟨j,hj,tj,rfl⟩
  exact mem_erase.mpr ⟨fun eq => tj.ne (d.pred_inj d.near hj eq.symm),
    d.mem_P.mpr ⟨j,hj,rfl⟩⟩

theorem apart : Apart G d.D d.L := by
  have misses : ∀ y ∈ d.L, y ∉ d.D ∧ ¬Hits G y d.D := by
    intro y hy
    obtain ⟨j,hj,tj,rfl⟩ := d.mem_L.mp hy
    obtain ⟨_,jn,hit⟩ := d.mem_indices.mp hj
    obtain ⟨gap,_,miss⟩ := d.later j tj jn hit
    exact ⟨fun hh => gap.not_ge ((d.in_D (by omega)).mp hh).le,miss⟩
  exact ⟨Finset.disjoint_left.mpr (fun y hy hy' => (misses y hy').1 hy),
    fun x hx y hy e => (misses y hy).2 ⟨x,hx,e.symm⟩⟩

theorem overlap : d.P ∩ d.D = {q (t-1)} := by
  ext x
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hx,hD⟩
    exact by_contra fun ne => Finset.disjoint_left.mp d.apart.1 hD (mem_erase.mpr ⟨ne,hx⟩)
  rintro rfl
  exact ⟨d.first_P,d.last_D⟩

theorem stable_P : Stable G d.P := by
  have ordered : ∀ i ∈ d.indices, ∀ j ∈ d.indices, i < j →
      ¬G.Adj (q (i-1)) (q (j-1)) := by
    intro i hi j hj ij
    obtain ⟨ti,_,a⟩ := d.mem_indices.mp hi
    obtain ⟨_,jn,b⟩ := d.mem_indices.mp hj
    rcases ti.eq_or_lt with rfl | ti
    · exact fun e => (d.later j ij jn b).2.2 ⟨_,d.last_D,e.symm⟩
    exact d.pair i j ti ij jn a b
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := d.mem_P.mp hx
  obtain ⟨j,hj,rfl⟩ := d.mem_P.mp hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact ordered i hi j hj h e
  · exact e.ne rfl
  exact ordered j hj i hi h e.symm

theorem split : Disjoint d.P d.M := by
  apply Finset.disjoint_left.mpr
  intro x hx hm
  obtain ⟨out,_,a,ha,e⟩ := d.mem_M.mp hm
  have ne : x ≠ q (t-1) := by rintro rfl; exact out d.last_D
  exact d.apart.2 a ha x (mem_erase.mpr ⟨ne,hx⟩) e.symm

theorem not_consecutive (hi : i < n) (h : q i ∈ d.M) : q (i+1) ∉ d.M :=
  fun h' => Finset.disjoint_left.mp d.split (d.pred_mem hi h') h

theorem augment (sub : I ⊆ d.D) (hi : Stable G I) :
    I ∪ d.L ⊆ moving G p n ∧ Stable G (I ∪ d.L) ∧
      (I ∪ d.L).card + 1 = d.M.card + I.card := by
  have ls : d.L ⊆ d.P := erase_subset ..
  have h : Apart G I d.L := ⟨d.apart.1.mono_left sub,
    fun _ hx => d.apart.2 _ (sub hx)⟩
  have stable : Stable G d.L := fun _ hx _ hy => d.stable_P _ (ls hx) _ (ls hy)
  refine ⟨union_subset (sub.trans d.sub_D) (ls.trans d.sub_P),h.join_stable hi stable,?_⟩
  rw [card_union_of_disjoint h.1]
  have := d.card_L
  omega

theorem independent : d.M.card ≤ K3.independenceNumber G (moving G p n) :=
  d.card_P ▸ stable_le_independence d.sub_P d.stable_P

theorem gain : d.M.card + K3.independenceNumber G d.D ≤
    K3.independenceNumber G (moving G p n) + 1 := by
  obtain ⟨I,sub,hi,eq⟩ := maximum_stable G d.D
  obtain ⟨sub',hi',sz⟩ := d.augment sub hi
  have := stable_le_independence sub' hi'
  omega

end ShortHead
end Wow199

end

/- ShortHead -/
section
/- For a nonspanning longest line all boundary vertices of the initial
   interval already lie on the line. The fixed endpoint can be added to
   any independent set of movable endpoints, as can any independent set
   of missed vertices. No bound on induced trees is used. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p q : ℕ → V} {n k t : ℕ} {w u x y : V} {I J : Finset V}

omit [DecidableEq V] in
theorem Sealed.moving_stays (hp : Sealed G p n) (hx : x ∈ moving G p n)
    (e : G.Adj x y) : On p n y := by
  obtain ⟨r,hr,rfl⟩ := mem_moving.mp hx
  exact (hr.reach .base).stays hp e

omit [DecidableEq V] in
theorem Sealed.moving_gap (hp : Sealed G p n) (hc : G.Connected)
    (ho : ¬ On p n u) (hx : x ∈ moving G p n) : ¬G.Adj x (p n) := by
  obtain ⟨r,hr,rfl⟩ := mem_moving.mp hx
  rw [← hr.last]
  exact (hr.reach .base).separate hc hp ho

/-- A concrete independent set comprising movable endpoints, the fixed
    endpoint, and any independent set missed by the line. -/
theorem Sealed.moving_union (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u)
    (sub : I ⊆ moving G p n) (hi : Stable G I)
    (off : ∀ y ∈ J, ¬On p n y) (hj : Stable G J) :
    Stable G (insert (p n) I ∪ J) ∧ (insert (p n) I ∪ J).card = I.card + 1 + J.card := by
  have hn := hp.pos hc ho
  have out : p n ∉ I := fun h => moving_last hp.toLine hn (sub h)
  have inner : Stable G (insert (p n) I) := by
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb'
      · exact e.ne rfl
      exact hp.moving_gap hc ho (sub hb') e.symm
    rcases mem_insert.mp hb with rfl | hb'
    · exact hp.moving_gap hc ho (sub ha') e
    exact hi _ ha' _ hb' e
  have ends_in : insert (p n) I ⊆ ends G p n :=
    insert_subset (Reach.last .base) (sub.trans (moving_sub .base))
  have apart : Apart G (insert (p n) I) J := by
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro a ha hb
      exact off _ hb (end_on (ends_in ha))
    intro a ha b hb e
    exact hp.end_avoids (off _ hb) (ends_in ha) e.symm
  refine ⟨apart.join_stable inner hj,?_⟩
  rw [card_union_of_disjoint apart.1,card_insert_of_notMem out]

/-- The fixed endpoint and all omitted vertices can be accounted for
    separately from the independence number of the moving set. -/
theorem Sealed.moving_total (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u) :
    K3.independenceNumber G (moving G p n) + 1 +
      K3.independenceNumber G (univ \ block p 0 n) ≤ K3.independenceNumber G univ := by
  obtain ⟨I,sub,hi,eq⟩ := maximum_stable G (moving G p n)
  obtain ⟨J,sub',hj,eq'⟩ := maximum_stable G (univ \ block p 0 n)
  have off : ∀ a ∈ J, ¬On p n a := by
    rintro a ha ⟨i,hi,rfl⟩
    exact (mem_sdiff.mp (sub' ha)).2 (block_mem (Nat.zero_le _) hi)
  obtain ⟨s,sz⟩ := hp.moving_union hc ho sub hi off hj
  have b := stable_le_independence (subset_univ _) s
  rwa [sz,eq,eq'] at b

namespace ShortHead

variable (d : ShortHead G p n q t)

/-- An endpoint guard suffices to identify the boundary. This also
    applies to lines whose rotations are known separately to have no
    neighbors outside the line. -/
theorem boundary_of (guard : ∀ x ∈ d.D, ∀ y, G.Adj x y → On p n y) :
    d.M = fringe G d.D := by
  ext a
  rw [d.mem_M,mem_fringe]
  constructor
  · rintro ⟨out,_,x,hx,e⟩
    exact ⟨out,x,hx,e.symm⟩
  rintro ⟨out,x,hx,e⟩
  exact ⟨out,guard x hx a e,x,hx,e.symm⟩

theorem boundary (hp : Sealed G p n) : d.M = fringe G d.D :=
  d.boundary_of (fun _ hx _ => hp.moving_stays (d.sub_D hx))

theorem cut_of (ho : ¬On p n u) (full : d.M = fringe G d.D) : IsSeparator G d.M := by
  have out : u ∉ d.D := fun h => ho (moving_on (d.sub_D h))
  have nu : u ∉ d.M := fun h => ho (d.mem_M.mp h).2.1
  have first : q 0 ∉ d.M := fun h => (d.mem_M.mp h).1 d.first_D
  refine closed_cut d.first_D out first nu ?_
  intro a ha b e
  by_cases h : b ∈ d.D
  · exact .inl h
  right
  rw [full]
  exact mem_fringe.mpr ⟨h,a,ha,e⟩

theorem boundary_size (hp : Sealed G p n) (ho : ¬On p n u) (hs : CutBound G k) :
    k ≤ d.M.card := hs _ (d.cut_of ho (d.boundary hp))

theorem fixed_out (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u) :
    q n ∉ d.M := by
  intro hm
  obtain ⟨x,hx,e⟩ := (d.mem_M.mp hm).2.2
  rw [d.reach.last] at e
  exact hp.moving_gap hc ho (d.sub_D hx) e.symm

/-- A witness with prescribed independent vertices in the first
    interval and in the omitted set. The other vertices are the fixed
    endpoint and all representatives except the nearest one. -/
theorem collect (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u)
    (sub : I ⊆ d.D) (hi : Stable G I)
    (off : ∀ y ∈ J, ¬On p n y) (hj : Stable G J) :
    Stable G (insert (p n) (I ∪ d.L) ∪ J) ∧
      (insert (p n) (I ∪ d.L) ∪ J).card = d.M.card + I.card + J.card := by
  obtain ⟨sub',s,sz⟩ := d.augment sub hi
  obtain ⟨stable,eq⟩ := hp.moving_union hc ho sub' s off hj
  exact ⟨stable,by rw [eq,sz]⟩

/-- The full boundary, the independence of the first interval and the
    independence of the entire omitted subgraph all contribute. -/
theorem total (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u) :
    d.M.card + K3.independenceNumber G d.D +
      K3.independenceNumber G (univ \ block p 0 n) ≤ K3.independenceNumber G univ :=
  (Nat.add_le_add_right d.gain _).trans (hp.moving_total hc ho)

end ShortHead

/-- The fixed-end rotation family of a nonspanning sealed line contains
    at least k mutually nonadjacent vertices. -/
theorem Sealed.moving_independence (hp : Sealed G p n) (ho : ¬On p n u)
    (hs : CutBound G k) : k ≤ K3.independenceNumber G (moving G p n) := by
  by_cases hk : 0 < k
  · obtain ⟨q,t,d⟩ := ShortHead.choose hp.toLine (hp.pos (hs.connected hk) ho)
    exact (d.boundary_size hp ho hs).trans d.independent
  omega

theorem moving_independence (hp : Long G w p n) (ho : ¬On p n u) (hs : CutBound G k) :
    k ≤ K3.independenceNumber G (moving G p n) :=
  (Sealed.ofLong hp).moving_independence ho hs

/-- The same ordering witnesses the actual boundary, the gain in the
    moving set and the full independence estimate. -/
theorem short_head (hp : Long G w p n) (hc : G.Connected)
    (ho : ¬On p n u) (hs : CutBound G k) :
    ∃ q t, ∃ d : ShortHead G p n q t, d.M = fringe G d.D ∧ k ≤ d.M.card ∧
      d.M.card + K3.independenceNumber G d.D ≤
        K3.independenceNumber G (moving G p n) + 1 ∧
      d.M.card + K3.independenceNumber G d.D + K3.independenceNumber G (univ \ block p 0 n) ≤
        K3.independenceNumber G univ := by
  have s := Sealed.ofLong hp
  obtain ⟨q,t,d⟩ := ShortHead.choose hp.toLine (s.pos hc ho)
  exact ⟨q,t,d,d.boundary s,d.boundary_size s ho hs,d.gain,d.total s hc ho⟩

end Wow199

end
