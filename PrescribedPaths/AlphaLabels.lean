import PrescribedPaths.AlphaBase

/- AlphaMask -/
section
/- The fixed first run has two doors. The remainder of the graph,
   including edges of the universal vertex, is left unchanged. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

variable {V : Type} [DecidableEq V]

def region (Y Q : Finset V) (y : V) := Y \ insert y Q

def base (p : ℕ → V) (n : ℕ) := insert none ((block p 0 n).image some)

def roots (S : Finset V) (y : V) := insert none ((insert y S).image some)

def doors (Q : Finset V) (s : V) : Finset (Option V) :=
  insert none (insert (some s) (Q.image some))

def mask (G : SimpleGraph V) (Q : Finset V) (s : V) : SimpleGraph (Option V) where
  Adj a b := (K3.plus G).Adj a b ∧
    (a ∈ Q.image some → b ∈ doors Q s) ∧ (b ∈ Q.image some → a ∈ doors Q s)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem mask_sub (G : SimpleGraph V) (Q : Finset V) (s : V) : mask G Q s ≤ K3.plus G :=
  fun _ _ h => h.1

theorem mask_out {G : SimpleGraph V} {Q : Finset V} {s : V} {a b : Option V}
    (ha : a ∉ Q.image some) (hb : b ∉ Q.image some) (e : (K3.plus G).Adj a b) :
    (mask G Q s).Adj a b := ⟨e,fun h => (ha h).elim,fun h => (hb h).elim⟩

theorem mem_region {Y Q : Finset V} {x y : V} :
    x ∈ region Y Q y ↔ x ∈ Y ∧ x ≠ y ∧ x ∉ Q := by
  simp [region]

theorem mem_base {p : ℕ → V} {n : ℕ} {z : Option V} :
    z ∈ base p n ↔ On (rise p) (n+1) z := on_rise_iff.symm

theorem mem_roots {S : Finset V} {y x : V} :
    some x ∈ roots S y ↔ x = y ∨ x ∈ S := by simp [roots]

namespace Pin
variable {G : SimpleGraph V} {w c s y : V} {p : ℕ → V}
    {n k r j : ℕ} {R S Y Q W : Finset V}

theorem terminal (a : Pin G p n S Y Q W c s y r j) : c ∈ Q := by
  rw [a.run,← a.last]
  exact block_mem (Nat.zero_le _) le_rfl

theorem wsub (a : Pin G p n S Y Q W c s y r j) : W ⊆ Q :=
  a.portion.elim (fun e => e ▸ Subset.rfl) (fun e => by rw [e]; exact erase_subset ..)

theorem yout (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) : y ∉ Q := by
  rw [a.run,← a.contact,d.path.block_iff (by have := a.later; have := a.inside; omega)
    a.inside.le]
  have := a.later
  omega

theorem sout (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) : s ∉ Q :=
  fun h => Finset.disjoint_left.mp d.sides.left (a.sub h) a.root

theorem y_not_sep (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) : y ∉ S :=
  Finset.disjoint_left.mp d.sides.left a.near.2.1

theorem root_out (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) :
    Disjoint (roots S y) (Q.image some) := by
  apply Finset.disjoint_left.mpr
  intro z hz hQ
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hQ
  rcases mem_roots.mp hz with rfl | h
  · exact a.yout d hv
  exact Finset.disjoint_left.mp d.sides.left (a.sub hv) h

end Pin
end Wow199.Alpha

end

/- AlphaLedger -/
section
/- A boundary contribution hidden by the frozen block is recorded
   separately. A root at which no positive strip ends is charged only
   for its direct contacts with the retained classes. -/

open SimpleGraph Finset
namespace Wow199.Budget.Ledger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S : Finset V}
    {b k : ℕ} {x : V}

theorem marked_sum (l : Ledger G H S b) (M : Finset (Fin b))
    (hm : ∀ j, k ≤ (piecesAt G (l.C j) (S ∪ (H \ l.C j))).card +
      if j ∈ M then 1 else 0) :
    k*b ≤ (∑ s ∈ S, demand G l.C s) +
      (∑ i, ((l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a))) +
      M.card := by
  classical
  have rows : (∑ j, (piecesAt G (l.C j) S).card) = ∑ s ∈ S, demand G l.C s :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun j s => Hits G s (l.C j)) (s := univ) (t := S)
  have total := sum_le_sum (s := univ) (fun j _ => (hm j).trans
    (Nat.add_le_add_right (l.boundary_count j) _))
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_comm b,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,rows,sum_comm,← sum_filter,
    filter_mem_eq_of_subset (subset_univ M),sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  simp_rw [l.column_sum] at total
  rw [sum_add_distrib]
  have := l.account
  omega

theorem marked_row (l : Ledger G H S b) (M : Finset (Fin b))
    (hm : ∀ j, k ≤ (piecesAt G (l.C j) (S ∪ (H \ l.C j))).card +
      if j ∈ M then 1 else 0)
    (hs : Disjoint S H) (hx : x ∈ S) (skip : ∀ i, l.f i 0 ≠ x) :
    k*b ≤ (∑ z ∈ S.erase x, capacity G z H) + demand G l.C x + M.card := by
  have keep : ∀ i, 0 < l.m i → l.f i 0 ∈ S.erase x :=
    fun i h => mem_erase.mpr ⟨skip i,l.real i h⟩
  have pay := l.surplus_on (S.erase x) keep (fun i => (l.strips i).pay l.classes)
  have h := l.marked_sum M hm
  have aux : (∑ z ∈ S.erase x, demand G l.C z) +
      (∑ z ∈ S.erase x, (capacity G z H - demand G l.C z)) =
      ∑ z ∈ S.erase x, capacity G z H := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ hz => Nat.add_sub_of_le
      (l.classes.leaves (Finset.disjoint_left.mp hs (mem_of_mem_erase hz))))
  rw [← add_sum_erase _ _ hx] at h
  omega

end Wow199.Budget.Ledger

open Wow190 WowRadius84
namespace Wow199.Alpha
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {s t : V} {Z Q : Finset V}

/-- The charge of an original root can be evaluated in the original
    graph. No vertex of the removed first run occurs in this witness. -/
theorem mask_capacity (ht : t ∉ Q) (hd : Disjoint Z Q) :
    capacity (mask G Q s) (some t) (Z.image some) ≤ capacity G t Z := by
  obtain ⟨A,ha,hA,he⟩ := capacity_witness (mask G Q s) (some t) (Z.image some)
  obtain ⟨B,hB,rfl,hsize⟩ := take_some ha
  have keep {L : Finset (Option V)} (h : Sprout (mask G Q s) L)
      (hl : ∀ v ∈ L, v ∉ Q.image some) : Sprout (K3.plus G) L := by
    induction h with
    | start x => exact .start _
    | @grow U _ x y hx hy e uniq ih =>
      have hu : ∀ v ∈ U, v ∉ Q.image some := fun v hv => hl v (mem_insert_of_mem hv)
      exact .grow (ih hu) x y hx hy e.1
        (fun v hv ev => uniq v hv (mask_out (hl x (mem_insert_self ..)) (hu v hv) ev))
  have lifted := keep hA (by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · simpa using ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa using Finset.disjoint_left.mp hd (hB hx))
  obtain ⟨U,hU,tree⟩ := Budget.project_sprout lifted (by simp)
  rw [← image_insert] at hU
  have eq : insert t B = U := image_injective (Option.some_injective V) hU
  rw [← he,hsize]
  exact capacity_ge hB (eq.symm ▸ tree)

end Wow199.Alpha

end

/- AlphaCost -/
section
/- Keep the terminal of the first run out of all working strips.
   The missing row costs only its direct contacts. If enough classes
   contact c to obstruct the count, a double opening restricts this
   terminal to at most two contacts. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Alpha.Pin
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w c s y z : V}
  {p : ℕ → V} {n k r j m : ℕ} {R S Y Q W : Finset V}

omit [Fintype V] in
theorem apart_region (a : Pin G p n S Y Q W c s y r j) :
    Apart G W (region Y Q y) := by
  refine ⟨Finset.disjoint_left.mpr (fun _ hv hw => (mem_region.mp hw).2.2 (a.wsub hv)),?_⟩
  intro v hv z hz e
  obtain ⟨hz,ne,hQ⟩ := mem_region.mp hz
  exact (a.only v hv z hz e).elim hQ ne

omit [Fintype V] in
theorem independent_region (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (J : Finset V) (hJ : J ⊆ region Y Q y) (hi : Stable G J) :
    J.card ≤ k+1 := by
  obtain ⟨v,hv,_⟩ := a.hit
  have sub : J ⊆ Y := fun _ h => (mem_region.mp (hJ h)).1
  have bound := d.bound (insert v J) (insert_subset (a.sub (a.wsub hv)) sub) (by
    intro x hx z hz e
    rcases mem_insert.mp hx with ex | hx' <;> rcases mem_insert.mp hz with ez | hz'
    · exact e.ne (ex.trans ez.symm)
    · exact a.apart_region.2 v hv _ (hJ hz') (ex ▸ e)
    · exact a.apart_region.2 v hv _ (hJ hx') (ez ▸ e.symm)
    exact hi _ hx' _ hz' e)
  rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp a.apart_region.1 hv (hJ h))] at bound
  omega

theorem many (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n m R S Y)
    (hs : CutBound G k) : k ≤ (piecesAt G W S).card + 2 := by
  obtain ⟨v,hv,_⟩ := a.hit
  obtain ⟨u,hu⟩ := d.sides.exterior
  let C := insert y (insert c (piecesAt G W S))
  have hY : W ⊆ Y := a.wsub.trans a.sub
  have sep : IsSeparator G (C \ W) := by
    apply closed_cut (S := W) hv (fun h => Finset.disjoint_left.mp d.sides.split.1 (hY h) hu)
      (fun h => (mem_sdiff.mp h).2 hv)
    · intro h
      have hm := (mem_sdiff.mp h).1
      rcases mem_insert.mp hm with e | h'
      · exact Finset.disjoint_right.mp d.sides.split.1 hu (e.symm ▸ a.near.2.1)
      rcases mem_insert.mp h' with e | h''
      · exact Finset.disjoint_right.mp d.sides.split.1 hu (e.symm ▸ a.sub a.terminal)
      exact Finset.disjoint_left.mp d.sides.right hu (mem_piecesAt.mp h'').1
    intro b hb t e
    by_cases ht : t ∈ W
    · exact .inl ht
    refine .inr (mem_sdiff.mpr ⟨?_,ht⟩)
    rcases d.sides.cover t with htY | htS | htR
    · rcases a.only b hb t htY e with hQ | e
      · have htc : t = c := by
          by_contra h
          apply ht
          rcases a.portion with he | he
          · rwa [he]
          rw [he]
          exact mem_erase.mpr ⟨h,hQ⟩
        exact mem_insert_of_mem (mem_insert.mpr (.inl htc))
      exact mem_insert.mpr (.inl e)
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_piecesAt.mpr ⟨htS,b,hb,e.symm⟩))
    exact (d.sides.split.2 _ (hY hb) _ htR e).elim
  have hc := (hs _ sep).trans (card_le_card (sdiff_subset : C \ W ⊆ C))
  have h1 := card_insert_le c (piecesAt G W S)
  have h2 := card_insert_le y (insert c (piecesAt G W S))
  unfold C at hc
  omega

omit [Fintype V] in
private theorem add_cap {A B : Finset V} (h : Apart G A B) (z : V) :
    capacity G z A + capacity G z B ≤ capacity G z (A ∪ B) := by
  obtain ⟨L,hl,hL,el⟩ := capacity_witness G z A
  obtain ⟨P,hp,hP,ep⟩ := capacity_witness G z B
  have sep : Apart G L P := ⟨h.1.mono hl hp,fun _ hw _ hv => h.2 _ (hl hw) _ (hp hv)⟩
  rw [← el,← ep,← card_union_of_disjoint sep.1]
  exact capacity_ge (union_subset_union hl hp) (joint_sprout hL hP sep)

omit [Fintype V] in
theorem limit (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n m R S Y)
    (ht : TreeBound G k) (hz : z ∈ S) :
    capacity G z W + capacity G z (region Y Q y) ≤ k := by
  have hY : W ∪ region Y Q y ⊆ Y :=
    union_subset (a.wsub.trans a.sub) (fun _ h => (mem_region.mp h).1)
  have h := row_capacity ht {Y} (by simp) (by simp) d.sides.split
    (Finset.disjoint_right.mp d.sides.left hz) (d.sides.hit _ hz)
  rw [sum_singleton] at h
  exact (add_cap a.apart_region z).trans ((capacity_mono hY).trans h)

omit [Fintype V] in
theorem limit_y (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n m R S Y)
    (ht : TreeBound G k) : capacity G y (region Y Q y) ≤ k := by
  have hy : y ∉ W ∪ region Y Q y := by
    intro h
    rcases mem_union.mp h with h | h
    · exact a.yout d (a.wsub h)
    exact (mem_region.mp h).2.1 rfl
  obtain ⟨A,ha,hA,he⟩ := capacity_witness G y (W ∪ region Y Q y)
  have bound := ht _ hA.tree
  rw [card_insert_of_notMem (fun h => hy (ha h)),he] at bound
  have := add_cap a.apart_region y
  have := capacity_positive a.hit
  omega

omit [Fintype V] in
theorem cost (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n m R S Y)
    (ht : TreeBound G k) :
    (∑ z ∈ (insert y S).erase s, capacity G z (region Y Q y)) +
      (piecesAt G W (S.erase s)).card ≤ m*k := by
  have sub : s ≠ y := fun h => a.y_not_sep d (h ▸ a.root)
  have eq : (insert y S).erase s = insert y (S.erase s) := by
    ext x
    simp only [mem_erase,mem_insert]
    grind
  have rows := sum_le_sum (s := S.erase s)
    (fun z hz => a.limit d ht (mem_of_mem_erase hz))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_erase_of_mem a.root,d.size] at rows
  have C := contact_load G W (S.erase s)
  unfold loadAt at C
  have Ycap := a.limit_y d ht
  rw [eq,sum_insert (fun h => a.y_not_sep d (mem_of_mem_erase h))]
  have e : (m-1)*k + k = m*k := by
    rw [← Nat.succ_mul,show (m-1).succ = m by have := d.four; omega]
  omega

end Wow199.Alpha.Pin

end

/- AlphaCircuit -/
section
/- Record which real separators occur at the two ends of the active
   runs after the first clique is frozen and one position promoted. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha.Pin
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w c s y t : V}
    {p : ℕ → V} {n k r j i : ℕ} {R S Y Q W : Finset V}

theorem index (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (hi : i ≤ n) : p i ∈ Q ↔ i < r := by
  have := a.pos
  have := a.later
  have := a.inside
  rw [a.run,d.path.block_iff (by omega) hi]
  omega

theorem closed (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) :
    Circuit (mask G Q s) (rise p) (n+1) := by
  have l := rise_circuit d.path.toLine
  refine ⟨⟨l.inj,?_⟩,l.close,fun _ => mem_insert_self ..,by simp [rise]⟩
  intro i hi
  refine ⟨l.adj i hi,?_,?_⟩
  · cases i with
    | zero => simp [rise]
    | succ i =>
      have hi' : i+1 ≤ n := by omega
      have is : p i ∈ Q → p (i+1) = s ∨ p (i+1) ∈ Q := by
        rw [a.index d (by omega),a.index d hi']
        intro h
        rcases lt_or_eq_of_le (show i+1 ≤ r from h) with h | h
        · exact .inr h
        exact .inl ((congrArg p h).trans a.sep)
      simpa [rise,doors] using is
  cases i with
  | zero => exact fun _ => mem_insert_self ..
  | succ i =>
    have is : p (i+1) ∈ Q → p i = s ∨ p i ∈ Q := by
      rw [a.index d (by omega),a.index d (by omega)]
      omega
    simpa [rise,doors] using is

theorem region_out (_a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n k R S Y) :
    Disjoint ((region Y Q y).image some) (roots S y) := by
  apply Finset.disjoint_left.mpr
  intro z hz hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨hy,ne,_⟩ := mem_region.mp hv
  exact Finset.disjoint_left.mp d.sides.left hy ((mem_roots.mp hr).resolve_left ne)

theorem label_on (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (ht : t ∈ insert y S) : On p n t := by
  rcases mem_insert.mp ht with rfl | h
  · exact ⟨j,a.inside.le,a.contact⟩
  exact d.onPath _ h

theorem right_of (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (hi : i ≤ n) (h : p i ∈ insert y S) : r ≤ i := by
  by_contra! lt
  exact Finset.disjoint_right.mp (a.root_out d)
    (mem_image_of_mem some ((a.index d hi).mpr lt))
    (mem_insert_of_mem (mem_image_of_mem _ h))

theorem no_none (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {v : Option V} (hv : v ∈ (region Y Q y).image some) :
    ¬Arc (rise p) (n+1) none v := by
  intro e
  have first : Arc (rise p) (n+1) none (some (p 0)) :=
    .inl ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩
  obtain rfl := (rise_circuit d.path.toLine).out_eq e first
  have hm : p 0 ∈ region Y Q y := by simpa using hv
  exact (mem_region.mp hm).2.2 ((a.index d (Nat.zero_le _)).mpr a.pos)

theorem no_s (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {v : Option V} (hv : v ∈ (region Y Q y).image some) :
    ¬Arc (rise p) (n+1) v (some s) := by
  intro e
  have step : Arc (rise p) (n+1) (some c) (some s) := by
    have := a.pos
    have := a.later
    have := a.inside
    refine .inl ⟨r-1+1,by omega,congrArg some a.last,?_⟩
    exact congrArg some (by rw [Nat.sub_add_cancel a.pos,a.sep])
  have eq := (rise_circuit d.path.toLine).in_eq e step
  rw [eq] at hv
  have hm : c ∈ region Y Q y := by simpa using hv
  exact (mem_region.mp hm).2.2 a.terminal

theorem chamber (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (blocked : ∀ {A : Finset (Option V)} {x z : Option V},
      base p n ⊆ A → A ⊆ base p n ∪ (region Y Q y).image some →
      x ∈ roots S y → z ∈ roots S y → Six.Route (mask G Q s) A x z → False) :
    Gate (mask G Q s) (rise p) (n+1) (roots S y) ((region Y Q y).image some) := by
  refine ⟨a.closed d,a.region_out d,?_,?_⟩
  · intro x hx z hz e
    cases z with
    | none => exact .inr (mem_insert_self ..)
    | some v =>
      by_cases hv : v ∈ insert y S
      · exact .inr (mem_insert_of_mem (mem_image_of_mem _ hv))
      have nh : v ≠ y ∧ v ∉ S := by simpa using hv
      have hy := d.inY (on_rise_some.mp hz) nh.2
      refine .inl (mem_image_of_mem some (mem_region.mpr ⟨hy,nh.1,?_⟩))
      intro hQ
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have hdoor := e.2.2 (mem_image_of_mem _ hQ)
      have h : u = s ∨ u ∈ Q := by simpa [doors] using hdoor
      obtain ⟨hu,_,ho⟩ := mem_region.mp hu
      exact Finset.disjoint_left.mp d.sides.left hu ((h.resolve_right ho).symm ▸ a.root)
  intro q m l cover allow hx hy
  apply blocked (A := (lineList q m).toFinset) _ _ hx hy
    ⟨_,lineList_path l,rfl,lineList_ends ..⟩
  · exact fun _ hz => List.mem_toFinset.mpr (mem_lineList.mpr (cover _ (mem_base.mp hz)))
  intro z hz
  exact mem_union.mpr ((allow _ (mem_lineList.mp (List.mem_toFinset.mp hz))).imp_left mem_base.mpr)

variable [Fintype V]

theorem count (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) :
    (openers (rise p) (n+1) (roots S y) ((region Y Q y).image some)).card = k+1 := by
  let L := insert y S
  have gap : ∀ i, i < n → p i ∈ L → p (i+1) ∉ L := by
    intro i hi h h'
    rcases mem_insert.mp h with hy | hs
    · have he := d.path.inj hi.le a.inside.le (hy.trans a.contact.symm)
      subst i
      rcases mem_insert.mp h' with eq | h'
      · exact d.path.ne hi.le hi (by omega) (a.contact.trans eq.symm)
      exact Finset.disjoint_left.mp d.sides.left a.near.2.2 h'
    rcases mem_insert.mp h' with he | h'
    · have eq := d.path.inj hi a.inside.le (he.trans a.contact.symm)
      have hh := a.near.1
      rw [← eq,Nat.succ_sub_one] at hh
      exact Finset.disjoint_left.mp d.sides.left hh hs
    have := (d.pair (Nat.lt_succ_self i) hi hs h').1
    omega
  have last : p n ∉ L := by
    intro h
    have he := (mem_insert.mp h).resolve_right d.last
    exact d.path.ne le_rfl a.inside.le a.inside.ne.symm (he.trans a.contact.symm)
  have eq : Plus p n L ∩ region Y Q y = (Plus p n L).erase (p 0) := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨hm,hr⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e => (mem_region.mp hr).2.2
        (e.symm ▸ (a.index d (Nat.zero_le _)).mpr a.pos),hm⟩
    intro v hv
    obtain ⟨ne,hm⟩ := mem_erase.mp hv
    refine mem_inter.mpr ⟨hm,?_⟩
    obtain ⟨i,hi,hl,rfl⟩ := ahead.mp ((mem_insert.mp hm).resolve_left ne)
    have hn : p (i+1) ≠ y ∧ p (i+1) ∉ S := by simpa [L] using gap i hi hl
    have := a.right_of d hi.le hl
    exact mem_region.mpr ⟨d.inY (d.path.mem hi) hn.2,hn.1,
      fun h => by have := (a.index d hi).mp h; omega⟩
  have hcard := d.path.plus_size (fun _ ht => a.label_on d ht) last
  have hm : p 0 ∈ Plus p n L := mem_insert_self ..
  unfold roots
  rw [openers_rise,card_image_of_injective _ (Option.some_injective V),eq,
    card_erase_of_mem hm,hcard,Nat.add_sub_cancel]
  rw [card_insert_of_notMem (a.y_not_sep d),d.size]

end Wow199.Alpha.Pin

end

/- AlphaRoute -/
section
/- Removing the frozen run from a path leaves two disjoint paths.
   Reinsert the entire clique between suitable ends of those paths. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {s : V}
    {Q : Finset V} {A : Finset (Option V)} {x z : Option V}

theorem unmask_route (h : Six.Route (mask G Q s) A x z) :
    Six.Route (K3.plus G) A x z := by
  obtain ⟨l,hl,rfl,he⟩ := h
  exact ⟨l,⟨hl.1,hl.2.1,hl.2.2.imp (fun _ _ e => e.1)⟩,rfl,he⟩

theorem index_route {U : Type} [DecidableEq U] {F : SimpleGraph U}
    {D : Finset U} {u v : U} (h : Six.Route F D u v) :
    ∃ f m, Line F f m ∧ f 0 = u ∧ f m = v ∧ ∀ y, On f m y ↔ y ∈ D := by
  obtain ⟨l,hl,rfl,hx,hy⟩ := h
  obtain ⟨a,b,w,hw,hpath⟩ := K3.pathList_to_walk hl
  have hx' : a = u := by simpa [← hw,List.head?_eq_some_head] using hx
  have hy' : b = v := by simpa [← hw,List.getLast?_eq_some_getLast] using hy
  refine ⟨w.getVert,w.length,⟨fun _ _ i j => hpath.getVert_injOn i j,
    fun _ h => w.adj_getVert_succ h⟩,w.getVert_zero.trans hx',w.getVert_length.trans hy',?_⟩
  intro y
  rw [List.mem_toFinset,← hw,Walk.mem_support_iff_exists_getVert]
  simp only [On,and_comm]

private theorem boundary_of_mask {a b : Option V} (h : (mask G Q s).Adj a b)
    (ha : a ∈ Q.image some) (hb : b ∉ Q.image some) : b = none ∨ b = some s := by
  rcases mem_insert.mp (h.2.1 ha) with e | e
  · exact .inl e
  exact .inr ((mem_insert.mp e).resolve_right hb)

/-- The first entrance and last exit use different vertices. There is
    no third available vertex at which the path could leave in between. -/
theorem mask_interval {f : ℕ → Option V} {m : ℕ}
    (hf : Line (mask G Q s) f m) (hx : f 0 ∉ Q.image some) (hz : f m ∉ Q.image some)
    (hit : ∃ t, t ≤ m ∧ f t ∈ Q.image some) :
    ∃ i j, i < j ∧ j ≤ m ∧
      ((f i = none ∧ f j = some s) ∨ (f i = some s ∧ f j = none)) ∧
      ∀ t, t ≤ m → (f t ∈ Q.image some ↔ i < t ∧ t < j) := by
  let D := (Icc 0 m).filter fun t => f t ∈ Q.image some
  obtain ⟨t,ht,hq⟩ := hit
  have hd : D.Nonempty := ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ht⟩,hq⟩⟩
  let a := D.min' hd
  let b := D.max' hd
  have ha : a ∈ D := D.min'_mem hd
  have hb : b ∈ D := D.max'_mem hd
  have hqa : f a ∈ Q.image some := (mem_filter.mp ha).2
  have hqb : f b ∈ Q.image some := (mem_filter.mp hb).2
  have hab : a ≤ b := D.min'_le b hb
  have hbm : b ≤ m := (mem_Icc.mp (mem_filter.mp hb).1).2
  have pos : 0 < a := Nat.pos_of_ne_zero (fun he => hx (he ▸ hqa))
  have endlt : b < m := lt_of_le_of_ne hbm (fun he => hz (he ▸ hqb))
  have bounds {k : ℕ} (hk : k ≤ m) (h : f k ∈ Q.image some) : a ≤ k ∧ k ≤ b := by
    have hkD : k ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk⟩,h⟩
    exact ⟨D.min'_le k hkD,D.le_max' k hkD⟩
  have hl : f (a-1) ∉ Q.image some := by
    intro h
    have := bounds (by omega) h
    omega
  have hr : f (b+1) ∉ Q.image some := by
    intro h
    have := bounds endlt h
    omega
  have left := hf.adj (a-1) (by omega)
  rw [Nat.sub_add_cancel pos] at left
  have el := boundary_of_mask left.symm hqa hl
  have er := boundary_of_mask (hf.adj b endlt) hqb hr
  have diff : f (a-1) ≠ f (b+1) := by
    intro e
    have := hf.inj (by omega) endlt e
    omega
  have pair : (f (a-1) = none ∧ f (b+1) = some s) ∨
      (f (a-1) = some s ∧ f (b+1) = none) := by
    rcases el with l | l <;> rcases er with r | r
    · exact (diff (l.trans r.symm)).elim
    · exact .inl ⟨l,r⟩
    · exact .inr ⟨l,r⟩
    exact (diff (l.trans r.symm)).elim
  have mid (k : ℕ) (hk : a ≤ k) (hk' : k ≤ b) : f k ∈ Q.image some := by
    induction k, hk using Nat.le_induction with
    | base => exact hqa
    | succ k hk ih =>
      by_contra h
      have door := boundary_of_mask (hf.adj k (by omega)) (ih (by omega)) h
      have same : f (k+1) = f (a-1) ∨ f (k+1) = f (b+1) := by
        rcases pair with ⟨l,r⟩ | ⟨l,r⟩
        · exact door.imp (fun e => e.trans l.symm) (fun e => e.trans r.symm)
        exact door.symm.imp (fun e => e.trans l.symm) (fun e => e.trans r.symm)
      rcases same with e | e
      · have := hf.inj (by omega) (by omega) e
        omega
      have := hf.inj (by omega) endlt e
      omega
  refine ⟨a-1,b+1,by omega,endlt,pair,?_⟩
  intro k hk
  constructor
  · intro h
    have := bounds hk h
    omega
  intro h
  exact mid k (by omega) (by omega)

/-- Even when a route is only known to meet Q, it uses s. When it
    covers Q, removing Q gives the two explicit outside routes. -/
theorem split_mask (hx : x ∉ Q.image some) (hz : z ∉ Q.image some)
    (hit : ∃ v ∈ Q.image some, v ∈ A) (h : Six.Route (mask G Q s) A x z) :
    some s ∈ A ∧ ∃ L H : Finset (Option V), ∃ e f : Option V,
      ((e = none ∧ f = some s) ∨ (e = some s ∧ f = none)) ∧
      Six.Route (K3.plus G) L x e ∧ Six.Route (K3.plus G) H f z ∧
      Disjoint L (Q.image some) ∧ Disjoint H (Q.image some) ∧ Disjoint L H ∧
      (Q.image some ⊆ A → L ∪ Q.image some ∪ H = A) := by
  obtain ⟨q,m,hq,rfl,rfl,mem⟩ := index_route h
  obtain ⟨v,hv,hvA⟩ := hit
  obtain ⟨t,ht,rfl⟩ := (mem v).mpr hvA
  obtain ⟨i,j,hij,hj,pair,inside⟩ := mask_interval hq hx hz ⟨t,ht,hv⟩
  have hi : i ≤ m := hij.le.trans hj
  constructor
  · apply (mem _).mp
    rcases pair with h | h
    · exact ⟨j,hj,h.2⟩
    exact ⟨i,hi,h.1⟩
  refine ⟨block q 0 i,block q j m,q i,q j,pair,
    unmask_route (block_route hq (Nat.zero_le _) hi),
    unmask_route (block_route hq hj le_rfl),?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    have hki := (mem_Icc.mp hk).2
    exact (not_lt_of_ge hki) ((inside k (hki.trans hi)).mp hu').1
  · apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    obtain ⟨hjk,hkm⟩ := mem_Icc.mp hk
    exact (not_lt_of_ge hjk) ((inside k hkm).mp hu').2
  · apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    obtain ⟨l,hl,he⟩ := mem_image.mp hu'
    have hki := (mem_Icc.mp hk).2
    obtain ⟨hjl,hlm⟩ := mem_Icc.mp hl
    have := hq.inj hlm (hki.trans hi) he
    omega
  intro sub
  apply Subset.antisymm
  · exact union_subset (union_subset (fun u hu => (mem u).mp (block_on hi hu)) sub)
      (fun u hu => (mem u).mp (block_on le_rfl hu))
  intro u hu
  obtain ⟨k,hk,rfl⟩ := (mem u).mpr hu
  rw [mem_union,mem_union]
  by_cases l : k ≤ i
  · exact .inl (.inl (block_mem (Nat.zero_le _) l))
  by_cases r : j ≤ k
  · exact .inr (block_mem r hk)
  exact .inl (.inr ((inside k hk).mpr ⟨by omega,by omega⟩))

namespace Pin
variable {w c y : V} {p : ℕ → V} {n k r j : ℕ} {R S Y W : Finset V}

private theorem frozen_sub (a : Pin G p n S Y Q W c s y r j) :
    Q.image some ⊆ base p n := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  rw [mem_base,on_rise_some]
  rw [a.run] at hv
  exact block_on (by have := a.later; have := a.inside; omega) hv

private theorem joins_s (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y) :
    G.Adj c s := by
  have h := d.path.adj (r-1) (by have := a.later; have := a.inside; omega)
  rwa [a.last,Nat.sub_add_cancel a.pos,a.sep] at h

private theorem through (a : Pin G p n S Y Q W c s y r j) {b : V} (hb : b ∈ W) :
    Six.Route (K3.plus G) (Q.image some) (some b) (some c) := by
  by_cases e : b = c
  · subst b
    have eq : W = Q := a.portion.resolve_right (by
      intro h
      rw [h] at hb
      exact notMem_erase _ _ hb)
    rw [a.singleton eq,image_singleton]
    exact Six.Route.one _ _
  have clique : K3.Clique (K3.plus G) (Q.image some) := by
    intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact a.clique i hi j hj (fun h => ne (congrArg some h))
  exact Budget.clique_ends clique (mem_image_of_mem _ (a.wsub hb))
    (mem_image_of_mem _ a.terminal) (fun h => e (Option.some.inj h))

private theorem old_root (hx : x ∈ roots S y) (ne : x ≠ some y) :
    x ∈ insert none (S.image some) := by
  cases x with
  | none => exact mem_insert_self ..
  | some v =>
    exact mem_insert_of_mem (mem_image_of_mem _ ((mem_roots.mp hx).resolve_left
      (fun h => ne (congrArg some h))))

private theorem old_door (hs : s ∈ S) (hx : x = none ∨ x = some s) :
    x ∈ insert none (S.image some) := by
  rcases hx with rfl | rfl
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_image_of_mem _ hs)

private theorem in_region {v : V} (hv : v ∈ region Y Q y) : some v ∉ Q.image some := by
  simpa using (mem_region.mp hv).2.2

variable [Fintype V]

private theorem old_path (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (region Y Q y).image some)
    (hx : x ∈ insert none (S.image some)) (hz : z ∈ insert none (S.image some))
    (h : Six.Route (K3.plus G) A x z) : False := by
  obtain ⟨l,hl,rfl,he⟩ := h
  refine no_outer_path d.path (by have := a.inside; omega) d.sides.connected d.missed
    d.sides.hit hl cover ?_ he hx hz
  intro v hv h
  rcases mem_union.mp (allow (List.mem_toFinset.mpr h)) with hp | ht
  · exact d.missed v hv (on_rise_some.mp (mem_base.mp hp))
  have hy : v ∈ region Y Q y := by simpa using ht
  exact Finset.disjoint_left.mp d.sides.split.1 (mem_region.mp hy).1 hv

/-- From the new root y, turn the first outside path around and enter
    Q at a neighbor of y. Its last vertex c sees either possible exit. -/
private theorem open_y (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (region Y Q y).image some)
    (hz : z ∈ roots S y) (hr : Six.Route (mask G Q s) A (some y) z) : False := by
  have sub := a.frozen_sub.trans cover
  have hc := mem_image_of_mem some a.terminal
  obtain ⟨_,L,H,e,f,pair,left,right,lq,hq,lh,eq⟩ :=
    split_mask (by simpa using a.yout d) (Finset.disjoint_left.mp (a.root_out d) hz)
      ⟨_,hc,sub hc⟩ hr
  have old := old_door a.root (pair.imp And.left And.left)
  have exit : (K3.plus G).Adj (some c) f := by
    rcases pair with ⟨_,h⟩ | ⟨_,h⟩
    · rw [h]
      exact a.joins_s d
    rw [h]
    trivial
  have ne : z ≠ some y := by
    intro he
    exact Finset.disjoint_left.mp lh left.first (he ▸ right.last)
  obtain ⟨b,hb,eb⟩ := a.hit
  have start := left.back.join (a.through hb) lq eb
  have result := start.join right (disjoint_union_left.mpr ⟨lh,hq.symm⟩) exit
  rw [eq sub] at result
  exact a.old_path d cover allow old (old_root hz ne) result

/-- No path in the masked graph can cover the board between two roots,
    even if it uses additional vertices in the remaining region. -/
theorem blocked (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {A : Finset (Option V)} {x z : Option V}
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (region Y Q y).image some)
    (hx : x ∈ roots S y) (hz : z ∈ roots S y)
    (hr : Six.Route (mask G Q s) A x z) : False := by
  by_cases ex : x = some y
  · subst x
    exact a.open_y d cover allow hz hr
  by_cases ez : z = some y
  · subst z
    exact a.open_y d cover allow hx hr.back
  exact a.old_path d cover allow (old_root hx ex) (old_root hz ez) (unmask_route hr)

/-- At a single exposed contact, place Q between the two old ends.
    The new ends are the two doors of the removed run. -/
theorem single (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {A : Finset (Option V)} {v t : V}
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (region Y Q y).image some)
    (hv : v ∈ region Y Q y) (ht : t ∈ insert y S) (ec : G.Adj c v) (hw : Hits G t W)
    (hr : Six.Route (mask G Q s) A (some v) (some t)) : False := by
  have sub := a.frozen_sub.trans cover
  have hc := mem_image_of_mem some a.terminal
  have ht' : some t ∈ roots S y := mem_roots.mpr (mem_insert.mp ht)
  obtain ⟨_,L,H,e,f,pair,left,right,lq,hq,lh,eq⟩ :=
    split_mask (in_region hv) (Finset.disjoint_left.mp (a.root_out d) ht')
      ⟨_,hc,sub hc⟩ hr
  obtain ⟨b,hb,eb⟩ := hw
  have start := left.back.join (a.through hb).back lq ec.symm
  have result := start.join right.back (disjoint_union_left.mpr ⟨lh,hq.symm⟩) eb.symm
  rw [eq sub] at result
  exact a.old_path d cover allow (old_door a.root (pair.imp And.left And.left))
    (old_door a.root (pair.imp And.right And.right).symm) result

/-- The route ending at s already contains both doors. After deleting
    Q, join its two outside parts at s and u. Reinsert Q between the
    universal vertex and v, then continue to t along the other route. -/
theorem double (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {A B : Finset (Option V)} {v u t : V}
    (cover : base p n ⊆ A ∪ B) (allow : A ∪ B ⊆ base p n ∪ (region Y Q y).image some)
    (dis : Disjoint A B) (hv : v ∈ region Y Q y) (hu : u ∈ region Y Q y)
    (ht : t ∈ S) (ne : t ≠ s) (ec : G.Adj c v) (es : G.Adj s u)
    (no : ¬Hits G s W) (hA : Six.Route (mask G Q s) A (some v) (some t))
    (hB : Six.Route (mask G Q s) B (some u) (some s)) : False := by
  -- Disjointness already separates the two endpoints, and the clique
  -- can be reordered even if s has other neighbors in W.
  have _exposure := And.intro ne no
  have ht' : some t ∈ roots S y := mem_roots.mpr (.inr ht)
  have sub : Q.image some ⊆ B := by
    intro b hb
    refine (mem_union.mp (cover (a.frozen_sub hb))).resolve_left ?_
    intro ha
    have hs := (split_mask (in_region hv) (Finset.disjoint_left.mp (a.root_out d) ht')
      ⟨_,hb,ha⟩ hA).1
    exact Finset.disjoint_left.mp dis hs hB.last
  have hc := mem_image_of_mem some a.terminal
  obtain ⟨_,L,H,e,f,pair,left,right,lq,hq,lh,eq⟩ :=
    split_mask (in_region hu) (by simpa using a.sout d) ⟨_,hc,sub hc⟩ hB
  obtain ⟨he,hf⟩ := pair.resolve_right (by
    rintro ⟨h,_⟩
    exact Finset.disjoint_left.mp lh (h ▸ left.last) right.last)
  subst e
  subst f
  obtain ⟨b,hb,_⟩ := a.hit
  have start := right.join left lh.symm es
  have mid := start.join (a.through hb) (disjoint_union_left.mpr ⟨hq,lq⟩) (by trivial)
  have ord : H ∪ L ∪ Q.image some = B := by
    rw [← eq sub]
    ac_rfl
  rw [ord] at mid
  have result := mid.join (unmask_route hA) dis.symm ec
  rw [union_comm] at result
  exact a.old_path d cover allow (mem_insert_of_mem (mem_image_of_mem _ a.root))
    (mem_insert_of_mem (mem_image_of_mem _ ht)) result

omit [Fintype V] in
/-- Orient the two paths so that the first contains c. Any intersection
    of the other path with Q would put s on both paths. Depending on the
    orientation of the two doors, attach either v or u to c. -/
private theorem join_contacts (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {A B : Finset (Option V)} {v u t h : V}
    (cover : base p n ⊆ A ∪ B) (dis : Disjoint A B)
    (hv : v ∈ region Y Q y) (hu : u ∈ region Y Q y) (ht : t ∈ S) (hh : h ∈ S)
    (ev : G.Adj c v) (eu : G.Adj c u) (sv : G.Adj s v) (su : G.Adj s u)
    (hA : Six.Route (mask G Q s) A (some v) (some t))
    (hB : Six.Route (mask G Q s) B (some u) (some h)) (hc : some c ∈ A) :
    Six.Route (K3.plus G) (A ∪ B) (some t) (some h) := by
  have out {i : V} (hi : i ∈ S) : some i ∉ Q.image some :=
    Finset.disjoint_left.mp (a.root_out d) (mem_roots.mpr (.inr hi))
  obtain ⟨hs,L,H,e,f,pair,left,right,lq,hq,lh,eq⟩ :=
    split_mask (in_region hv) (out ht) ⟨_,mem_image_of_mem some a.terminal,hc⟩ hA
  have sub : Q.image some ⊆ A := by
    intro b hb
    refine (mem_union.mp (cover (a.frozen_sub hb))).resolve_right ?_
    intro hB'
    exact Finset.disjoint_left.mp dis hs
      (split_mask (in_region hu) (out hh) ⟨_,hb,hB'⟩ hB).1
  obtain ⟨b,hb,_⟩ := a.hit
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have start := right.back.join left lh.symm sv
    have mid := start.join (a.through hb) (disjoint_union_left.mpr ⟨hq,lq⟩) (by trivial)
    have ord : H ∪ L ∪ Q.image some = A := by rw [← eq sub]; ac_rfl
    rw [ord] at mid
    exact mid.join (unmask_route hB) dis eu
  have start := right.back.join (a.through hb) hq (by trivial)
  have mid := start.join left (disjoint_union_left.mpr ⟨lh.symm,lq.symm⟩) ev
  have ord : H ∪ Q.image some ∪ L = A := by rw [← eq sub]; ac_rfl
  rw [ord] at mid
  exact mid.join (unmask_route hB) dis su

/-- The two exposed vertices cannot both see c and s when their
    disjoint paths end at old separators and jointly cover the board. -/
theorem paired_contacts (a : Pin G p n S Y Q W c s y r j) (d : Board G w p n k R S Y)
    {A B : Finset (Option V)} {v u t h : V}
    (cover : base p n ⊆ A ∪ B) (allow : A ∪ B ⊆ base p n ∪ (region Y Q y).image some)
    (dis : Disjoint A B) (hv : v ∈ region Y Q y) (hu : u ∈ region Y Q y)
    (ht : t ∈ S) (hh : h ∈ S) (ev : G.Adj c v) (eu : G.Adj c u)
    (sv : G.Adj s v) (su : G.Adj s u)
    (hA : Six.Route (mask G Q s) A (some v) (some t))
    (hB : Six.Route (mask G Q s) B (some u) (some h)) : False := by
  refine a.old_path d cover allow (mem_insert_of_mem (mem_image_of_mem _ ht))
    (mem_insert_of_mem (mem_image_of_mem _ hh)) ?_
  rcases mem_union.mp (cover (a.frozen_sub (mem_image_of_mem some a.terminal))) with hc | hc
  · exact a.join_contacts d cover dis hv hu ht hh ev eu sv su hA hB hc
  rw [union_comm] at cover ⊢
  exact (a.join_contacts d cover dis.symm hu hv hh ht eu ev su sv hB hA hc).back

end Pin
end Wow199.Alpha

end

/- AlphaQuota -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w c s y v : V}
    {p : ℕ → V} {n k r j m : ℕ} {R S Y Q W : Finset V}

noncomputable def concealed {b : ℕ} (G : SimpleGraph V)
    (C : Fin b → Finset (Option V)) (c : V) :=
  Budget.tags (K3.plus G) C (some c)

namespace Pin

theorem covers_region (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n k R S Y) (z : V) (hz : z ∈ region Y Q y)
    (e : G.Adj v z) : v = c ∨ v ∈ insert y S ∨ v ∈ region Y Q y := by
  by_cases eq : v = c
  · exact .inl eq
  by_cases member : v ∈ insert y S
  · exact .inr (.inl member)
  obtain ⟨ne,out⟩ := (not_or.mp (mt mem_insert.mpr member))
  obtain ⟨hy,hy',hq⟩ := mem_region.mp hz
  have hY := (d.sides.cover v).resolve_right (fun h =>
    d.sides.split.2 z hy v (h.resolve_left out) e.symm)
  refine .inr (.inr (mem_region.mpr ⟨hY,ne,?_⟩))
  intro h
  have hv : v ∈ W := by
    rcases a.portion with he | he
    · rwa [he]
    rw [he]
    exact mem_erase.mpr ⟨eq,h⟩
  exact (a.only v hv z hy e).elim hq hy'

theorem label_out (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n k R S Y) (h : v ∈ insert y S) : v ∉ Q := by
  rcases mem_insert.mp h with e | h
  · exact e.symm ▸ a.yout d
  exact fun hc => Finset.disjoint_left.mp d.sides.left (a.sub hc) h

theorem class_out {A : Finset (Option V)}
    (ha : A ⊆ (region Y Q y).image some) {u : Option V} (hu : u ∈ A) :
    u ∉ Q.image some := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (ha hu)
  simpa using (mem_region.mp hz).2.2

variable [Fintype V]

/-- Count the original neighbours of a class using the working graph
    and a single possible contribution from c. -/
theorem marked_bound (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n m R S Y) (hs : CutBound G k)
    {A : Finset (Option V)} (ha : A ⊆ (region Y Q y).image some) (hne : A.Nonempty)
    (delta : ℕ) (hcost : Hits (K3.plus G) (some c) A → 1 ≤ delta) :
    k ≤ (piecesAt (mask G Q s) A ((insert y S).image some ∪
      ((region Y Q y).image some \ A))).card + delta := by
  let Z := region Y Q y
  let cut := piecesAt (mask G Q s) A ((insert y S).image some ∪ (Z.image some \ A))
  obtain ⟨B,hB,eq,_⟩ := take_some ha
  have bsub : B ⊆ Y := fun _ h => (mem_region.mp (hB h)).1
  have lift : ∀ x, some x ∈ A ↔ x ∈ B := by
    intro x
    rw [eq]
    simp
  obtain ⟨v,hv⟩ := hne
  obtain ⟨z,hz,hvz⟩ := mem_image.mp (ha hv)
  have hzB := (lift z).mp (hvz.symm ▸ hv)
  obtain ⟨o,ho⟩ := d.sides.exterior
  let K := piecesAt G B Bᶜ
  have mem : ∀ x, x ∈ K ↔ x ∉ B ∧ Hits G x B := by
    intro x
    rw [mem_piecesAt,mem_compl]
  have outside : o ∉ B := fun h => Finset.disjoint_left.mp d.sides.split.1 (bsub h) ho
  have bound : k ≤ K.card := by
    apply hs
    apply closed_cut hzB outside (fun h => ((mem z).mp h).1 hzB)
    · intro h
      obtain ⟨u,hu,e⟩ := ((mem o).mp h).2
      exact d.sides.split.2 u (bsub hu) o ho e.symm
    intro u hu x e
    by_cases hx : x ∈ B
    · exact .inl hx
    exact .inr ((mem x).mpr ⟨hx,u,hu,e.symm⟩)
  have rest : (K.erase c).card ≤ cut.card := by
    apply card_le_card_of_injOn some _ (Option.some_injective V).injOn
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    obtain ⟨off,u,hu,e⟩ := (mem x).mp hx
    have huA := (lift u).mpr hu
    have hx' := (a.covers_region d u (hB hu) e).resolve_left ne
    have out : some x ∉ Q.image some := by
      rcases hx' with h | h
      · simpa using a.label_out d h
      simpa using (mem_region.mp h).2.2
    refine mem_piecesAt.mpr ⟨?_,some u,huA,mask_out out (class_out ha huA) e⟩
    rcases hx' with h | h
    · exact mem_union_left _ (mem_image_of_mem _ h)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ h,mt (lift _).mp off⟩)
  change k ≤ cut.card + delta
  by_cases hc : c ∈ K
  · obtain ⟨x,hx,e⟩ := ((mem c).mp hc).2
    have := hcost ⟨_,(lift x).mpr hx,e⟩
    have := card_erase_add_one hc
    omega
  rw [erase_eq_of_notMem hc] at rest
  omega

theorem working_bound (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n m R S Y) (hs : CutBound G k) (ht : TreeBound G k)
    (l : Budget.Ledger (mask G Q s) ((region Y Q y).image some)
      ((insert y S).image some) (m+1))
    (skip : ∀ i, l.f i 0 ≠ some s) :
    k + (piecesAt G W (S.erase s)).card ≤
      (Budget.tags (mask G Q s) l.C (some s)).card + (concealed G l.C c).card := by
  have hm := fun i => a.marked_bound d hs (l.classes.1 i) (l.classes.2.1 i)
    (if i ∈ concealed G l.C c then 1 else 0)
    (fun h => by rw [ite_eq_left (show i ∈ concealed G l.C c from Budget.mem_tags.mpr h)])
  have dis := (a.region_out d).symm.mono_left (subset_insert _ _)
  have mem : some s ∈ (insert y S).image some := mem_image_of_mem _ (mem_insert_of_mem a.root)
  have lower := l.marked_row (concealed G l.C c) hm dis mem skip
  have eq : ((insert y S).image some).erase (some s) = ((insert y S).erase s).image some := by
    ext x
    cases x <;> simp [and_comm]
  rw [eq,sum_image (Option.some_injective V).injOn] at lower
  have sep : Disjoint (region Y Q y) Q :=
    Finset.disjoint_left.mpr (fun _ hz => (mem_region.mp hz).2.2)
  have upper : (∑ z ∈ (insert y S).erase s,
      capacity (mask G Q s) (some z) ((region Y Q y).image some)) ≤
      ∑ z ∈ (insert y S).erase s, capacity G z (region Y Q y) :=
    sum_le_sum fun _ hz => mask_capacity (a.label_out d (mem_of_mem_erase hz)) sep
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k m,Budget.demand] at lower
  have := a.cost d ht
  omega

end Pin
end Wow199.Alpha

end

/- AlphaLabels -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {w c s y : V}
    {p : ℕ → V} {n k r j : ℕ} {R S Y Q W : Finset V}

private theorem forbid_count {M D : Finset (Fin (k+1))} (f : Fin (k+1) → V)
    (inj : Function.Injective f) (top : D.card ≤ k)
    (size : S.card = k) (four : 4 ≤ k) (root : s ∈ S)
    (limit : k + (piecesAt G W (S.erase s)).card ≤ D.card + M.card)
    (many : k ≤ (piecesAt G W S).card + 2)
    (miss : ∀ i ∈ M, f i ∈ S ∧ ¬Hits G (f i) W ∧ ¬Hits G s W)
    (cross : ∀ i ∈ M, f i = s → ∀ h ∈ D, f h = s ∨ f h = y) : False := by
  let B := piecesAt G W S
  let A := piecesAt G W (S.erase s)
  have sub : B ⊆ insert s A := by
    intro z hz
    obtain ⟨ht,h⟩ := mem_piecesAt.mp hz
    by_cases e : z = s
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_piecesAt.mpr ⟨mem_erase.mpr ⟨e,ht⟩,h⟩)
  have one := (card_le_card sub).trans (card_insert_le ..)
  have positive : M.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at limit
    change k + A.card ≤ _ at limit
    change k ≤ B.card+2 at many
    omega
  obtain ⟨i,hi⟩ := positive
  have h := (miss i hi).2.2
  have sub' : B ⊆ A := by
    intro z hz
    obtain ⟨ht,hz⟩ := mem_piecesAt.mp hz
    exact mem_piecesAt.mpr ⟨mem_erase.mpr ⟨fun e => h (e ▸ hz),ht⟩,hz⟩
  have hsub := card_le_card sub'
  change k + A.card ≤ _ at limit
  change k ≤ B.card+2 at many
  have dis : Disjoint (M.image f) B := by
    apply Finset.disjoint_left.mpr
    intro z hz hB
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact (miss l hl).2.1 (mem_piecesAt.mp hB).2
  have sb : M.image f ∪ B ⊆ S :=
    union_subset (image_subset_iff.mpr fun _ h => (miss _ h).1)
      (fun _ h => (mem_piecesAt.mp h).1)
  have card := card_le_card sb
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,size] at card
  have eq : M.image f ∪ B = S := by
    apply eq_of_subset_of_card_le sb
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,size]
    omega
  have source := (mem_union.mp (show s ∈ M.image f ∪ B from eq.symm ▸ root)).resolve_right
    (fun h' => h (mem_piecesAt.mp h').2)
  obtain ⟨i,hi,hi'⟩ := mem_image.mp source
  have few : D.image f ⊆ ({s,y} : Finset V) := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    simpa only [mem_insert,mem_singleton] using cross i hi hi' l hl
  have upper := (card_le_card few).trans (card_insert_le ..)
  rw [card_image_of_injective _ inj,card_singleton] at upper
  omega

end Wow199.Alpha

namespace Wow199.Alpha.Pin
open Budget

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w c s y : V}
    {p : ℕ → V} {n k r j : ℕ} {R S Y Q W : Finset V}

theorem active (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n k R S Y) :
    ∃ l : Loom (mask G Q s) ((region Y Q y).image some) ((insert y S).image some) (k+1),
      l.P = base p n ∧ (∀ i, l.f i 0 ≠ some s) ∧
      ∃ f : Fin (k+1) → V, Function.Injective f ∧ ∀ i,
        f i ∈ insert y S ∧ l.exit (i-1) = some (f i) := by
  have g := a.chamber d (fun cover allow hx hz hr => a.blocked d cover allow hx hz hr)
  have free : ∀ v ∈ (region Y Q y).image some, (mask G Q s).Adj none v := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mask_out (by simp) (by simpa using (mem_region.mp hx).2.2) (by trivial)
  obtain ⟨l,ends,eq,raw⟩ := Budget.loom_marked (mask_sub G Q s) free d.path
    (by have := a.inside; omega) g (by have := d.four; omega) (a.count d)
  refine ⟨l,eq,?_,?_⟩
  · intro i he
    obtain ⟨z,hz,e⟩ := ends i
    exact a.no_s d hz (he ▸ e)
  have point : ∀ i : Fin (k+1), ∃ t ∈ insert y S, l.exit (i-1) = some t := by
    intro i
    obtain ⟨hm,z,hz,e⟩ := raw (i-1)
    have hn : l.exit (i-1) ≠ none := fun h => a.no_none d hz (h ▸ e)
    obtain ⟨t,ht,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hn)
    exact ⟨t,ht,he.symm⟩
  choose f hf he using point
  refine ⟨f,?_,fun i => ⟨hf i,he i⟩⟩
  intro i h eq'
  by_contra ne
  have diff : i-1 ≠ h-1 := fun e => ne (by simpa only [sub_add_cancel] using congrArg (· + (1 : Fin (k+1))) e)
  have e := (he i).trans ((congrArg some eq').trans (he h).symm)
  exact Finset.disjoint_left.mp (l.apart _ _ diff) (l.leg _).last (e.symm ▸ (l.leg _).last)

theorem impossible (a : Pin G p n S Y Q W c s y r j)
    (d : Board G w p n k R S Y) (hs : CutBound G k) (ht : TreeBound G k) : False := by
  obtain ⟨l,eq,skip,f,inj,labels⟩ := a.active d
  have tight : l.tight := by
    intro J hJ hi
    apply Budget.lift_indep (a.independent_region d) J hJ
    intro v hv z hz e
    exact hi v hv z hz (mask_out (class_out hJ hv) (class_out hJ hz) e)
  obtain ⟨m,ready,minimal⟩ := l.best tight
  obtain ⟨rib,rf,rB⟩ := ready.ribbon_labeled minimal
  obtain ⟨book,bf,sub⟩ := rib.ledger_labeled
  rw [rB] at sub
  have low := a.working_bound d hs ht book (by rw [bf,rf]; exact skip)
  have direct : (tags (mask G Q s) book.C (some s)).card ≤ k := by
    have out : some s ∉ (region Y Q y).image some :=
      Finset.disjoint_right.mp (a.region_out d) (mem_roots.mpr (.inr a.root))
    have sep : Disjoint (region Y Q y) Q :=
      Finset.disjoint_left.mpr (fun _ hz => (mem_region.mp hz).2.2)
    exact (book.classes.leaves out).trans ((mask_capacity (a.sout d) sep).trans
      ((Nat.le_add_left _ _).trans (a.limit d ht a.root)))
  have miss : ∀ i ∈ concealed G book.C c, f i ∈ S ∧ ¬Hits G (f i) W ∧ ¬Hits G s W := by
    intro i hi
    obtain ⟨z,hz,e⟩ := mem_tags.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (book.classes.1 i hz)
    have ec : G.Adj c v := e
    have nos : ¬Hits G s W := by
      intro h
      obtain ⟨hY,ne,hQ⟩ := mem_region.mp hv
      exact a.end_miss h v hY hQ ne ec
    obtain ⟨shift,_⟩ := ready.expose (sub i hz)
    obtain ⟨layout,stop,tip⟩ := shift.solo_with ready.valid ready.apart
    obtain ⟨A,cover,allow,route⟩ := layout.one_route
    rw [tip,stop,(labels i).2] at route
    rw [eq] at cover allow
    have no : ¬Hits G (f i) W := fun h =>
      a.single d cover allow hv (labels i).1 ec h route
    exact ⟨(mem_insert.mp (labels i).1).resolve_left (fun h => no (h.symm ▸ a.hit)),no,nos⟩
  apply forbid_count (y := y) f inj direct d.size d.four a.root low (a.many d hs) miss
  intro i hi he h hh
  by_cases h1 : f h = s
  · exact .inl h1
  by_cases h2 : f h = y
  · exact .inr h2
  have hS := (mem_insert.mp (labels h).1).resolve_left h2
  have ne : i ≠ h := fun e => h1 (e ▸ he)
  obtain ⟨z,hz,e⟩ := mem_tags.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (book.classes.1 i hz)
  obtain ⟨z',hz',e'⟩ := mem_tags.mp hh
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (book.classes.1 h hz')
  obtain ⟨left,_⟩ := ready.expose (sub i hz)
  obtain ⟨right,clear⟩ := ready.expose (sub h hz')
  obtain ⟨layout,stop,_,ti,th,_⟩ :=
    left.dual_with right ready.valid ready.apart ne (ready.compatible left clear ne)
  obtain ⟨A,B,cover,allow,dis,hA,hB⟩ := layout.two_routes ne
  rw [ti,stop,(labels h).2] at hA
  rw [th,stop,(labels i).2,he] at hB
  rw [eq] at cover allow
  exact (a.double d cover allow dis hv hu hS h1 e e'.1 (miss i hi).2.2 hA hB).elim

end Wow199.Alpha.Pin

end
