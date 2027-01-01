import PrescribedPaths.Road

/- ReverseCost -/
section
/- The retained classes see no vertex of the frozen run in the original
   graph. All their boundary costs can therefore be charged to the
   active region, leaving only the extra roots to pay for the other side. -/
open SimpleGraph Finset Wow190
open Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.ExtraRoots

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {H R S Y I U X : Finset V} {s w : V} {k b : ℕ}

/-- The lower bound only needs the boundary estimates for the retained
    classes, even if other subsets do not satisfy the same estimates. -/
theorem retained_paid (l : Ledger G H S b) (dis : Disjoint S H)
    (low : ∀ i, k ≤ (piecesAt G (l.C i) (S ∪ (H \ l.C i))).card) :
    k*b ≤ ∑ x ∈ S, capacity G x H := by
  have total := l.marked_sum (k := k) ∅ (fun i => by simpa using low i)
  rw [card_empty,Nat.add_zero] at total
  have pay := l.surplus_on S l.real (fun i => (l.strips i).pay l.classes)
  refine total.trans ((Nat.add_le_add_left pay _).trans ?_)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hz =>
    (Nat.add_sub_of_le (l.classes.leaves (Finset.disjoint_left.mp dis hz))).le

/-- Join the two maximizing trees at their common root. -/
theorem apart_capacity {A B : Finset V} (ap : Apart G A B) (z : V) :
    capacity G z A + capacity G z B ≤ capacity G z (A ∪ B) := by
  obtain ⟨L,hl,hL,el⟩ := capacity_witness G z A
  obtain ⟨T,ht,hT,et⟩ := capacity_witness G z B
  have sep : Apart G L T := ⟨ap.1.mono hl ht,fun _ hx _ hy => ap.2 _ (hl hx) _ (ht hy)⟩
  rw [← el,← et,← card_union_of_disjoint sep.1]
  exact capacity_ge (union_subset_union hl ht) (joint_sprout hL hT sep)

variable [Fintype V] {p : ℕ → V} {n r : ℕ}

/-- A class avoiding X has all its original boundary neighbours in
    the mask, as real roots or as other vertices of the active region. -/
theorem clear_boundary (d : Sides G R S Y I) (hs : CutBound G k)
    {A : Finset (Option V)} (sub : A ⊆ (Y \ (X ∪ U)).image some) (ne : A.Nonempty)
    (clear : ∀ x ∈ X, ¬Hits (K3.plus G) (some x) A) :
    k ≤ (piecesAt (mask G X s) A
      ((S ∪ U).image some ∪ ((Y \ (X ∪ U)).image some \ A))).card := by
  obtain ⟨B,hB,rfl,_⟩ := take_some sub
  have byY : B ⊆ Y := hB.trans sdiff_subset
  obtain ⟨v,hv⟩ := ne
  obtain ⟨z,hz,_⟩ := mem_image.mp hv
  obtain ⟨o,ho⟩ := d.exterior
  let K := piecesAt G B Bᶜ
  have mem (x : V) : x ∈ K ↔ x ∉ B ∧ Hits G x B := by
    rw [mem_piecesAt,mem_compl]
  have outside : o ∉ B := fun h => Finset.disjoint_left.mp d.split.1 (byY h) ho
  have bound : k ≤ K.card := by
    apply hs
    apply closed_cut hz outside (fun h => ((mem z).mp h).1 hz)
    · intro h
      obtain ⟨u,hu,e⟩ := ((mem o).mp h).2
      exact d.split.2 u (byY hu) o ho e.symm
    intro u hu x e
    by_cases hx : x ∈ B
    · exact .inl hx
    exact .inr ((mem x).mpr ⟨hx,u,hu,e.symm⟩)
  refine bound.trans (card_le_card_of_injOn some ?_ (Option.some_injective V).injOn)
  intro x hx
  obtain ⟨off,u,hu,e⟩ := (mem x).mp hx
  have out : x ∉ X := fun h => clear _ h ⟨some u,mem_image_of_mem _ hu,e⟩
  have uout : u ∉ X := fun h => (mem_sdiff.mp (hB hu)).2 (mem_union_left _ h)
  refine mem_piecesAt.mpr ⟨?_,some u,mem_image_of_mem _ hu,
    mask_out (by simpa using out) (by simpa using uout) e⟩
  by_cases root : x ∈ S ∪ U
  · exact mem_union_left _ (mem_image_of_mem _ root)
  have inY := (d.cover x).resolve_right (fun h =>
    d.split.2 u (byY hu) x (h.resolve_left (fun hS => root (mem_union_left _ hS))) e.symm)
  have region : x ∈ Y \ (X ∪ U) := mem_sdiff.mpr ⟨inY,fun h =>
    (mem_union.mp h).elim out (fun hU => root (mem_union_right _ hU))⟩
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ region,by simpa using off⟩)

/-- The total active capacity bound is independent of the number of
    real roots and of any hypothesis on the movable part of the run. -/
theorem reverse_lower (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) (hs : CutBound G k)
    (l : Ledger (mask G (run p r) (p r)) ((Y \ (run p r ∪ U)).image some)
      ((S ∪ U).image some) b)
    (clear : ∀ i, ∀ x ∈ run p r, ¬Hits (K3.plus G) (some x) (l.C i)) :
    k*b ≤ ∑ s ∈ S ∪ U, capacity G s (Y \ (run p r ∪ U)) := by
  have dis := (a.region_out d).symm.mono_left (subset_insert _ _)
  have lower := retained_paid l dis (k := k) (fun i =>
    clear_boundary d.sides hs (l.classes.1 i) (l.classes.2.1 i) (clear i))
  rw [sum_image (Option.some_injective V).injOn] at lower
  have sep : Disjoint (Y \ (run p r ∪ U)) (run p r) :=
    Finset.disjoint_left.mpr fun _ hv h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
  apply lower.trans
  apply sum_le_sum
  intro z hz
  apply mask_capacity _ sep
  exact fun h => Finset.disjoint_left.mp (a.root_out d f)
    (mem_insert_of_mem (mem_image_of_mem _ hz)) (mem_image_of_mem _ h)

omit [Fintype V] in
/-- Each old root also contributes a vertex of R. The new roots alone
    have room for one further unit. This holds for any part of the frozen
    run anticomplete to the active region. -/
theorem joint_cost (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) (ht : TreeBound G k) {A : Finset V} (sub : A ⊆ run p r)
    (ap : Apart G A (Y \ (run p r ∪ U))) :
    (∑ s ∈ S ∪ U, capacity G s A) + (∑ s ∈ S ∪ U, capacity G s (Y \ (run p r ∪ U))) ≤
      k*(S ∪ U).card + U.card := by
  let W := Y \ (run p r ∪ U)
  have inY : A ∪ W ⊆ Y := union_subset (sub.trans (d.part_sub f)) sdiff_subset
  have cost (z : V) (hz : z ∈ S ∪ U) :
      capacity G z A + capacity G z W ≤ k + if z ∈ U then 1 else 0 := by
    apply (apart_capacity ap z).trans
    change capacity G z (A ∪ W) ≤ _
    by_cases hu : z ∈ U
    · rw [ite_eq_left hu]
      have out : z ∉ A ∪ W := by
        intro mem
        rcases mem_union.mp mem with ha | hw
        · exact (mem_sdiff.mp (a.sub hu)).2 (sub ha)
        exact (mem_sdiff.mp hw).2 (mem_union_right _ hu)
      obtain ⟨T,ht',tree,eq⟩ := capacity_witness G z (A ∪ W)
      have bound := ht _ tree.tree
      rw [card_insert_of_notMem (fun h => out (ht' h)),eq] at bound
      omega
    rw [ite_eq_right hu,Nat.add_zero]
    have old := (mem_union.mp hz).resolve_right hu
    have row := row_capacity ht {Y} (by simp) (by simp) d.sides.split
      (Finset.disjoint_right.mp d.sides.left old) (d.sides.hit _ old)
    rw [sum_singleton] at row
    exact (capacity_mono inY).trans row
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,
    filter_mem_eq_of_subset (show U ⊆ S ∪ U from subset_union_right),
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm _ k] at total
  exact total

theorem reverse_cost (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) {b : ℕ} [NeZero b] (eq : (S ∪ U).card = b)
    (hs : CutBound G k) (ht : TreeBound G k)
    (l : Ledger (mask G (run p r) (p r)) ((Y \ (run p r ∪ U)).image some)
      ((S ∪ U).image some) b)
    (clear : ∀ i, ∀ x ∈ run p r, ¬Hits (K3.plus G) (some x) (l.C i))
    (ap : Apart G (moving G p r) (Y \ (run p r ∪ U))) :
    (∑ s ∈ S ∪ U, capacity G s (moving G p r)) ≤ U.card := by
  have lower := a.reverse_lower d f hs l clear
  have upper := a.joint_cost d f ht (d.move_inside f) ap
  rw [eq] at upper
  omega

end Wow199.Alpha.Road.ExtraRoots

end

/- ReverseLoom -/
section
/- The reversed order exchanges the roles of the universal vertex
   and the first real separator. Exactly one of the entering labels
   is the universal vertex. A one-run shift preserves the tips of
   the other runs. -/

open SimpleGraph Finset Wow190

namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {H S : Finset V} {l : Loom G H S b} {m : Fin b → ℕ} {j : Fin b} {x : V}

theorem Loom.exit_inj (l : Loom G H S b) : Function.Injective l.exit := by
  intro i j eq
  by_contra ne
  exact Finset.disjoint_left.mp (l.apart _ _ ne) (l.leg i).last (eq.symm ▸ (l.leg j).last)

theorem Shift.solo_tips (p : Shift l m j x) (hm : l.allows m) (hd : Separate l m) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j}, (∀ i, u.stop i 0 = l.exit i) ∧
      u.tip j = x ∧ ∀ i, i ≠ j → u.tip i = l.first i := by
  have pick : ∀ k, ∃ z, ∃ r : Shift l m k z,
      (k = j → z = x) ∧ (k ≠ j → z = l.first k ∧ r.free) := by
    intro k
    by_cases e : k = j
    · subst k
      exact ⟨x,p,fun _ => rfl,fun hn => (hn rfl).elim⟩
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
  obtain ⟨u,ends,_,hu,_,_⟩ := t.layout_with
  exact ⟨u,ends,(hu j).trans (hj j rfl),fun i hi => (hu i).trans (hb i hi).1⟩

end Wow199.Budget

open Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.ExtraRoots

variable {V : Type} {p : ℕ → V} {n r : ℕ}

/-- Reversing the real line and then adjoining the universal vertex
    reverses every arc of the initial circuit. -/
theorem back_arc {x y : Option V} (e : Arc (rise (rev p n)) (n+1) x y) :
    Arc (rise p) (n+1) y x := by
  rcases e with ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases i with
    | zero => exact .inr (by simp [rise,rev])
    | succ i =>
      refine .inl ⟨n-(i+1)+1,by omega,rfl,?_⟩
      simp only [rise,rev,show n-(i+1)+1 = n-i by omega]
  exact .inl ⟨0,Nat.zero_lt_succ _,rfl,by simp [rise,rev]⟩

variable [DecidableEq V] {G : SimpleGraph V} {w : V} {R S Y U : Finset V}

theorem back_base (p : ℕ → V) (n : ℕ) : base (rev p n) n = base p n := by
  ext v
  rw [mem_base,mem_base]
  cases v with
  | none => exact ⟨fun _ => ⟨0,Nat.zero_le _,rfl⟩,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
  | some v => rw [on_rise_some,on_rise_some,rev_on]

variable [Fintype V]

/-- The exit set on the reversed circuit consists of none and all
    real roots except the first separator on the original line. -/
theorem reverse_labels (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (eq : (S ∪ U).card = b)
    (blocked : ∀ {A : Finset (Option V)} {x z : Option V},
      base p n ⊆ A → A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some →
      x ∈ insert none ((S ∪ U).image some) → z ∈ insert none ((S ∪ U).image some) →
      Six.Route (mask G (run p r) (p r)) A x z → False) :
    ∃ l : Budget.Loom (mask G (run p r) (p r)) ((Y \ (run p r ∪ U)).image some)
        ((S ∪ U).image some) b, l.P = base p n ∧ (∀ i, l.f i 0 ≠ none) ∧
      univ.image l.exit = insert none (((S ∪ U).image some).erase (some (p r))) := by
  have gate := a.reverse_chamber d f blocked
  have free : ∀ v ∈ (Y \ (run p r ∪ U)).image some,
      (mask G (run p r) (p r)).Adj none v := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have out : y ∉ run p r := fun m => (mem_sdiff.mp hy).2 (mem_union_left _ m)
    exact mask_out (by simp) (by simpa using out) (by trivial)
  obtain ⟨l,ends,elp,raw⟩ := Budget.loom_marked_max (mask_sub G (run p r) (p r)) free
    d.path.flip (f.pos.trans_le f.le) gate hb ((a.reverse_count d f).trans eq)
  refine ⟨l,elp.trans (back_base p n),?_,?_⟩
  · intro i e
    obtain ⟨y,hy,arc⟩ := ends i
    rw [e] at arc
    exact a.no_none d f hy (back_arc arc)
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,v,hv,arc⟩ := raw i
    rcases mem_insert.mp mem with he | hr
    · exact mem_insert.mpr (.inl he)
    refine mem_insert_of_mem (mem_erase.mpr ⟨?_,hr⟩)
    intro he
    rw [he] at arc
    exact a.no_s d f hv (back_arc arc)
  have mem : some (p r) ∈ (S ∪ U).image some :=
    mem_image_of_mem some (mem_union_left _ f.sep)
  have no : none ∉ ((S ∪ U).image some).erase (some (p r)) := by simp
  rw [card_insert_of_notMem no,card_erase_add_one mem,
    card_image_of_injective _ (Option.some_injective V),eq,
    card_image_of_injective _ l.exit_inj,card_univ,Fintype.card_fin]

theorem reverse_loom (a : ExtraRoots p n S Y U r) (d : Road G w p n R S Y)
    (f : First p n S r) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (eq : (S ∪ U).card = b)
    (blocked : ∀ {A : Finset (Option V)} {x z : Option V},
      base p n ⊆ A → A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some →
      x ∈ insert none ((S ∪ U).image some) → z ∈ insert none ((S ∪ U).image some) →
      Six.Route (mask G (run p r) (p r)) A x z → False) :
    ∃ l : Budget.Loom (mask G (run p r) (p r)) ((Y \ (run p r ∪ U)).image some)
        ((S ∪ U).image some) b, l.P = base p n ∧
      (∀ i, l.exit i ∈ insert none ((S ∪ U).image some)) ∧ ∃ h, l.exit (h-1) = none := by
  obtain ⟨l,lp,_,labels⟩ := a.reverse_labels d f hb eq blocked
  refine ⟨l,lp,?_,?_⟩
  · intro i
    have mem : l.exit i ∈ univ.image l.exit := mem_image_of_mem _ (mem_univ i)
    rw [labels] at mem
    exact insert_subset_insert none (erase_subset ..) mem
  have hit : none ∈ univ.image l.exit := by rw [labels]; exact mem_insert_self ..
  obtain ⟨i,_,hi⟩ := mem_image.mp hit
  exact ⟨i+1,by rw [add_sub_cancel_right,hi]⟩

end Wow199.Alpha.Road.ExtraRoots

end

/- Fenced -/
section
/- The first run can be kept intact while all of its later contacts
   are made into roots at once. If both exposed ends are new, one
   opens the first run and the other contradicts minimality. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n r : ℕ} {w v t x y : V} {S Y R U X : Finset V}
    {L H A : Finset (Option V)} {a b : Option V}

theorem through (path : Six.Route G X x y) :
    Six.Route (K3.plus G) (X.image some) (some x) (some y) := by
  obtain ⟨l,hl,rfl,hx,hy⟩ := path
  refine ⟨l.map some,K3.pathList_plus_map hl,?_,?_,?_⟩
  · ext z
    simp only [List.mem_toFinset,List.mem_map,mem_image]
  · rw [List.head?_map,hx]
    rfl
  rw [List.getLast?_map,hy]
  rfl

theorem core_sub (f : First p n S r) : (run p r).image some ⊆ base p n := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rw [mem_base,on_rise_some]
  exact block_on (by have := f.le; omega) hu

theorem real_end (h : a ∈ insert none ((S ∪ U).image some)) :
    a ∈ insert none (S.image some) ∨ ∃ x ∈ U, a = some x := by
  rcases mem_insert.mp h with rfl | h
  · exact .inl (mem_insert_self ..)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rcases mem_union.mp hx with g | g
  · exact .inl (mem_insert_of_mem (mem_image_of_mem _ g))
  exact .inr ⟨_,g,rfl⟩

theorem old_door (f : First p n S r) (h : a = none ∨ a = some (p r)) :
    a ∈ insert none (S.image some) := by
  rcases h with rfl | rfl
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_image_of_mem _ f.sep)

variable [Fintype V]

theorem old_path (d : Road G w p n R S Y) (f : First p n S r)
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some)
    (ha : a ∈ insert none (S.image some)) (hb : b ∈ insert none (S.image some))
    (h : Six.Route (K3.plus G) A a b) : False := by
  obtain ⟨l,hl,rfl,he⟩ := h
  refine no_outer_path_max d.path (f.pos.trans_le f.le) d.sides.connected d.missed
    d.sides.hit hl cover ?_ he ha hb
  intro v hv h
  rcases mem_union.mp (allow (List.mem_toFinset.mpr h)) with hp | ht
  · exact d.missed v hv (on_rise_some.mp (mem_base.mp hp))
  have hy : v ∈ Y \ (run p r ∪ U) := by simpa using ht
  exact Finset.disjoint_left.mp d.sides.split.1 (mem_sdiff.mp hy).1 hv

theorem from_hit (d : Road G w p n R S Y) (f : First p n S r)
    (hit : Hits G v (moving G p r)) :
    ∃ x y, G.Adj v x ∧ Six.Route (K3.plus G) ((run p r).image some) (some x) (some y) ∧
      G.Adj y (p r) := by
  obtain ⟨x,hx,e⟩ := hit
  obtain ⟨q,hq,rfl⟩ := mem_moving.mp hx
  obtain ⟨dq,_,eq⟩ := d.local_order f hq
  have pos := f.pos
  have le := f.le
  refine ⟨_,q (r-1),e,through ?_,?_⟩
  · rw [← eq]
    exact block_route dq.path.toLine (Nat.zero_le _) (by omega)
  simpa only [Nat.sub_add_cancel pos,hq.last] using dq.path.adj (r-1) (by omega)

theorem extra_old (d : Road G w p n R S Y) (f : First p n S r)
    (u : ExtraRoots p n S Y U r) (hit : Hits G v (moving G p r))
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some)
    (hv : v ∈ U) (hb : b ∈ insert none (S.image some))
    (path : Six.Route (mask G (run p r) (p r)) A (some v) b) : False := by
  have sub := (core_sub f).trans cover
  have inQ := mem_image_of_mem some f.last
  have va : some v ∈ insert none ((S ∪ U).image some) :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ hv))
  have vb : b ∈ insert none ((S ∪ U).image some) :=
    insert_subset_insert none (image_subset_image subset_union_left) hb
  have out := Finset.disjoint_left.mp (u.root_out d f)
  obtain ⟨_,B,C,x,y,pair,left,right,bl,cr,dis,eq⟩ :=
    split_mask (out va) (out vb) ⟨_,inQ,sub inQ⟩ path
  obtain ⟨a,c,e,core,finish⟩ := d.from_hit f hit
  have exit : (K3.plus G).Adj (some c) y := by
    rcases pair with ⟨_,h⟩ | ⟨_,h⟩
    · rw [h]
      exact finish
    rw [h]
    trivial
  have h := (left.back.join core bl e).join right (disjoint_union_left.mpr ⟨dis,cr.symm⟩) exit
  rw [eq sub] at h
  exact d.old_path f cover allow (old_door f (pair.imp And.left And.left)) hb h

theorem Minimal.blocked (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (u : ExtraRoots p n S Y U r)
    (hit : ∀ v ∈ U, Hits G v (moving G p r))
    {A : Finset (Option V)} {a b : Option V}
    (cover : base p n ⊆ A) (allow : A ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some)
    (ha : a ∈ insert none ((S ∪ U).image some)) (hb : b ∈ insert none ((S ∪ U).image some))
    (path : Six.Route (mask G (run p r) (p r)) A a b) : False := by
  have out := Finset.disjoint_left.mp (u.root_out d f)
  rcases real_end ha with aold | ⟨v,hv,rfl⟩ <;> rcases real_end hb with bold | ⟨t,ht,rfl⟩
  · exact d.old_path f cover allow aold bold (unmask_route path)
  · exact d.extra_old f u (hit t ht) cover allow ht aold path.back
  · exact d.extra_old f u (hit v hv) cover allow hv bold path
  have sub := (core_sub f).trans cover
  have inQ := mem_image_of_mem some f.last
  obtain ⟨_,B,C,x,y,pair,left,right,bl,cr,dis,eq⟩ :=
    split_mask (out ha) (out hb) ⟨_,inQ,sub inQ⟩ path
  have sees : ∀ v ∈ U, Hits G v (run p r) := by
    intro v hv
    obtain ⟨x,hx,he⟩ := hit v hv
    exact ⟨x,d.move_inside f hx,he⟩
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have sub' : base p n ⊆ C ∪ (run p r).image some ∪ B := by
      have : C ∪ (run p r).image some ∪ B = A := by rw [← eq sub]; ac_rfl
      rwa [this]
    exact mn.joined d f sub' cr bl dis.symm right.back left (hit v hv) (sees t ht)
  have sub' : base p n ⊆ B ∪ (run p r).image some ∪ C := by rwa [eq sub]
  exact mn.joined d f sub' bl cr dis left right.back (hit t ht) (sees v hv)

end Wow199.Alpha.Road

end

/- ReturnRoute -/
section
/- Cut the exposed route just after the universal vertex. This
   records the direction through the first run, which is needed
   when its other boundary vertex sees a retained class. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross

namespace Wow199.Budget.Layout

theorem next_cut {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {P W Z : Finset V} {j h : Fin b} (l : Layout G P W Z {j}) (ne : j ≠ h) :
    ∃ A B, P ⊆ A ∪ B ∧ A ∪ B ⊆ W ∧ Disjoint A B ∧
      Six.Route G A (l.tip j) (l.stop (h-1) 0) ∧
      Six.Route G B (l.tip h) (l.stop (j-1) 0) := by
  let u : Layout G P W Z {j,h} :=
    ⟨l.d,l.atom,l.start,l.stop,l.route,l.sep,l.full,l.sub,l.edge,
      fun i hi => l.join i (fun hit => hi (mem_insert.mpr (.inl (mem_singleton.mp hit)))),
      l.ends,l.blocked⟩
  exact u.two_routes ne

end Wow199.Budget.Layout

namespace Wow199.Alpha.Road
open Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {w s v : V} {x z : Option V} {Q : Finset V} {A B : Finset (Option V)}

/-- In the first piece of this cut the run is traversed into none. -/
theorem into_none (sub : Q.image some ⊆ A) (ne : Q.Nonempty) (hv : v ∉ Q)
    (h : Six.Route (mask G Q s) A (some v) none) :
    ∃ L H, Disjoint L (Q.image some) ∧ Disjoint H (Q.image some) ∧ Disjoint L H ∧
      Six.Route (K3.plus G) L (some v) (some s) ∧ Six.Route (K3.plus G) H none none ∧
      L ∪ Q.image some ∪ H = A := by
  obtain ⟨a,ha⟩ := ne
  have hm := mem_image_of_mem some ha
  obtain ⟨_,L,H,e,f,pair,left,right,ld,hd,lh,eq⟩ :=
    split_mask (by simpa using hv) (by simp) ⟨_,hm,sub hm⟩ h
  obtain ⟨he,hf⟩ := pair.resolve_left (by
    rintro ⟨rfl,_⟩
    exact Finset.disjoint_left.mp lh left.last right.last)
  subst e
  subst f
  exact ⟨L,H,ld,hd,lh,left,right,eq sub⟩


end Wow199.Alpha.Road


namespace Wow199.Alpha.Road
open Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {w s v : V} {x z : Option V} {Q : Finset V} {A B : Finset (Option V)}

theorem out_of_none (dis : Disjoint A B) (ha : (none : Option V) ∈ A)
    (hx : x ∉ Q.image some) (hz : z ∉ Q.image some)
    (h : Six.Route (mask G Q s) B x z) : Disjoint B (Q.image some) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hq
  obtain ⟨p,n,hp,rfl,rfl,mem⟩ := index_route h
  obtain ⟨t,ht,rfl⟩ := (mem v).mpr hv
  obtain ⟨i,j,ij,jn,pair,_⟩ := mask_interval hp hx hz ⟨t,ht,hq⟩
  apply Finset.disjoint_left.mp dis ha
  apply (mem none).mp
  rcases pair with g | g
  · exact ⟨i,ij.le.trans jn,g.1⟩
  exact ⟨j,jn,g.2⟩

theorem append_tail (dis : Disjoint A B) (hv : v ∉ Q)
    (hx : x ∉ Q.image some) (hz : z ∉ Q.image some)
    (h : Six.Route (mask G Q s) A (some v) none) (g : Six.Route (mask G Q s) B x z)
    (ne : Q.Nonempty) (sub : Q.image some ⊆ A ∪ B) (e : (K3.plus G).Adj none x) :
    ∃ L H, Disjoint L (Q.image some) ∧ Disjoint H (Q.image some) ∧ Disjoint L H ∧
      Six.Route (K3.plus G) L (some v) (some s) ∧ Six.Route (K3.plus G) H none z ∧
      L ∪ Q.image some ∪ H = A ∪ B := by
  have off := out_of_none dis h.last hx hz g
  have qt : Q.image some ⊆ A := fun _ hq =>
    (mem_union.mp (sub hq)).resolve_right (Finset.disjoint_right.mp off hq)
  obtain ⟨L,K,ld,kd,lk,l,r,eq⟩ := into_none qt ne hv h
  have sep : Disjoint (L ∪ Q.image some ∪ K) B := eq.symm ▸ dis
  obtain ⟨lg,kg⟩ := disjoint_union_left.mp sep
  exact ⟨L,K ∪ B,ld,disjoint_union_left.mpr ⟨kd,off⟩,
    disjoint_union_right.mpr ⟨lk,(disjoint_union_left.mp lg).1⟩,l,
    r.join (unmask_route g) kg e,by rw [← union_assoc,eq]⟩

variable {n r b : ℕ} [NeZero b] {j h : Fin b} {p : ℕ → V} {U Y S R : Finset V}

theorem returning
    (l : Loom (mask G Q s) A B b)
    (q : Layout (mask G Q s) l.P (l.P ∪ A) l.seps {j})
    (stop : ∀ i, q.stop i 0 = l.exit i) (tip : q.tip j = some v)
    (others : ∀ i, i ≠ j → q.tip i = l.first i) (he : l.exit (h-1) = none)
    (ne : Q.Nonempty) (sub : Q.image some ⊆ l.P) (hv : v ∉ Q)
    (active : Disjoint A (Q.image some)) (doors : ∀ i, l.exit i ∉ Q.image some) :
    ∃ L H, Disjoint L (Q.image some) ∧ Disjoint H (Q.image some) ∧ Disjoint L H ∧
      Six.Route (K3.plus G) L (some v) (some s) ∧
      Six.Route (K3.plus G) H none (l.exit (j-1)) ∧
      l.P ⊆ L ∪ Q.image some ∪ H ∧ L ∪ Q.image some ∪ H ⊆ l.P ∪ A := by
  by_cases eq : j = h
  · subst h
    obtain ⟨P,hp,up,path⟩ := q.one_route
    rw [tip,stop,he] at path
    obtain ⟨L,H,ld,hd,lh,l',h',e⟩ := into_none (sub.trans hp) ne hv path
    rw [he]
    exact ⟨L,H,ld,hd,lh,l',h',by rwa [e],by rwa [e]⟩
  obtain ⟨P,T,hp,up,dis,left,right⟩ := q.next_cut eq
  rw [tip,stop,he] at left
  rw [others h (Ne.symm eq),stop] at right
  have inA : l.first h ∈ A := l.inward h _ (l.pos h) le_rfl
  have edge : (K3.plus G).Adj none (l.first h) := by
    have step := l.enter (h-1)
    rw [sub_add_cancel,he] at step
    exact step.1
  obtain ⟨L,H,ld,hd,lh,l',h',e⟩ :=
    append_tail dis hv (Finset.disjoint_left.mp active inA) (doors _) left right ne
      (sub.trans hp) edge
  exact ⟨L,H,ld,hd,lh,l',h',by rwa [e],by rwa [e]⟩

end Wow199.Alpha.Road


namespace Wow199.Alpha.Road
open Budget
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w v : V} {p : ℕ → V} {n r b : ℕ} [NeZero b] {R S Y U : Finset V}
  {L H : Finset (Option V)} {z : Option V}

theorem Minimal.no_route_hit (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (hit : ∀ t ∈ U, Hits G t (moving G p r))
    (hz : z ∈ insert none ((S ∪ U).image some))
    (ld : Disjoint L ((run p r).image some)) (hd : Disjoint H ((run p r).image some))
    (lh : Disjoint L H)
    (left : Six.Route (K3.plus G) L (some v) (some (p r)))
    (right : Six.Route (K3.plus G) H none z)
    (cover : base p n ⊆ L ∪ (run p r).image some ∪ H)
    (allow : L ∪ (run p r).image some ∪ H ⊆ base p n ∪ (Y \ (run p r ∪ U)).image some) :
    ¬Hits G v (loose G p r) := by
  rintro ⟨x,hx,e⟩
  rcases real_end hz with old | ⟨t,ht,rfl⟩
  · obtain ⟨y,route⟩ := mem_loose.mp hx
    have mid := left.back.join (through route) ld e
    have path := mid.join right (disjoint_union_left.mpr ⟨lh,hd.symm⟩) (by trivial)
    exact d.old_path f cover allow (mem_insert_of_mem (mem_image_of_mem _ f.sep)) old path
  exact mn.joined d f cover ld hd lh left right.back (hit t ht) ⟨_,loose_sub hx,e⟩

theorem Minimal.clear_tips (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (u : ExtraRoots p n S Y U r)
    (hit : ∀ t ∈ U, Hits G t (moving G p r))
    (l : Loom (mask G (run p r) (p r)) ((Y \ (run p r ∪ U)).image some)
      ((S ∪ U).image some) b)
    (lp : l.P = base p n) (ex : ∀ i, l.exit i ∈ insert none ((S ∪ U).image some))
    {h : Fin b} (he : l.exit (h-1) = none) {m : Fin b → ℕ} (ready : Ready l m)
    {j : Fin b} (hv : some v ∈ l.top m j) : ¬Hits G v (loose G p r) := by
  have inW := ready.classes.1 j hv
  have inside : v ∈ Y \ (run p r ∪ U) := by simpa using inW
  have out : v ∉ run p r := fun hv => (mem_sdiff.mp inside).2 (mem_union_left _ hv)
  have split : Disjoint ((Y \ (run p r ∪ U)).image some) ((run p r).image some) := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp hy).2 (mem_union_left _ (by simpa using hq))
  obtain ⟨shift,_⟩ := ready.expose hv
  obtain ⟨q,stop,tip,others⟩ := shift.solo_tips ready.valid ready.apart
  obtain ⟨L,H,ld,hd,lh,left,right,cover,allow⟩ :=
    returning l q stop tip others he ⟨_,f.last⟩ (by rw [lp]; exact core_sub f) out split
      (fun i => Finset.disjoint_left.mp (u.root_out d f) (ex i))
  rw [lp] at cover allow
  exact mn.no_route_hit d f hit (ex _) ld hd lh left right cover allow

theorem loose_all (d : Road G w p n R S Y) (f : First p n S r)
    (cl : K3.Clique G (run p r)) : loose G p r = run p r := by
  apply Subset.antisymm loose_sub
  intro x hx
  by_cases eq : x = p 0
  · rw [eq]
    exact d.move_loose f (LeftReach.first .base)
  exact mem_loose.mpr ⟨_,clique_ends cl hx (f.mem f.pos) eq⟩

end Wow199.Alpha.Road

end

/- ReversePay -/
section
/- A shortest crossing has a separate supply of independent points
   from its first run and from the remaining active region. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road
open Budget
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w v : V} {p : ℕ → V} {n r b k : ℕ} {R S Y U : Finset V}

theorem Minimal.pay_loose (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (u : ExtraRoots p n S Y U r)
    (hit : ∀ t ∈ U, Hits G t (moving G p r))
    (hb : 2 ≤ (S ∪ U).card)
    (tight : ∀ J ⊆ Y \ (run p r ∪ U), Stable G J → J.card ≤ (S ∪ U).card) :
    ∃ book : Ledger (mask G (run p r) (p r))
        ((Y \ (run p r ∪ U)).image some) ((S ∪ U).image some) (S ∪ U).card,
      ∀ i, ∀ x ∈ loose G p r, ¬Hits (K3.plus G) (some x) (book.C i) := by
  have : NeZero (S ∪ U).card := ⟨by omega⟩
  obtain ⟨l,lp,ex,h,he⟩ := u.reverse_loom d f hb rfl
    (fun cover allow a b path => mn.blocked d f u hit cover allow a b path)
  have paid : l.tight := by
    intro J hJ hi
    have apart {v : Option V} (hv : v ∈ J) : v ∉ (run p r).image some := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hJ hv)
      intro h
      exact (mem_sdiff.mp hx).2 (mem_union_left _ (by simpa using h))
    apply lift_indep tight J hJ
    intro v hv z hz e
    exact hi v hv z hz (mask_out (apart hv) (apart hz) e)
  obtain ⟨m,ready,minimal⟩ := l.best paid
  obtain ⟨rib,rf,rB⟩ := ready.ribbon_labeled minimal
  obtain ⟨book,bf,sub⟩ := rib.ledger_labeled
  rw [rB] at sub
  refine ⟨book,?_⟩
  rintro i x hx ⟨v,hv,e⟩
  obtain ⟨v,hv',rfl⟩ := mem_image.mp (book.classes.1 i hv)
  exact mn.clear_tips d f u hit l lp ex he ready (sub i hv) ⟨x,hx,(show G.Adj x v from e).symm⟩

theorem Minimal.pay_all (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (wide : k ≤ S.card) (cl : loose G p r = run p r)
    (tight : ∀ J ⊆ Y \ (run p r ∪ advance G p n Y r), Stable G J →
      J.card ≤ (S ∪ advance G p n Y r).card) :
    loadAt G (S ∪ advance G p n Y r) (moving G p r) ≤ (advance G p n Y r).card := by
  let U := advance G p n Y r
  have u := mn.promote d f
  have hb : 2 ≤ (S ∪ U).card :=
    (show 2 ≤ S.card by omega).trans (card_le_card subset_union_left)
  have : NeZero (S ∪ U).card := ⟨by omega⟩
  obtain ⟨l,clear⟩ := mn.pay_loose d f u (fun _ h => advance_hit h) hb tight
  rw [cl] at clear
  exact u.reverse_cost d f rfl hs ht l clear (d.advance_apart f)

end Wow199.Alpha.Road
namespace Wow199.Alpha.Road
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y U : Finset V}

theorem reach_load (d : Road G w p n R S Y) (f : First p n S r)
    (hs : CutBound G k) (ap : Apart G (moving G p r) (Y \ (run p r ∪ U))) :
    k ≤ K3.independenceNumber G (moving G p r) + loadAt G (S ∪ U) (moving G p r) := by
  obtain ⟨q,t,h⟩ := ShortHead.choose (ShortHead.line_part d.path.toLine f.le) f.pos
  obtain ⟨u,hu⟩ := d.sides.exterior
  let K := piecesAt G (moving G p r) (S ∪ U)
  have sub := h.sub_D.trans (d.move_inside f)
  have incl := sub.trans (d.part_sub f)
  have out : u ∉ h.D := fun h => Finset.disjoint_left.mp d.sides.split.1 (incl h) hu
  have cut : IsSeparator G (fringe G h.D) := by
    apply closed_cut h.first_D out (fun a => (mem_fringe.mp a).1 h.first_D)
    · intro a
      obtain ⟨_,v,hv,e⟩ := mem_fringe.mp a
      exact d.sides.split.2 _ (incl hv) u hu e
    intro v hv y e
    by_cases hy : y ∈ h.D
    · exact .inl hy
    exact .inr (mem_fringe.mpr ⟨hy,_,hv,e⟩)
  have bound : fringe G h.D ⊆ h.M ∪ K := by
    intro y hy
    obtain ⟨ny,x,hx,e⟩ := mem_fringe.mp hy
    by_cases hit : y ∈ S ∪ U
    · exact mem_union_right _ (mem_piecesAt.mpr ⟨hit,_,h.sub_D hx,e.symm⟩)
    have yY : y ∈ Y := (d.sides.cover y).resolve_right (fun h =>
      h.elim (fun s => hit (mem_union_left _ s)) (fun a => d.sides.split.2 _ (incl hx) _ a e))
    have here : y ∈ run p r := by
      by_contra no
      exact ap.2 _ (h.sub_D hx) y (mem_sdiff.mpr ⟨yY,fun g => (mem_union.mp g).elim no
        (fun z => hit (mem_union_right _ z))⟩) e
    obtain ⟨i,hi,rfl⟩ := f.index here
    exact mem_union_left _ (h.mem_M.mpr ⟨ny,⟨_,hi.le,rfl⟩,_,hx,e.symm⟩)
  exact (hs _ cut).trans ((card_le_card bound).trans ((card_union_le ..).trans
    (Nat.add_le_add h.independent (contact_load ..))))

theorem Minimal.unique_next (mn : Minimal G w p n R S Y r) (d : Road G w p n R S Y)
    (f : First p n S r) (h : Contact G p n Y r j (p 0))
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) (wide : k ≤ S.card)
    (ha : ∀ J ⊆ Y, Stable G J → J.card ≤ S.card+3) :
    (advance G p n Y r) = {p j} := by
  obtain ⟨lo,hi,cl⟩ := mn.tight d f h ha
  have pos : j ∈ chances G p n Y r :=
    mem_chances.mpr ⟨h.later,h.le,h.mem,_,LeftReach.first .base,h.edge.symm⟩
  have ne : (chances G p n Y r).card ≠ 2 := by
    intro eq
    have count := d.advance_size (r := r)
    have u := mn.promote d f
    have cap : K3.independenceNumber G Y ≤ S.card + 3 := by
      obtain ⟨A,hA,st,size⟩ := maximum_stable G Y
      rw [← size]
      exact ha A hA st
    have one : K3.independenceNumber G (moving G p r) = 1 := by
      have live : ({p 0} : Finset V) ⊆ moving G p r :=
        singleton_subset_iff.mpr (LeftReach.first .base)
      have stable : Stable G {p 0} := fun _ a _ b e =>
        e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
      have upper := K3.clique_independence_le_one (G := G) (H := moving G p r)
        (fun _ a _ b => cl eq _ (d.move_inside f a) _ (d.move_inside f b))
      have lower := stable_le_independence live stable
      rw [card_singleton] at lower
      omega
    have paid := mn.pay_all d f hk hs ht wide (d.loose_all f (cl eq)) (by
      intro J hJ st
      have atMost := d.advance_surplus f hJ st
      rw [card_union_of_disjoint (u.disjoint d)]
      omega)
    have need := d.reach_load f hs (d.advance_apart f)
    omega
  have only := card_eq_one.mp (show (chances G p n Y r).card = 1 by omega)
  obtain ⟨i,eq⟩ := only
  have ij : j = i := mem_singleton.mp (eq ▸ pos)
  rw [advance,eq,image_singleton,ij]

end Wow199.Alpha.Road


namespace Wow199.Alpha.Road
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : V} {p : ℕ → V} {n r j k : ℕ} {R S Y U : Finset V}

/-- Either the number of contacts is almost k, or each such contact
    buys a further independent point in addition to the first two. -/
theorem Minimal.many_or_gain (mn : Minimal G w p n R S Y r)
    (d : Road G w p n R S Y) (f : First p n S r)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) (wide : k ≤ S.card) :
    k ≤ (advance G p n Y r).card + 1 ∨
      ∃ B ⊆ Y, Stable G B ∧ S.card + (advance G p n Y r).card + 2 ≤ B.card := by
  classical
  by_cases cl : K3.Clique G (run p r)
  · by_cases tight : ∀ J ⊆ Y \ (run p r ∪ advance G p n Y r), Stable G J →
        J.card ≤ (S ∪ advance G p n Y r).card
    · have paid := mn.pay_all d f hk hs ht wide (d.loose_all f cl) tight
      have need := d.reach_load f hs (d.advance_apart f)
      have upper := K3.clique_independence_le_one (G := G) (H := moving G p r)
        (fun _ a _ b => cl _ (d.move_inside f a) _ (d.move_inside f b))
      exact .inl (by omega)
    push Not at tight
    obtain ⟨A,sub,hi,lt⟩ := tight
    rw [card_union_of_disjoint ((mn.promote d f).disjoint d)] at lt
    have lower := d.advance_surplus f sub hi
    have live : ({p 0} : Finset V) ⊆ moving G p r :=
      singleton_subset_iff.mpr (LeftReach.first .base)
    have stable : Stable G {p 0} := fun _ a _ b e =>
      e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
    have one := stable_le_independence live stable
    rw [card_singleton] at one
    obtain ⟨B,hb,st,sz⟩ := maximum_stable G Y
    exact .inr ⟨B,hb,st,by omega⟩
  obtain ⟨A,hA,hi,h⟩ := d.loose_card_pair f cl
  obtain ⟨B,hb,st,sz⟩ := mn.extend d f hA hi
  exact .inr ⟨B,hb,st,by rw [d.advance_size]; omega⟩

end Wow199.Alpha.Road

end
