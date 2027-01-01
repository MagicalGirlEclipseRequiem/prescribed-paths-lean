import PrescribedPaths.Beyond
import PrescribedPaths.Length
import PrescribedPaths.Thin
import PrescribedPaths.GateGain
import PrescribedPaths.K3.Forest
import PrescribedPaths.Narrow

/- LoopBase -/
section
/- Add a universal vertex to close a longest line through w. Opening any
   larger cycle there would give a longer line through w. In particular,
   no covering path avoiding R can have both ends adjacent to R. -/

open Wow190 SimpleGraph Finset

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p : ℕ → V} {n : ℕ} {w : V}
  {R S : Finset V} {l : List (Option V)} {x y : Option V}

def lineList (p : ℕ → V) (n : ℕ) : List V := List.ofFn fun i : Fin (n+1) => p i.val

def loopList (p : ℕ → V) (n : ℕ) : List (Option V) := none :: (lineList p n).map some

theorem mem_lineList {v : V} : v ∈ lineList p n ↔ On p n v := by
  rw [lineList,List.mem_ofFn]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,e⟩
  rintro ⟨i,hi,e⟩
  exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,e⟩

theorem lineList_ends (p : ℕ → V) (n : ℕ) :
    K3.Ends (lineList p n) (p 0) (p n) := by
  have h : lineList p n ≠ [] := by simp [lineList]
  unfold lineList at h ⊢
  constructor
  · rw [List.head?_eq_some_head h,List.head_ofFn]
  rw [List.getLast?_eq_some_getLast h,List.getLast_ofFn]
  simp

theorem lineList_path (hp : Line G p n) : K3.PathList G (lineList p n) := by
  refine ⟨by simp [lineList],hp.simple,?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [lineList,List.length_ofFn] at hi
  simp only [lineList,List.getElem_ofFn]
  exact hp.adj i (by omega)

variable [DecidableEq V]

theorem mem_loopList_some {v : V} : some v ∈ loopList p n ↔ v ∈ block p 0 n := by
  have h : some v ∈ loopList p n ↔ v ∈ lineList p n := by
    simp only [loopList,List.mem_cons,List.mem_map,Option.some.injEq]
    simp
  rw [h,mem_lineList]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact block_mem (Nat.zero_le i) hi
  exact block_on le_rfl

theorem loopList_vertices (p : ℕ → V) (n : ℕ) :
    (loopList p n).toFinset = insert none ((block p 0 n).image some) := by
  ext v
  cases v with
  | none => simp [loopList]
  | some v => simp [mem_loopList_some]

variable [Fintype V]

theorem loopList_cycle (hp : Line G p n) (hn : 0 < n) :
    K3.CycleList (K3.plus G) (loopList p n) := by
  apply K3.close_path_through_none (lineList_path hp)
  simp only [lineList,List.length_ofFn]
  omega

theorem loop_card (hp : Line G p n) (hn : 0 < n) :
    (insert none ((block p 0 n).image some)).card = n + 2 := by
  rw [← loopList_vertices,List.toFinset_card_of_nodup (loopList_cycle hp hn).2.1.2.1]
  simp [loopList,lineList]

/-- Delete the new vertex after rotating the cycle to put it first. -/
theorem open_loop (hl : K3.CycleList (K3.plus G) l) (hz : none ∈ l) :
    ∃ q : List V, K3.PathList G q ∧ (none :: q.map some).Perm l := by
  obtain ⟨r,hr,he,perm⟩ := K3.cycleList_path_from hl hz
  cases r with
  | nil => simp at he
  | cons v r =>
    have hv : v = none := Option.some.inj he
    subst v
    have hn := (List.nodup_cons.mp hr.2.1).1
    have hne : r ≠ [] := by
      intro e
      have hlen := perm.length_eq
      have := hl.1
      rw [e,List.length_cons,List.length_nil] at hlen
      omega
    obtain ⟨q,rfl⟩ := K3.CoverProof.list_eq_map_some r hn
    exact ⟨q,K3.CoverProof.pathList_of_map_some G q ⟨hne,hr.2.1.tail,hr.2.2.tail⟩,perm⟩

/-- Every cycle in the extension that covers the original cycle has
    exactly the original vertex set. The opening still visits w. -/
theorem loop_cycle_maximal_max (hp : MaxLine G w p n) (hl : K3.CycleList (K3.plus G) l)
    (hc : insert none ((block p 0 n).image some) ⊆ l.toFinset) :
    l.toFinset = insert none ((block p 0 n).image some) := by
  obtain ⟨q,hq,perm⟩ := open_loop hl (List.mem_toFinset.mp (hc (mem_insert_self _ _)))
  obtain ⟨f,m,hf,hmem⟩ := line_of_list hq
  have cover : block p 0 n ⊆ block f 0 m := by
    intro v hv
    have h : some v ∈ l :=
      List.mem_toFinset.mp (hc (mem_insert_of_mem (mem_image_of_mem some hv)))
    have hqv : v ∈ q := by simpa using perm.mem_iff.mpr h
    obtain ⟨i,hi,eq⟩ := (hmem v).mpr hqv
    exact eq ▸ block_mem (Nat.zero_le i) hi
  have hle : m ≤ n := by
    apply hp.limit hf
    rintro _ ⟨i,hi,rfl⟩
    exact block_on le_rfl (cover (block_mem (Nat.zero_le _) hi))
  have size {a : ℕ → V} {b : ℕ} (ha : Line G a b) :
      (block a 0 b).card = b + 1 := by
    have h : Set.InjOn a (↑(Icc 0 b) : Set ℕ) :=
      fun _ hi _ hj => ha.inj (mem_Icc.mp hi).2 (mem_Icc.mp hj).2
    rw [block,card_image_of_injOn h,Nat.card_Icc]
    omega
  have he := eq_of_subset_of_card_le cover (by rw [size hf,size hp.toLine]; omega)
  refine Subset.antisymm ?_ hc
  intro v hv
  have h := perm.mem_iff.mpr (List.mem_toFinset.mp hv)
  rcases List.mem_cons.mp h with rfl | h
  · exact mem_insert_self _ _
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,eq⟩ := (hmem u).mpr hu
  rw [he]
  exact mem_insert_of_mem (mem_image_of_mem some (eq ▸ block_mem (Nat.zero_le i) hi))

theorem loop_cycle_maximal (hp : Long G w p n) (hl : K3.CycleList (K3.plus G) l)
    (hc : insert none ((block p 0 n).image some) ⊆ l.toFinset) :
    l.toFinset = insert none ((block p 0 n).image some) :=
  loop_cycle_maximal_max (MaxLine.ofLong hp) hl hc

omit [Fintype V] in
private theorem loop_end_hits (hr : (G.induce (R : Set V)).Connected)
    (hit : ∀ s ∈ S, Hits G s R) (hx : x ∈ insert none (S.image some)) :
    ∃ a ∈ R, (K3.plus G).Adj x (some a) := by
  rcases mem_insert.mp hx with rfl | hx
  · obtain ⟨a⟩ := hr.nonempty
    exact ⟨a.val,a.property,trivial⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  exact hit s hs

omit [Fintype V] in
/-- Close a path through an exterior component. The contacts may coincide,
    in which case the exterior line is just one vertex. -/
theorem outer_path_cycle (hr : (G.induce (R : Set V)).Connected)
    (hit : ∀ s ∈ S, Hits G s R)
    (hl : K3.PathList (K3.plus G) l) (hlen : 2 ≤ l.length)
    (hd : ∀ v ∈ R, some v ∉ l) (he : K3.Ends l x y)
    (hx : x ∈ insert none (S.image some)) (hy : y ∈ insert none (S.image some)) :
    ∃ q, K3.CycleList (K3.plus G) q ∧ l.toFinset ⊆ q.toFinset ∧
      ∃ a ∈ R, some a ∈ q := by
  obtain ⟨a,ha,ea⟩ := loop_end_hits hr hit hy
  obtain ⟨b,hb,eb⟩ := loop_end_hits hr hit hx
  obtain ⟨f,m,hf,hm,h0,hlast⟩ := exterior_line hr ha hb
  let r := (lineList f m).map some
  have hr' : K3.PathList (K3.plus G) r := K3.pathList_plus_map (lineList_path hf)
  have head : r.head? = some (some a) := by
    unfold r
    rw [List.head?_map,(lineList_ends f m).1,h0]
    rfl
  have last : r.getLast? = some (some b) := by
    unfold r
    rw [List.getLast?_map,(lineList_ends f m).2,hlast]
    rfl
  have dis : Disjoint l.toFinset r.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz')
    obtain ⟨i,hi,rfl⟩ := mem_lineList.mp hu
    exact hd _ (hm i hi) (List.mem_toFinset.mp hz)
  have hp := K3.pathList_append hl hr' dis he.2 head ea
  have endp : K3.Ends (l ++ r) x (some b) := by
    constructor
    · rw [List.head?_append,he.1]
      rfl
    rw [List.getLast?_append,last]
    rfl
  refine ⟨l ++ r,⟨?_,hp,?_⟩,?_,a,ha,?_⟩
  · have := List.length_pos_of_ne_nil hr'.1
    rw [List.length_append]
    omega
  · intro u v huv
    have eu := Option.some.inj (huv.1.symm.trans endp.1)
    have ev := Option.some.inj (huv.2.symm.trans endp.2)
    rw [eu,ev]
    exact eb.symm
  · rw [List.toFinset_append]
    exact subset_union_left
  exact List.mem_append_right _ (List.mem_of_mem_head? head)

theorem no_outer_path_max (hp : MaxLine G w p n) (hn : 0 < n)
    (hr : (G.induce (R : Set V)).Connected) (hm : ∀ v ∈ R, ¬ On p n v)
    (hit : ∀ s ∈ S, Hits G s R) {l : List (Option V)}
    (hl : K3.PathList (K3.plus G) l)
    (hc : insert none ((block p 0 n).image some) ⊆ l.toFinset)
    (hd : ∀ v ∈ R, some v ∉ l) {x y : Option V} (he : K3.Ends l x y)
    (hx : x ∈ insert none (S.image some)) (hy : y ∈ insert none (S.image some)) : False := by
  have hlen := card_le_card hc
  rw [loop_card hp.toLine hn,List.toFinset_card_of_nodup hl.2.1] at hlen
  obtain ⟨q,hq,hsub,a,ha,ham⟩ := outer_path_cycle hr hit hl (by omega) hd he hx hy
  have hv := List.mem_toFinset.mpr ham
  rw [loop_cycle_maximal_max hp hq (hc.trans hsub),← loopList_vertices,List.mem_toFinset,
    mem_loopList_some] at hv
  exact hm a ha (block_on le_rfl hv)

theorem no_outer_path (hp : Long G w p n) (hn : 0 < n)
    (hr : (G.induce (R : Set V)).Connected) (hm : ∀ v ∈ R, ¬ On p n v)
    (hit : ∀ s ∈ S, Hits G s R) {l : List (Option V)}
    (hl : K3.PathList (K3.plus G) l)
    (hc : insert none ((block p 0 n).image some) ⊆ l.toFinset)
    (hd : ∀ v ∈ R, some v ∉ l) {x y : Option V} (he : K3.Ends l x y)
    (hx : x ∈ insert none (S.image some)) (hy : y ∈ insert none (S.image some)) : False :=
  no_outer_path_max (MaxLine.ofLong hp) hn hr hm hit hl hc hd he hx hy

end Wow199

end

/- LoopModel -/
section
/- The universal vertex occupies position zero. The line p occupies
   positions one through n+1 in the same order. -/
open Wow190 SimpleGraph Finset

namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p : ℕ → V} {n k : ℕ} {x w u : V}
  {R S Y I H T : Finset V}

def rise (p : ℕ → V) : ℕ → Option V
  | 0 => none
  | i+1 => some (p i)

theorem rise_circuit (hp : Line G p n) :
    Circuit (K3.plus G) (rise p) (n+1) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hi hj he
    cases i <;> cases j
    · rfl
    · contradiction
    · contradiction
    exact congrArg Nat.succ
      (hp.inj (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (Option.some.inj he))
  · intro i hi
    cases i with
    | zero => trivial
    | succ i => exact hp.adj i (Nat.lt_of_succ_lt_succ hi)
  trivial

theorem on_rise_some : On (rise p) (n+1) (some x) ↔ On p n x := by
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,Nat.le_of_succ_le_succ hi,Option.some.inj he⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i+1,Nat.succ_le_succ hi,rfl⟩

variable [DecidableEq V]

theorem on_rise_iff {z : Option V} :
    On (rise p) (n+1) z ↔ z ∈ insert none ((block p 0 n).image some) := by
  cases z with
  | none => exact ⟨fun _ => mem_insert_self _ _,fun _ => ⟨0,Nat.zero_le _,rfl⟩⟩
  | some v =>
    rw [on_rise_some]
    have h : v ∈ block p 0 n ↔ On p n v := by
      refine ⟨block_on le_rfl,?_⟩
      rintro ⟨i,hi,rfl⟩
      exact block_mem (Nat.zero_le _) hi
    simp [h]

theorem rise_after_iff :
    (∃ s ∈ insert none (S.image some), Arc (rise p) (n+1) s (some x)) ↔
      x ∈ Plus p n S := by
  rw [Plus,mem_insert,ahead]
  constructor
  · rintro ⟨s,hs,h⟩
    rcases h with ⟨i,hi,rfl,he⟩ | ⟨_,he⟩
    · cases i with
      | zero => exact .inl (Option.some.inj he).symm
      | succ i =>
        have hS : p i ∈ S := by simpa [rise] using hs
        exact .inr ⟨i,Nat.lt_of_succ_lt_succ hi,hS,Option.some.inj he⟩
    contradiction
  rintro (rfl | ⟨i,hi,hs,rfl⟩)
  · exact ⟨none,mem_insert_self _ _,.inl ⟨0,Nat.zero_lt_succ _,rfl,rfl⟩⟩
  exact ⟨some (p i),mem_insert_of_mem (mem_image_of_mem _ hs),
    .inl ⟨i+1,Nat.succ_lt_succ hi,rfl,rfl⟩⟩

theorem rise_before_iff :
    (∃ s ∈ insert none (S.image some), Arc (rise p) (n+1) (some x) s) ↔
      x ∈ Minus p n S := by
  rw [minus]
  constructor
  · rintro ⟨s,hs,h⟩
    rcases h with ⟨i,hi,he,rfl⟩ | ⟨he,_⟩
    · cases i with
      | zero => contradiction
      | succ i =>
        have hS : p (i+1) ∈ S := by simpa [rise] using hs
        exact .inr ⟨i,Nat.lt_of_succ_lt_succ hi,hS,Option.some.inj he⟩
    exact .inl (Option.some.inj he).symm
  rintro (rfl | ⟨i,hi,hs,rfl⟩)
  · exact ⟨none,mem_insert_self _ _,.inr ⟨rfl,rfl⟩⟩
  exact ⟨some (p (i+1)),mem_insert_of_mem (mem_image_of_mem _ hs),
    .inl ⟨i+1,Nat.succ_lt_succ hi,rfl,rfl⟩⟩

theorem openers_rise (p : ℕ → V) (n : ℕ) (S T : Finset V) :
    openers (rise p) (n+1) (insert none (S.image some)) (T.image some) =
      (Plus p n S ∩ T).image some := by
  ext v
  cases v with
  | none => simp [mem_openers]
  | some v =>
    rw [mem_openers,rise_after_iff]
    simp [and_comm]

theorem closers_rise (p : ℕ → V) (n : ℕ) (S T : Finset V) :
    openers (rev (rise p) (n+1)) (n+1) (insert none (S.image some)) (T.image some) =
      (Minus p n S ∩ T).image some := by
  ext v
  cases v with
  | none => simp [mem_closers]
  | some v =>
    rw [mem_closers,rise_before_iff]
    simp [and_comm]

theorem Configuration.openers_eq (d : Configuration G p n k u R S Y I H) (T : Finset V) :
    openers (rise p) (n+1) (insert none (S.image some)) (T.image some) =
      (I ∩ T).image some := by
  rw [openers_rise,d.indices]

theorem Configuration.openers_card (d : Configuration G p n k u R S Y I H) (T : Finset V) :
    (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card =
      (I ∩ T).card := by
  rw [d.openers_eq,card_image_of_injective _ (Option.some_injective V)]

variable [Fintype V]

/-- A path through the original circuit can use additional vertices of
    T without entering R. Its ends cannot both belong to the enlarged S. -/
theorem Configuration.gate (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hT : Piece G Y T) :
    Gate (K3.plus G) (rise p) (n+1) (insert none (S.image some)) (T.image some) := by
  refine ⟨rise_circuit hp.toLine,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact Finset.disjoint_left.mp d.left (hT.sub ha) (by simpa using h)
  · intro v hv b _ e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    cases b with
    | none => exact .inr (mem_insert_self _ _)
    | some b =>
      rcases d.cover b with hy | hs | hr
      · exact .inl (mem_image_of_mem _ (hT.closed a ha b hy e))
      · exact .inr (mem_insert_of_mem (mem_image_of_mem _ hs))
      exact (d.split.2 _ (hT.sub ha) _ hr e).elim
  intro q m hq cover allowed h0 hm
  refine no_outer_path hp hn d.connected d.missed d.hit (lineList_path hq)
    ?_ ?_ (lineList_ends q m) h0 hm
  · intro v hv
    exact List.mem_toFinset.mpr (mem_lineList.mpr (cover v (on_rise_iff.mpr hv)))
  intro v hv h
  rcases allowed _ (mem_lineList.mp h) with ho | ht
  · exact d.missed v hv (on_rise_some.mp ho)
  have hvT : v ∈ T := by simpa using ht
  exact Finset.disjoint_left.mp d.split.1 (hT.sub hvT) hv

end Wow199

end

/- Collar -/
section
/- Relate the two attachment conventions. This lets us apply Torcivia's
   value-two classification from K3.Forest to a piece of the path complement. -/

open SimpleGraph Finset WowRadius84
open scoped Classical

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {H M N E K L I : Finset V} {x y z : V}

theorem pieces_eq_components (G : SimpleGraph V) (H : Finset V) :
    pieces G H = K3.components G H := by
  ext K
  rw [mem_pieces,K3.components,mem_filter]
  constructor
  · exact fun h => ⟨mem_univ _,h.sub,h.connected,h.closed⟩
  · exact fun h => ⟨h.2.1,h.2.2.1,h.2.2.2⟩

private theorem forest_of_plant (hx : x ∉ H) (he : E ⊆ H)
    (ht : K3.TreeOn G (insert x E)) : K3.RootedForest G (K3.mask G H x) E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hn : E.Nonempty
    · have hxE : x ∉ E := fun h => hx (he h)
      have hs : 1 < (insert x E).card := by
        rw [card_insert_of_notMem hxE]
        exact Nat.succ_lt_succ (card_pos.mpr hn)
      obtain ⟨v,hv,hvx,a,ha,e,uniq⟩ := K3.tree_leaf_ne ht hs x
      have hvE := (mem_insert.mp hv).resolve_left hvx
      have hdel := K3.tree_erase_leaf ht hv ha e uniq
      rw [erase_insert_of_ne hvx.symm] at hdel
      have hf := ih (E.erase v) (erase_ssubset hvE) ((erase_subset _ _).trans he) hdel
      have hac : (G.induce (↑(insert v (E.erase v)) : Set V)).IsAcyclic := by
        rw [insert_erase hvE]
        exact K3.acyclic_subset (subset_insert _ _) ht.isAcyclic
      suffices K3.RootedForest G (K3.mask G H x) (insert v (E.erase v)) by
        rwa [insert_erase hvE] at this
      rcases mem_insert.mp ha with rfl | ha
      · exact K3.rooted_insert_isolated hf (mem_filter.mpr ⟨he hvE,e.symm⟩) hac
          (fun w hw ew => hxE ((uniq w (mem_insert_of_mem (mem_of_mem_erase hw)) ew) ▸
            mem_of_mem_erase hw))
      have hnot : v ∉ K3.mask G H x := fun h =>
        hxE ((uniq x (mem_insert_self _ _) (mem_filter.mp h).2.symm).symm ▸ ha)
      exact K3.rooted_insert_unmarked_leaf hf hnot (mem_erase.mpr ⟨e.ne.symm,ha⟩) e
        (fun w hw => uniq w (mem_insert_of_mem (mem_of_mem_erase hw))) hac
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact K3.empty_rooted_forest _

private theorem plant_of_forest (hx : x ∉ H) (he : E ⊆ H)
    (hf : K3.RootedForest G (K3.mask G H x) E) : Sprout G (insert x E) := by
  have sub (K : Finset V) (hK : K ∈ K3.components G E) : K ⊆ E :=
    (mem_filter.mp hK).2.1
  have cover : (K3.components G E).biUnion id = E := by
    ext v
    rw [mem_biUnion]
    exact ⟨fun ⟨K,hK,hv⟩ => sub K hK hv,fun h => K3.component_cover E v h⟩
  have htree : K3.TreeOn G ({x} ∪ (K3.components G E).biUnion id) := by
    apply K3.backbone_tree_family _ _ (K3.singleton_tree x)
    · exact fun K hK => disjoint_singleton_left.mpr (fun h => hx (he (sub K hK h)))
    · exact fun K hK => ⟨(mem_filter.mp hK).2.2.1,K3.acyclic_subset (sub K hK) hf.1⟩
    · exact fun _ hK _ hL hne => K3.components_anticomplete hK hL hne
    intro K hK
    obtain ⟨a,ha⟩ := card_eq_one.mp (hf.2 K hK)
    have ha' : a ∈ K ∩ K3.mask G H x := by rw [ha]; exact mem_singleton_self _
    obtain ⟨haK,ham⟩ := mem_inter.mp ha'
    refine ⟨a,haK,x,mem_singleton_self _,(mem_filter.mp ham).2.symm,?_⟩
    intro u hu w hw e
    have hwx := mem_singleton.mp hw
    have hu' : u ∈ K ∩ K3.mask G H x :=
      mem_inter.mpr ⟨hu,mem_filter.mpr ⟨he (sub K hK hu),hwx ▸ e.symm⟩⟩
    rw [ha,mem_singleton] at hu'
    exact ⟨hu',hwx⟩
  rw [cover,singleton_union] at htree
  exact tree_sprout htree

/-- Removing the exterior root of an induced tree leaves precisely a
    forest with one neighbour of that root in each component. -/
theorem capacity_eq_forest (G : SimpleGraph V) (hx : x ∉ H) :
    capacity G x H = K3.forestNumber G H (K3.mask G H x) := by
  apply le_antisymm
  · obtain ⟨A,hA,ht,he⟩ := capacity_witness G x H
    rw [← he]
    exact K3.forest_le_number _ _ A hA (forest_of_plant hx hA ht.tree)
  obtain ⟨A,hA,hf,he⟩ := K3.forest_maximum (G := G) H (K3.mask G H x)
  rw [← he]
  exact capacity_ge hA (plant_of_forest hx hA hf)

omit [Fintype V] [DecidableEq V] in
theorem stable_le_independence (hsub : I ⊆ H) (hi : Stable G I) :
    I.card ≤ K3.independenceNumber G H :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub,hi⟩)

/-- The part of M adjacent to K. We only use this when K lies outside M. -/
noncomputable def collar (G : SimpleGraph V) (M K : Finset V) : Finset V :=
  K3.boundary G K ∩ M

structure CollarData (G : SimpleGraph V) (H M : Finset V) : Prop where
  connected : (G.induce (H : Set V)).Connected
  inside : M ⊆ H
  marked : M.Nonempty
  triple : 3 ≤ K3.independenceNumber G H
  value : K3.forestNumber G H M = 2

theorem capacity_two_collar (hc : (G.induce (H : Set V)).Connected)
    (hx : x ∉ H) (hit : Hits G x H) (hv : capacity G x H = 2)
    (hIH : I ⊆ H) (hi : Stable G I) (hcard : 3 ≤ I.card) :
    CollarData G H (K3.mask G H x) := by
  obtain ⟨v,hvH,e⟩ := hit
  exact ⟨hc,filter_subset _ _,⟨v,mem_filter.mpr ⟨hvH,e⟩⟩,
    hcard.trans (stable_le_independence hIH hi),(capacity_eq_forest G hx).symm.trans hv⟩

namespace CollarData

theorem proper (d : CollarData G H M) : M ≠ H :=
  K3.value_two_mask_proper d.triple d.value

theorem unmarked (d : CollarData G H M) : (H \ M).Nonempty := by
  by_contra h
  exact d.proper (Subset.antisymm d.inside
    (fun v hv => by by_contra hn; exact h ⟨v,mem_sdiff.mpr ⟨hv,hn⟩⟩))

theorem stable_marks (d : CollarData G H M) (hs : I ⊆ M) (hi : Stable G I) :
    I.card ≤ 2 :=
  (stable_le_independence hs hi).trans (K3.value_two_independence H M d.inside d.value)

theorem piece (d : CollarData G H M) (hK : K ∈ pieces G (H \ M)) :
    K3.Clique G K ∧ K3.CompleteTo G K (collar G M K) ∧
      Apart G K (H \ (K ∪ collar G M K)) := by
  rw [pieces_eq_components] at hK
  exact (K3.value_two_structure H M d.connected d.marked d.inside d.value).2.1 K hK

theorem nonempty (d : CollarData G H M) (hK : K ∈ pieces G (H \ M)) :
    (collar G M K).Nonempty := by
  rw [pieces_eq_components] at hK
  exact K3.component_collar_nonempty d.connected d.marked d.inside hK

theorem complete_rest (d : CollarData G H M) (hK : K ∈ pieces G (H \ M)) :
    K3.CompleteTo G (collar G M K) (M \ collar G M K) := by
  rw [pieces_eq_components] at hK
  exact K3.value_two_collar_complete d.inside d.value hK

theorem disjoint (d : CollarData G H M) (hK : K ∈ pieces G (H \ M))
    (hL : L ∈ pieces G (H \ M)) (hne : K ≠ L) :
    Disjoint (collar G M K) (collar G M L) := by
  rw [pieces_eq_components] at hK hL
  exact (K3.value_two_structure H M d.connected d.marked d.inside d.value).2.2.2.1 K hK L hL hne

theorem distinct (d : CollarData G H M) (hK : K ∈ pieces G (H \ M))
    (hL : L ∈ pieces G (H \ M)) (hne : K ≠ L) :
    collar G M K ≠ collar G M L := by
  obtain ⟨v,hv⟩ := d.nonempty hK
  exact fun he => Finset.disjoint_left.mp (d.disjoint hK hL hne) hv (he ▸ hv)

theorem many_of_not_join (d : CollarData G H M) (hj : ¬ K3.IsJoin G H) :
    2 ≤ (pieces G (H \ M)).card := by
  rw [pieces_eq_components]
  exact (K3.value_two_structure H M d.connected d.marked d.inside d.value).2.2.2.2 d.proper hj

theorem marked_neighbor (d : CollarData G H M) (hK : K ∈ pieces G (H \ M))
    (hx : x ∈ K) (hy : y ∈ H) (hyK : y ∉ K) (e : G.Adj x y) :
    y ∈ collar G M K := by
  by_contra h
  exact (d.piece hK).2.2.2 _ hx _ (mem_sdiff.mpr ⟨hy,notMem_union.mpr ⟨hyK,h⟩⟩) e

/-- Vertices in different unmarked components have no common neighbour in H. -/
theorem no_common (d : CollarData G H M) (hK : K ∈ pieces G (H \ M))
    (hL : L ∈ pieces G (H \ M)) (hne : K ≠ L) (hx : x ∈ K) (hy : y ∈ L)
    (hz : z ∈ H) (ex : G.Adj x z) (ey : G.Adj y z) : False := by
  have ha := (mem_pieces.mp hK).apart (mem_pieces.mp hL) hne
  exact Finset.disjoint_left.mp (d.disjoint hK hL hne)
    (d.marked_neighbor hK hx hz (fun h => ha.2 _ h _ hy ey.symm) ex)
    (d.marked_neighbor hL hy hz (fun h => ha.2 _ hx _ h ex) ey)

theorem not_join_of_many (d : CollarData G H M) (h : 2 ≤ (pieces G (H \ M)).card) :
    ¬ K3.IsJoin G H := by
  obtain ⟨K,hK,L,hL,hne⟩ := one_lt_card.mp h
  obtain ⟨x,hx⟩ := (mem_pieces.mp hK).nonempty
  obtain ⟨y,hy⟩ := (mem_pieces.mp hL).nonempty
  have hxH := (mem_sdiff.mp ((mem_pieces.mp hK).sub hx)).1
  have hyH := (mem_sdiff.mp ((mem_pieces.mp hL).sub hy)).1
  have hn := ((mem_pieces.mp hK).apart (mem_pieces.mp hL) hne).2 x hx y hy
  rintro ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,_,he,join⟩
  have haH : a ∈ H := he ▸ mem_union_left B ha
  have hbH : b ∈ H := he ▸ mem_union_right A hb
  rw [← he,mem_union] at hxH hyH
  rcases hxH with hxa | hxb <;> rcases hyH with hya | hyb
  · exact d.no_common hK hL hne hx hy hbH (join _ hxa _ hb) (join _ hya _ hb)
  · exact hn (join _ hxa _ hyb)
  · exact hn (join _ hya _ hxb).symm
  exact d.no_common hK hL hne hx hy haH (join _ ha _ hxb).symm (join _ ha _ hyb).symm

/-- With two unmarked components the mask is uniquely determined by H. -/
theorem mask_eq (d : CollarData G H M) (h : 2 ≤ (pieces G (H \ M)).card)
    (d' : CollarData G H N) : M = N :=
  (K3.unique_value_two_mask H d.connected (d.not_join_of_many h) d.triple).2.1
    M d.inside N d'.inside d.marked d'.marked d.value d'.value

theorem other (d : CollarData G H M) (hz : z ∉ H) (hv : capacity G z H = 2) :
    CollarData G H (K3.mask G H z) := by
  rw [capacity_eq_forest G hz] at hv
  refine ⟨d.connected,filter_subset _ _,?_,d.triple,hv⟩
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,K3.forest_empty_mask] at hv
  contradiction

theorem other_mask (d : CollarData G H M) (h : 2 ≤ (pieces G (H \ M)).card)
    (hz : z ∉ H) (hv : capacity G z H = 2) : K3.mask G H z = M :=
  (d.mask_eq h (d.other hz hv)).symm

theorem misses (d : CollarData G H M) (h : 2 ≤ (pieces G (H \ M)).card)
    (hz : z ∉ H) (hv : capacity G z H = 2) : ¬ Hits G z (H \ M) := by
  rintro ⟨u,hu,e⟩
  obtain ⟨huH,huM⟩ := mem_sdiff.mp hu
  apply huM
  rw [← d.other_mask h hz hv]
  exact mem_filter.mpr ⟨huH,e⟩

theorem sole (d : CollarData G H M) (h : (pieces G (H \ M)).card ≤ 1) :
    H \ M ∈ pieces G (H \ M) := by
  obtain ⟨v,hv⟩ := d.unmarked
  obtain ⟨K,hK,_⟩ := piece_of_mem (G := G) hv
  have he : K = H \ M := by
    apply Subset.antisymm (mem_pieces.mp hK).sub
    intro w hw
    obtain ⟨L,hL,hwL⟩ := piece_of_mem (G := G) hw
    exact (card_le_one.mp h L hL K hK) ▸ hwL
  rwa [he] at hK

theorem single_join (d : CollarData G H M) (hu : H \ M ∈ pieces G (H \ M)) :
    K3.CompleteTo G (collar G M (H \ M)) (H \ collar G M (H \ M)) := by
  intro a ha b hb
  obtain ⟨hbH,hbA⟩ := mem_sdiff.mp hb
  by_cases hbM : b ∈ M
  · exact d.complete_rest hu a ha b (mem_sdiff.mpr ⟨hbM,hbA⟩)
  exact ((d.piece hu).2.1 b (mem_sdiff.mpr ⟨hbH,hbM⟩) a ha).symm

theorem single_apart (d : CollarData G H M) (hu : H \ M ∈ pieces G (H \ M)) :
    Apart G (H \ M) (M \ collar G M (H \ M)) := by
  have sub : M \ collar G M (H \ M) ⊆ H \ ((H \ M) ∪ collar G M (H \ M)) := by
    intro b hb
    obtain ⟨hbM,hbA⟩ := mem_sdiff.mp hb
    exact mem_sdiff.mpr ⟨d.inside hbM,notMem_union.mpr
      ⟨fun h => (mem_sdiff.mp h).2 hbM,hbA⟩⟩
  have ha := (d.piece hu).2.2
  exact ⟨ha.1.mono_right sub,fun _ h _ h' => ha.2 _ h _ (sub h')⟩

/-- In the single-component case every independent triple consists of
    one unmarked vertex and two marks outside the collar. -/
theorem single_stable (d : CollarData G H M) (hu : H \ M ∈ pieces G (H \ M))
    (hIH : I ⊆ H) (hi : Stable G I) (hn : 3 ≤ I.card) :
    I.card = 3 ∧ (I ∩ (H \ M)).card = 1 ∧
      (I ∩ (M \ collar G M (H \ M))).card = 2 ∧ Disjoint I (collar G M (H \ M)) := by
  have hm := d.stable_marks (I := I ∩ M) inter_subset_right
    (fun _ h _ h' => hi _ (mem_inter.mp h).1 _ (mem_inter.mp h').1)
  have hs : I \ M ⊆ H \ M := sdiff_subset_sdiff hIH (Subset.refl _)
  have hle : (I \ M).card ≤ 1 := by
    refine card_le_one.mpr (fun v hv w hw => ?_)
    by_contra h
    exact hi _ (mem_sdiff.mp hv).1 _ (mem_sdiff.mp hw).1
      ((d.piece hu).1 _ (hs hv) _ (hs hw) h)
  have count := card_sdiff_add_card_inter I M
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < (I \ M).card by omega)
  have hd : Disjoint I (collar G M (H \ M)) := by
    apply Finset.disjoint_left.mpr
    intro v hv ha
    exact hi _ (mem_sdiff.mp hu').1 _ hv ((d.piece hu).2.1 u (hs hu') v ha)
  have he : I ∩ (H \ M) = I \ M := by
    ext v
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hIH h.1,h.2⟩⟩
  have he' : I ∩ (M \ collar G M (H \ M)) = I ∩ M := by
    ext v
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Finset.disjoint_left.mp hd h.1⟩⟩
  rw [he,he']
  exact ⟨by omega,by omega,by omega,hd⟩

end CollarData
end Wow199

end

/- CollarBound -/
section
/- A three-run witness has two rows of value two in every choice of k
   positive rows. This leaves at most k−2 rows that can touch a component
   missed by all value-two rows. The cut bound supplies the other two
   neighbours inside H. -/

open SimpleGraph Finset

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {R S Y I H M K F : Finset V} {x : V}

namespace Narrow

theorem hit_ge_two (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hx : x ∈ piecesAt G H S) : 2 ≤ capacity G x H := by
  obtain ⟨hxS,hit⟩ := mem_piecesAt.mp hx
  have ho : x ∉ H := fun h => Finset.disjoint_left.mp d.left (n.part.sub h) hxS
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (I ∩ H).card by
    have := n.multiple
    omega)
  obtain ⟨haI,haH⟩ := mem_inter.mp ha
  obtain ⟨hbI,hbH⟩ := mem_inter.mp hb
  exact two_capacity n.part.connected ho hit haH hbH hab (d.stable _ haI _ hbI)

theorem two_among (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) (hF : F ⊆ piecesAt G H S) (hf : F.card = k) :
    2 ≤ (F.filter (fun z => capacity G z H = 2)).card := by
  have hFS : F ⊆ S := fun _ h => (mem_piecesAt.mp (hF h)).1
  have hpeak : (∑ z ∈ F, capacity G z H) ≤ peakLoad G k S H :=
    top_ge (fun z => capacity G z H) hFS hf
  have hsum : (∑ _z ∈ F, 3 : ℕ) ≤
      ∑ z ∈ F, (capacity G z H + if capacity G z H = 2 then 1 else 0) := by
    apply sum_le_sum
    intro z hz
    have := n.hit_ge_two d (hF hz)
    split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,hf,sum_add_distrib,← sum_filter,sum_const,
      Nat.nsmul_eq_mul,Nat.mul_one] at hsum
  have h := n.peak
  rw [hb] at h
  omega

theorem two_contacts (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Hits G x H ∧ Hits G y H ∧
      capacity G x H = 2 ∧ capacity G y H = 2 := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq n.boundary
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (n.two_among d hb hA hc)
  obtain ⟨hxA,hxv⟩ := mem_filter.mp hx
  obtain ⟨hyA,hyv⟩ := mem_filter.mp hy
  obtain ⟨hxS,hxH⟩ := mem_piecesAt.mp (hA hxA)
  obtain ⟨hyS,hyH⟩ := mem_piecesAt.mp (hA hyA)
  exact ⟨x,hxS,y,hyS,hne,hxH,hyH,hxv,hyv⟩

/-- At most k−2 positive rows have value different from two. -/
theorem heavy_limit (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) (hF : F ⊆ piecesAt G H S)
    (hh : ∀ z ∈ F, capacity G z H ≠ 2) : F.card + 2 ≤ k := by
  by_contra hn
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show k - 1 ≤ F.card by omega)
  obtain ⟨B,hAB,hB,hb'⟩ := exists_subsuperset_card_eq (hA.trans hF)
    (show A.card ≤ k by omega) n.boundary
  have ht := n.two_among d hb hB hb'
  have hd : Disjoint A (B.filter (fun z => capacity G z H = 2)) :=
    Finset.disjoint_left.mpr (fun z hz h => hh z (hA hz) (mem_filter.mp h).2)
  have bound := card_le_card (union_subset hAB (filter_subset (fun z => capacity G z H = 2) B))
  rw [card_union_of_disjoint hd] at bound
  omega

theorem collar_of_two (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hx : x ∈ S) (hit : Hits G x H) (hv : capacity G x H = 2) :
    CollarData G H (K3.mask G H x) :=
  capacity_two_collar n.part.connected
    (fun h => Finset.disjoint_left.mp d.left (n.part.sub h) hx) hit hv
    (I := I ∩ H) inter_subset_right
    (fun _ h _ h' => d.stable _ (mem_inter.mp h).1 _ (mem_inter.mp h').1) n.multiple

theorem collar_witness (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ capacity G x H = 2 ∧ capacity G y H = 2 ∧
      CollarData G H (K3.mask G H x) ∧ CollarData G H (K3.mask G H y) := by
  obtain ⟨x,hx,y,hy,hne,hit,hit',hv,hv'⟩ := n.two_contacts d hb
  exact ⟨x,hx,y,hy,hne,hv,hv',n.collar_of_two d hx hit hv,n.collar_of_two d hy hit' hv'⟩

/-- Each neighbour of a peripheral clique lies in its collar or in S. -/
theorem collar_cut (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hs : CutBound G k) (c : CollarData G H M) (hK : K ∈ pieces G (H \ M)) :
    k ≤ (collar G M K).card + (piecesAt G K S).card := by
  obtain ⟨u,hu⟩ := (mem_pieces.mp hK).nonempty
  obtain ⟨r,hr⟩ := d.exterior
  have sub : K ⊆ H := (mem_pieces.mp hK).sub.trans sdiff_subset
  have hrH : r ∉ H := fun h => Finset.disjoint_left.mp d.split.1 (n.part.sub h) hr
  have huM : u ∉ M := (mem_sdiff.mp ((mem_pieces.mp hK).sub hu)).2
  have huS : u ∉ S := Finset.disjoint_left.mp d.left (n.part.sub (sub hu))
  have hrS : r ∉ S := Finset.disjoint_left.mp d.right hr
  refine le_trans (hs (collar G M K ∪ piecesAt G K S) ?_) (card_union_le _ _)
  refine closed_cut hu (fun h => hrH (sub h))
    (notMem_union.mpr ⟨fun h => huM (mem_inter.mp h).2,fun h => huS (mem_piecesAt.mp h).1⟩)
    (notMem_union.mpr ⟨fun h => hrH (c.inside (mem_inter.mp h).2),
      fun h => hrS (mem_piecesAt.mp h).1⟩) ?_
  intro a ha b e
  rcases d.cover b with h | h | h
  · by_cases hb : b ∈ K
    · exact .inl hb
    exact .inr (mem_union_left _ (c.marked_neighbor hK ha (n.part.closed a (sub ha) b h e) hb e))
  · exact .inr (mem_union_right _ (mem_piecesAt.mpr ⟨h,a,ha,e.symm⟩))
  exact (d.split.2 _ (n.part.sub (sub ha)) _ h e).elim

theorem few_exterior_contacts (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) (c : CollarData G H M)
    (hm : 2 ≤ (pieces G (H \ M)).card) :
    (piecesAt G (H \ M) S).card + 2 ≤ k := by
  apply n.heavy_limit d hb
  · intro z hz
    obtain ⟨hzS,a,ha,e⟩ := mem_piecesAt.mp hz
    exact mem_piecesAt.mpr ⟨hzS,a,(mem_sdiff.mp ha).1,e⟩
  intro z hz hv
  obtain ⟨hzS,hit⟩ := mem_piecesAt.mp hz
  exact c.misses hm (fun h => Finset.disjoint_left.mp d.left (n.part.sub h) hzS) hv hit

/-- A multi-component mask of value two has at least two private marks
    per component. In fact even the union of the exterior contacts of all
    its unmarked components has size at most k−2. -/
theorem collar_size (n : Narrow G k S Y I H) (d : Sides G R S Y I)
    (hb : (I ∩ H).card = 3) (hs : CutBound G k) (c : CollarData G H M)
    (hm : 2 ≤ (pieces G (H \ M)).card) (hK : K ∈ pieces G (H \ M)) :
    2 ≤ (collar G M K).card := by
  have hsub : piecesAt G K S ⊆ piecesAt G (H \ M) S := by
    intro z hz
    obtain ⟨hzS,a,ha,e⟩ := mem_piecesAt.mp hz
    exact mem_piecesAt.mpr ⟨hzS,a,(mem_pieces.mp hK).sub ha,e⟩
  have hcut := n.collar_cut d hs c hK
  have hle := card_le_card hsub
  have hf := n.few_exterior_contacts d hb c hm
  omega

end Narrow
end Wow199

end

/- SplitCollar -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {w u x : V} {p : ℕ → V} {S R Y I H T K M : Finset V}

theorem Configuration.more_stable (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hT : Piece G Y T)
    (hb : 2 ≤ (I ∩ T).card) (hx : x ∈ T)
    (full : ∀ A ⊆ T, Stable G A → (I ∩ T).card ≤ A.card → ∀ a ∈ A, G.Adj x a) :
    ∃ B ⊆ T, Stable G B ∧ (I ∩ T).card + 1 ≤ B.card := by
  have gate := d.gate hp hn hT
  have hc := d.openers_card T
  have hi {U : Finset (Option V)} (hsub : U ⊆ T.image some)
      (hs : Stable (K3.plus G) U) (hsize : U.card = (I ∩ T).card) :
      ∀ a ∈ U, (K3.plus G).Adj (some x) a := by
    obtain ⟨A,ha,he,hc'⟩ := take_some hsub
    rw [he] at hs ⊢
    intro a h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact full A ha (some_stable.mp hs) (by omega) b hb
  have h1 := hi opener_sub gate.independent hc
  have h2 := hi opener_sub gate.reverse.independent (gate.equal_tips.trans hc)
  obtain ⟨A,ha,hs,hb⟩ := gate.gain (mem_image_of_mem some hx) h1 h2 (hc.symm ▸ hb)
  obtain ⟨B,hB,he,hcard⟩ := take_some ha
  rw [he] at hs
  exact ⟨B,hB,some_stable.mp hs,by omega⟩

/-- A private collar separating just one peripheral clique is impossible:
    its vertices see every independent set of size at least three, hence
    both sets of tips. A single turn would increase the independence number. -/
theorem Configuration.several (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hT : Piece G Y T)
    (hb : 3 ≤ (I ∩ T).card) (c : CollarData G T M) :
    2 ≤ (pieces G (T \ M)).card := by
  by_contra! h
  have hu := c.sole (by omega)
  obtain ⟨x,hx⟩ := c.nonempty hu
  have hh : x ∈ T := c.inside (mem_inter.mp hx).2
  obtain ⟨A,ha,hi,hcard⟩ := d.more_stable hp hn hT (by omega) hh (by
    intro B hB hstable hsize z hz
    have hdis := (c.single_stable hu hB hstable (hb.trans hsize)).2.2.2
    exact c.single_join hu x hx z (mem_sdiff.mpr ⟨hB hz,
      Finset.disjoint_left.mp hdis hz⟩))
  have := (c.single_stable hu ha hi (by omega)).1
  omega

theorem Configuration.three_structure (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k)
    (ht : Narrow G k S Y I T) (hb : (I ∩ T).card = 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ capacity G x T = 2 ∧ capacity G y T = 2 ∧
      ∃ M, CollarData G T M ∧ K3.mask G T x = M ∧ K3.mask G T y = M ∧
        2 ≤ (pieces G (T \ M)).card ∧
        (piecesAt G (T \ M) S).card + 2 ≤ k ∧
        ∀ K ∈ pieces G (T \ M), 2 ≤ (collar G M K).card := by
  obtain ⟨x,hx,y,hy,hne,hcx,hcy,c,c'⟩ := ht.collar_witness d.toSides hb
  have hm := d.several hp hn ht.part ht.multiple c
  exact ⟨x,hx,y,hy,hne,hcx,hcy,_,c,rfl,(c.mask_eq hm c').symm,hm,
    ht.few_exterior_contacts d.toSides hb c hm,fun _ hK =>
      ht.collar_size d.toSides hb hs c hm hK⟩

end Wow199

end
