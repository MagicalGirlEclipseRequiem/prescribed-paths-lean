import PrescribedPaths.ArmBundle
import PrescribedPaths.SplitCollar
import PrescribedPaths.PairPath

/- Zones -/
section
/- Partition a component by the private cliques of a value-two mask.
   The label none holds the remaining core vertices. -/

open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H T U L : Finset V} {x y : V} {c : C} {k : ℕ}

def sliceOf (col : V → C) (W : Finset V) (i : C) : Finset V :=
  W.filter (fun v => col v = i)

omit [DecidableEq V] in
theorem mem_sliceOf {col : V → C} :
    x ∈ sliceOf col U c ↔ x ∈ U ∧ col x = c := mem_filter

omit [DecidableEq V] in
theorem sliceOf_sub (col : V → C) (W : Finset V) (i : C) : sliceOf col W i ⊆ W :=
  filter_subset _ _

omit [DecidableEq V] in
theorem sliceOf_mono {col : V → C} (h : U ⊆ H) : sliceOf col U c ⊆ sliceOf col H c :=
  fun _ hx => mem_sliceOf.mpr ((mem_sliceOf.mp hx).imp_left (fun h' => h h'))

theorem sliceOf_union (col : V → C) (U W : Finset V) (i : C) :
    sliceOf col (U ∪ W) i = sliceOf col U i ∪ sliceOf col W i :=
  filter_union ..

theorem sliceOf_diff (col : V → C) (U W : Finset V) (i : C) :
    sliceOf col (U \ W) i = sliceOf col U i \ sliceOf col W i := by
  ext v
  simp only [mem_sliceOf,mem_sdiff]
  tauto

structure Zones (G : SimpleGraph V) (H M : Finset V) (col : V → Option C) : Prop where
  inside : M ⊆ H
  small : K3.independenceNumber G M ≤ 2
  base : ∀ v ∈ H, col v = none → v ∈ M
  cross : CompleteAcross G M col
  arms : ∀ c, Arm G (sliceOf col M (some c)) (sliceOf col (H \ M) (some c))
  local_edge : ∀ x ∈ H \ M, ∀ y ∈ H, G.Adj x y → col x = col y

namespace Zones
variable {col : V → Option C}

theorem whole (d : Zones G H M col) (i : Option C) :
    sliceOf col H i = sliceOf col M i ∪ sliceOf col (H \ M) i := by
  rw [← sliceOf_union,union_sdiff_of_subset d.inside]

theorem core_at_none (d : Zones G H M col) :
    sliceOf col H none = sliceOf col M none := by
  apply Subset.antisymm _ (sliceOf_mono d.inside)
  intro x hx
  obtain ⟨h,e⟩ := mem_sliceOf.mp hx
  exact mem_sliceOf.mpr ⟨d.base _ h e,e⟩

theorem root_adj (d : Zones G H M col) (hx : x ∈ H \ M) (hy : y ∈ H)
    (he : col x = col y) (hne : x ≠ y) : G.Adj x y := by
  obtain ⟨c,hc⟩ : ∃ c, col x = some c := by
    cases h : col x with
    | none => exact ((mem_sdiff.mp hx).2 (d.base _ (mem_sdiff.mp hx).1 h)).elim
    | some c => exact ⟨c,rfl⟩
  have h1 := mem_sliceOf.mpr ⟨hx,hc⟩
  have h2 := mem_sliceOf.mpr ⟨hy,he.symm.trans hc⟩
  rw [d.whole] at h2
  rcases mem_union.mp h2 with hm | hp
  · exact ((d.arms c).cross _ hm _ h1).symm
  exact (d.arms c).clique _ h1 _ hp hne

theorem stable_in_class (d : Zones G H M col) (hl : L ⊆ H) (hs : Stable G L)
    (c : Option C) : (sliceOf col L c).card ≤ 2 := by
  by_cases h : sliceOf col L c ⊆ M
  · exact (stable_le_independence h (fun a ha b hb =>
      hs a (mem_sliceOf.mp ha).1 b (mem_sliceOf.mp hb).1)).trans d.small
  obtain ⟨x,hx,ho⟩ := not_subset.mp h
  obtain ⟨hxL,ex⟩ := mem_sliceOf.mp hx
  have single : sliceOf col L c ⊆ {x} := by
    intro v hv
    obtain ⟨hvL,ev⟩ := mem_sliceOf.mp hv
    exact mem_singleton.mpr (by by_contra hne
                                exact hs _ hxL _ hvL (d.root_adj (mem_sdiff.mpr ⟨hl hxL,ho⟩)
                                  (hl hvL) (ex.trans ev.symm) (Ne.symm hne)))
  exact (card_le_card single).trans (by simp)

end Zones
end Wow199

end

/- ZonesLift -/
section
/- Give each unmarked component its own color together with its collar.
   Transport the resulting partition to the universal extension used for cycles. -/

open SimpleGraph Finset
namespace Wow199

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {H M : Finset V} {col : V → Option C}

private theorem some_slice (W : Finset V) (c : Option C) :
    sliceOf (fun x : Option V => x.bind col) (W.image some) c =
      (sliceOf col W c).image some := by
  ext x
  constructor
  · intro hx
    obtain ⟨hw,he⟩ := mem_sliceOf.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem some (mem_sliceOf.mpr ⟨hv,he⟩)
  intro hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact mem_sliceOf.mpr ⟨mem_image_of_mem some (mem_sliceOf.mp hv).1,(mem_sliceOf.mp hv).2⟩

private theorem some_diff (H M : Finset V) :
    H.image some \ M.image some = (H \ M).image some := by
  ext x
  cases x <;> simp

/-- The added vertex has no color and lies outside both sets. -/
theorem Zones.lift_some (z : Zones G H M col) :
    Zones (K3.plus G) (H.image some) (M.image some) (fun x => x.bind col) := by
  classical
  have small : K3.independenceNumber (K3.plus G) (M.image some) ≤ 2 := by
    apply Finset.sup_le
    intro A hA
    obtain ⟨ha,hi⟩ := mem_filter.mp hA
    obtain ⟨B,hB,rfl,hcard⟩ := take_some (mem_powerset.mp ha)
    rw [hcard]
    exact (stable_le_independence hB (some_stable.mp hi)).trans z.small
  refine ⟨image_subset_image z.inside,small,?_,?_,?_,?_⟩
  · intro v hv he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem some (z.base x hx he)
  · intro v hv w hw hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact z.cross x hx y hy hne
  · intro c
    have h := z.arms c
    refine ⟨Arm.alpha_subset small (sliceOf_sub _ _ _),?_,?_,?_,?_⟩
    · rw [some_slice,card_image_of_injective _ (Option.some_injective V)]
      exact h.size
    · rw [some_diff,some_slice]
      exact h.petal.image some
    · rw [some_diff,some_slice]
      intro v hv w hw hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact h.clique x hx y hy (fun he => hne (congrArg some he))
    rw [some_diff,some_slice,some_slice]
    intro v hv w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact h.cross x hx y hy
  rw [some_diff]
  intro v hv w hw e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact z.local_edge x hx y hy e

namespace CollarData
variable [Fintype V]

private theorem region_unique (d : CollarData G H M) {x : V}
    {K L : ↥(pieces G (H \ M))}
    (hK : x ∈ K.val ∨ x ∈ collar G M K.val)
    (hL : x ∈ L.val ∨ x ∈ collar G M L.val) : K = L := by
  apply Subtype.ext
  by_contra hne
  have pk := mem_pieces.mp K.property
  have pl := mem_pieces.mp L.property
  rcases hK with hk | hk <;> rcases hL with hl | hl
  · exact Finset.disjoint_left.mp (pk.apart pl hne).1 hk hl
  · exact (mem_sdiff.mp (pk.sub hk)).2 (mem_inter.mp hl).2
  · exact (mem_sdiff.mp (pl.sub hl)).2 (mem_inter.mp hk).2
  exact Finset.disjoint_left.mp (d.disjoint K.property L.property hne) hk hl

private theorem zones_on_vertices (d : CollarData G H M)
    (hm : 2 ≤ (pieces G (H \ M)).card)
    (hsize : ∀ K ∈ pieces G (H \ M), 2 ≤ (collar G M K).card) :
    ∃ lab : V → Option ↥(pieces G (H \ M)), Zones G H M lab := by
  classical
  let P := ↥(pieces G (H \ M))
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (pieces G (H \ M)).card by omega)
  let : Nonempty P := ⟨⟨A,hA⟩⟩
  let region (x : V) (K : P) := x ∈ K.val ∨ x ∈ collar G M K.val
  let pick (x : V) := Classical.epsilon (region x)
  let lab (x : V) := if region x (pick x) then some (pick x) else none
  have label (x : V) (K : P) : lab x = some K ↔ region x K := by
    constructor
    · intro he
      unfold lab at he
      split at he
      · rename_i h
        exact Option.some.inj he ▸ h
      contradiction
    intro h
    have hp : region x (pick x) := Classical.epsilon_spec (show ∃ L, region x L from ⟨K,h⟩)
    exact (ite_eq_left hp).trans (congrArg some (d.region_unique hp h))
  have marked_label {x : V} (hx : x ∈ M) (K : P) :
      lab x = some K ↔ x ∈ collar G M K.val := by
    rw [label]
    exact ⟨fun h => h.resolve_left (fun h' =>
      (mem_sdiff.mp ((mem_pieces.mp K.property).sub h')).2 hx), Or.inr⟩
  have small := K3.value_two_independence H M d.inside d.value
  refine ⟨lab,d.inside,small,?_,?_,?_,?_⟩
  · intro x hx e
    by_contra hn
    obtain ⟨K,hK,hxK⟩ := piece_of_mem (G := G) (mem_sdiff.mpr ⟨hx,hn⟩)
    have bad := e.symm.trans ((label x ⟨K,hK⟩).mpr (.inl hxK))
    cases bad
  · have edge {x y : V} (hx : x ∈ M) (hy : y ∈ M) {K : P}
        (he : lab x = some K) (hne : lab x ≠ lab y) : G.Adj x y :=
      d.complete_rest K.property x ((marked_label hx K).mp he) y
        (mem_sdiff.mpr ⟨hy,fun h => hne (he.trans ((marked_label hy K).mpr h).symm)⟩)
    intro x hx y hy hne
    cases he : lab x with
    | some K => exact edge hx hy he hne
    | none =>
      cases he' : lab y with
      | some K => exact (edge hy hx he' hne.symm).symm
      | none => exact (hne (he.trans he'.symm)).elim
  · intro K
    have ma : sliceOf lab M (some K) = collar G M K.val := by
      ext x
      rw [mem_sliceOf]
      exact ⟨fun h => (marked_label h.1 K).mp h.2,
        fun h => ⟨(mem_inter.mp h).2,(marked_label (mem_inter.mp h).2 K).mpr h⟩⟩
    have ua : sliceOf lab (H \ M) (some K) = K.val := by
      ext x
      rw [mem_sliceOf,label]
      exact ⟨fun h => h.2.resolve_right (fun h' => (mem_sdiff.mp h.1).2 (mem_inter.mp h').2),
        fun h => ⟨(mem_pieces.mp K.property).sub h,.inl h⟩⟩
    rw [ma,ua]
    exact ⟨Arm.alpha_subset small inter_subset_right,hsize _ K.property,
      (mem_pieces.mp K.property).nonempty,(d.piece K.property).1,
      fun x hx y hy => ((d.piece K.property).2.1 y hy x hx).symm⟩
  intro x hx y hy e
  obtain ⟨K,hK,hxK⟩ := piece_of_mem (G := G) hx
  have hyK : region y ⟨K,hK⟩ := by
    by_cases h : y ∈ K
    · exact .inl h
    exact .inr (d.marked_neighbor hK hxK hy h e)
  exact ((label x ⟨K,hK⟩).mpr (.inl hxK)).trans ((label y ⟨K,hK⟩).mpr hyK).symm

/-- Color each peripheral component and its private collar by the component
    itself, leaving the rest of the core uncolored on the cyclic extension. -/
theorem to_zones (d : CollarData G H M) (hm : 2 ≤ (pieces G (H \ M)).card)
    (hsize : ∀ K ∈ pieces G (H \ M), 2 ≤ (collar G M K).card) :
    ∃ col : Option V → Option ↥(pieces G (H \ M)),
      Zones (K3.plus G) (H.image some) (M.image some) col := by
  obtain ⟨lab,hl⟩ := d.zones_on_vertices hm hsize
  exact ⟨_,hl.lift_some⟩

end CollarData
end Wow199

end

/- ZoneSelect -/
section
open SimpleGraph Finset
namespace Wow199

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M D Z W : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}

/-- M is the core, Z contains any reserved singleton, D the prescribed
    terminals. If a collar is too small or used up, no vertex of its
    private clique is required for the remaining traversal. -/
def Available (col : V → Option C) (H M W Z D : Finset V) : Prop :=
  ∀ i : C, (sliceOf col (M \ Z) (some i)).card < 2 ∨
      sliceOf col (M \ Z) (some i) ⊆ D →
    Disjoint (sliceOf col (H \ M) (some i)) (W \ Z)

def FourChoice (r : ThreeRuns G p n S H) (M : Finset V) (col : V → Option C)
    (i j : Fin 3) : Prop :=
  i ≠ j ∧ r.L i ≠ r.R i ∧ r.L j ≠ r.R j ∧
    col (r.L i) ≠ col (r.L j) ∧ col (r.R i) ≠ col (r.R j) ∧
    Available col H M r.used ∅ {r.L i, r.R i, r.L j, r.R j}

def TwoChoice (r : ThreeRuns G p n S H) (M : Finset V) (col : V → Option C)
    (i j : Fin 3) : Prop :=
  i ≠ j ∧ r.L i ≠ r.R i ∧ r.L j = r.R j ∧
    Available col H M r.used {r.L j} {r.L i,r.R i} ∧
    (r.L j ∉ M → ∀ h, r.L h = r.R h → r.L h ∉ M) ∧
    (r.L i ∈ M → r.R i ∈ M → ∀ h, r.L h ≠ r.R h → r.L h ∈ M ∧ r.R h ∈ M)

end Wow199

end

/- ZoneTips -/
section
/- An interior visit to a private clique must pass through its own core
   on both sides. The two passages are distinct by simplicity of the run. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {p f : ℕ → V} {n m t : ℕ} {S H M : Finset V} {col : V → Option C}
  {c : C} {x y : V} {i j : Fin 3}

namespace ThreeRuns

theorem petal_left_ne (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (h : r.L i ∉ M) (hn : i ≠ j) : col (r.L i) ≠ col (r.L j) :=
  fun e => r.gate.independent _ (r.starts i) _ (r.starts j)
    (d.root_adj (mem_sdiff.mpr ⟨opener_sub (r.starts i),h⟩)
      (opener_sub (r.starts j)) e (r.tips_ne hn).1)

theorem petal_right_ne (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (h : r.R i ∉ M) (hn : i ≠ j) : col (r.R i) ≠ col (r.R j) :=
  fun e => r.gate.reverse.independent _ (r.finishes i) _ (r.finishes j)
    (d.root_adj (mem_sdiff.mpr ⟨opener_sub (r.finishes i),h⟩)
      (opener_sub (r.finishes j)) e (r.tips_ne hn).2.2.2)

theorem indexed_run (r : ThreeRuns G p n S H) (i : Fin 3) :
    ∃ f m, Line G f m ∧ f 0 = r.L i ∧ f m = r.R i ∧ ∀ v, On f m v ↔ v ∈ r.Q i := by
  obtain ⟨l,hl,he,hx,hy⟩ := r.run i
  obtain ⟨a,b,w,hw,hpath⟩ := K3.pathList_to_walk hl
  have hx' : a = r.L i := by simpa [← hw,List.head?_eq_some_head] using hx
  have hy' : b = r.R i := by simpa [← hw,List.getLast?_eq_some_getLast] using hy
  refine ⟨w.getVert,w.length,⟨fun _ _ u v => hpath.getVert_injOn u v,
    fun _ h => w.adj_getVert_succ h⟩,w.getVert_zero.trans hx',w.getVert_length.trans hy',?_⟩
  intro v
  rw [← he,List.mem_toFinset,← hw,Walk.mem_support_iff_exists_getVert]
  simp only [On,and_comm]

private theorem exit_core (d : Zones G H M col) (hx : x ∈ sliceOf col (H \ M) (some c))
    (hy : y ∈ H) (e : G.Adj x y) (hn : y ∉ sliceOf col (H \ M) (some c)) :
    y ∈ sliceOf col M (some c) := by
  obtain ⟨h,he⟩ := mem_sliceOf.mp hx
  have hc := (d.local_edge _ h _ hy e).symm.trans he
  exact mem_sliceOf.mpr ⟨by by_contra h'; exact hn (mem_sliceOf.mpr
    ⟨mem_sdiff.mpr ⟨hy,h'⟩,hc⟩),hc⟩

private theorem passage (d : Zones G H M col) (hf : Line G f m)
    (sub : ∀ a, a ≤ m → f a ∈ H) (ht : t ≤ m)
    (hu : f t ∈ sliceOf col (H \ M) (some c))
    (j : ℕ) (hj : j ≤ m) (hn : f j ∉ sliceOf col (H \ M) (some c)) :
    ∃ a, ((j ≤ a ∧ a < t) ∨ (t < a ∧ a ≤ j)) ∧ f a ∈ sliceOf col M (some c) := by
  rcases le_total t j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact (hn hu).elim
    | succ j h ih =>
      by_cases h' : f j ∈ sliceOf col (H \ M) (some c)
      · exact ⟨j+1,.inr ⟨by omega,le_rfl⟩,exit_core d h' (sub _ hj) (hf.adj _ hj) hn⟩
      obtain ⟨a,ha,ha'⟩ := ih (by omega) h'
      exact ⟨a,by omega,ha'⟩
  induction h using Nat.decreasingInduction with
  | self => exact (hn hu).elim
  | of_succ j h ih =>
    by_cases h' : f (j+1) ∈ sliceOf col (H \ M) (some c)
    · exact ⟨j,.inl ⟨le_rfl,h⟩,exit_core d h' (sub _ hj) (hf.adj j (by omega)).symm hn⟩
    obtain ⟨a,ha,ha'⟩ := ih (by omega) h'
    exact ⟨a,by omega,ha'⟩

theorem petal_visit (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hx : x ∈ r.Q i) (hu : x ∈ sliceOf col (H \ M) (some c))
    (hl : r.L i ∉ sliceOf col (H \ M) (some c))
    (hr : r.R i ∉ sliceOf col (H \ M) (some c)) :
    ∃ a ∈ r.Q i, ∃ b ∈ r.Q i, a ≠ b ∧
      a ∈ sliceOf col M (some c) ∧ b ∈ sliceOf col M (some c) := by
  obtain ⟨f,m,hf,h0,hm,hq⟩ := r.indexed_run i
  obtain ⟨t,ht,rfl⟩ := (hq _).mpr hx
  have inside (a) (ha : a ≤ m) : f a ∈ r.Q i := (hq _).mp ⟨a,ha,rfl⟩
  have step := passage d hf (fun a ha => r.inside _ (inside a ha)) ht hu
  obtain ⟨a,ha,ha'⟩ := step 0 (Nat.zero_le _) (by rwa [h0])
  obtain ⟨b,hb,hb'⟩ := step m le_rfl (by rwa [hm])
  exact ⟨f a,inside a (by omega),f b,inside b (by omega),
    fun e => by have := hf.inj (by omega) (by omega) e; omega,ha',hb'⟩

theorem petal_confined (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hx : x ∈ r.Q i) (hu : x ∈ sliceOf col (H \ M) (some c))
    (hl : r.L i ∉ sliceOf col (H \ M) (some c))
    (hr : r.R i ∉ sliceOf col (H \ M) (some c))
    (full : ∀ a ∈ r.Q i, a ∈ sliceOf col M (some c) → a = r.L i ∨ a = r.R i) :
    r.Q i ⊆ sliceOf col H (some c) := by
  obtain ⟨f,m,hf,h0,hm,hq⟩ := r.indexed_run i
  obtain ⟨t,ht,rfl⟩ := (hq _).mpr hx
  have inside (a) (ha : a ≤ m) : f a ∈ r.Q i := (hq _).mp ⟨a,ha,rfl⟩
  have ht0 : 0 < t := Nat.pos_of_ne_zero (fun e => hl (h0 ▸ (e ▸ hu)))
  have htm : t < m := lt_of_le_of_ne ht (fun e => hr (hm ▸ (e ▸ hu)))
  intro y hy
  by_cases h : y ∈ sliceOf col (H \ M) (some c)
  · exact sliceOf_mono sdiff_subset h
  obtain ⟨j,hj,rfl⟩ := (hq _).mpr hy
  obtain ⟨a,ha,ha'⟩ := passage d hf (fun a ha => r.inside _ (inside a ha)) ht hu j hj h
  have ham : a ≤ m := by omega
  have eq : j = a := by
    rcases full _ (inside a ham) ha' with he | he
    · have := hf.inj ham (Nat.zero_le _) (he.trans h0.symm)
      omega
    have := hf.inj ham le_rfl (he.trans hm.symm)
    omega
  rw [eq]
  exact sliceOf_mono d.inside ha'

end ThreeRuns

/-- Two openers cannot be linked by a route wholly off the circuit in H.
    Cut immediately before the first opener and reverse the interval up
    to the predecessor of the second. The two free ends belong to S. -/
theorem Gate.no_free_route (g : Gate G p n S H)
    (hx : x ∈ openers p n S H) (hy : y ∈ openers p n S H) (hne : x ≠ y)
    {U : Finset V} {a b : V} (hU : U ⊆ H) (hoff : ∀ v ∈ U, ¬ On p n v)
    (hr : Six.Route G U a b) (ex : G.Adj x a) (ey : G.Adj b y) : False := by
  obtain ⟨q,gq,hq,hn,ho,hl,_⟩ := g.opener_cut hx
  obtain ⟨k,hk,hs,hy'⟩ := gq.opener_position (hl.symm ▸ hy)
    (fun e => hne (hq.symm.trans e.symm))
  let A := block q 0 k
  let B := block q (k+1) n
  have ha : Six.Route G A (q k) x := hq ▸ (block_route gq.toLine (Nat.zero_le k) hk.le).back
  have hb : Six.Route G B y (q n) := hy' ▸ block_route gq.toLine hk le_rfl
  have ua : Disjoint A U := Finset.disjoint_left.mpr
    (fun z hz hu => hoff z hu ((ho z).mp (block_on hk.le hz)))
  have ub : Disjoint U B := Finset.disjoint_left.mpr
    (fun z hu hz => hoff z hu ((ho z).mp (block_on le_rfl hz)))
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,he⟩ := mem_image.mp hv'
    have h₁ := (mem_Icc.mp hs).2
    obtain ⟨h₂,h₃⟩ := mem_Icc.mp ht
    have := gq.inj h₃ (h₁.trans hk.le) he
    omega
  apply gq.no_route hs hn ((ha.join hr ua ex).join hb (disjoint_union_left.mpr ⟨ab,ub⟩) ey)
  · rintro _ ⟨i,hi,rfl⟩
    rcases le_or_gt i k with h | h
    · exact mem_union_left _ (mem_union_left _ (block_mem (Nat.zero_le _) h))
    exact mem_union_right _ (block_mem h hi)
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact (mem_union.mp h).imp (block_on hk.le) (fun h => hU h)
  exact .inl (block_on le_rfl h)

namespace ThreeRuns

private theorem petal_neighbor (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (h : r.L i ∉ M) :
    ∃ a ∈ M, col a = col (r.L i) ∧ G.Adj (r.L i) a := by
  have hi := opener_sub (r.starts i)
  cases he : col (r.L i) with
  | none => exact (h (d.base _ hi he)).elim
  | some c =>
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (d.arms c).size)
    exact ⟨a,(mem_sliceOf.mp ha).1,(mem_sliceOf.mp ha).2,
      ((d.arms c).cross a ha _ (mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,he⟩)).symm⟩

/-- Three singleton runs would put every used vertex in the independent
    set of starts. A private start has a core neighbour, and reaching a
    second start takes either one or two such unused core vertices. -/
theorem nonsingle (r : ThreeRuns G p n S H) (d : Zones G H M col) :
    ∃ i, r.L i ≠ r.R i := by
  by_contra! he
  have off {a : V} (ha : a ∈ M) {i : Fin 3} (e : G.Adj (r.L i) a) : ¬ On p n a := by
    intro ho
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (r.mem_used.mpr ⟨ho,d.inside ha⟩)
    rw [(r.singleton_iff j).mp (he j),mem_singleton] at hj
    exact r.gate.independent _ (r.starts i) _ (r.starts j) (hj ▸ e)
  have hpetal : ∃ i, r.L i ∉ M := by
    by_contra! h
    have sub : univ.image r.L ⊆ M := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact h i
    have stable : Stable G (univ.image r.L) := by
      intro a ha b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact r.gate.independent _ (r.starts i) _ (r.starts j)
    have bound := (stable_le_independence sub stable).trans d.small
    rw [card_image_of_injective _ r.left_inj,card_univ,Fintype.card_fin] at bound
    omega
  obtain ⟨i,hi⟩ := hpetal
  obtain ⟨j,hij⟩ := exists_ne i
  have ne := r.petal_left_ne d hi hij.symm
  obtain ⟨a,ha,ca,ea⟩ := r.petal_neighbor d hi
  by_cases h : r.L j ∈ M
  · have e := d.cross a ha _ h (by rwa [ca])
    exact off ha ea (r.gate.shared_on (d.inside ha) (r.starts i) (r.starts j)
      (r.tips_ne hij.symm).1 ea.symm e)
  obtain ⟨b,hb,cb,eb⟩ := r.petal_neighbor d h
  have e := d.cross a ha b hb (by rwa [ca,cb])
  have path := (Six.Route.one G a).after (fun hz => e.ne.symm (mem_singleton.mp hz)) e
  refine r.gate.no_free_route (r.starts i) (r.starts j) (r.tips_ne hij.symm).1
    ?_ ?_ path ea eb.symm
  · exact insert_subset (d.inside hb) (singleton_subset_iff.mpr (d.inside ha))
  intro v hv
  rcases mem_insert.mp hv with rfl | h'
  · exact off hb eb
  exact (mem_singleton.mp h').symm ▸ off ha ea

end ThreeRuns
end Wow199

end
