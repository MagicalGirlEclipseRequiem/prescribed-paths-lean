import PrescribedPaths.Support.RadiusInducedTreeOrder
import PrescribedPaths.Support.LeafBoundTraceability
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/- Stars -/
section
namespace Wow199

open Finset SimpleGraph
open WowRadius84

/-- Attach an independent family whose vertices have unique neighbors in a tree. -/
theorem add_leaves {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    (ht : WowRadius84.Sprout G T) (L : Finset V) (hd : Disjoint T L)
    (hi : ∀ z ∈ L, ∀ w ∈ L, ¬ G.Adj z w)
    (hu : ∀ z ∈ L, ∃! v, v ∈ T ∧ G.Adj z v) : WowRadius84.Sprout G (T ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using ht
  | @insert z L hz ih =>
    have hz' := mem_insert_self z L
    have sub : ∀ w ∈ L, w ∈ insert z L := fun _ h => mem_insert_of_mem h
    have hL := ih (hd.mono_right (subset_insert z L))
      (fun a ha b hb => hi a (sub a ha) b (sub b hb)) (fun a ha => hu a (sub a ha))
    obtain ⟨v, ⟨hv, e⟩, huniq⟩ := hu z hz'
    rw [union_insert]
    refine .grow hL z v ?_ (mem_union_left _ hv) e ?_
    · intro h
      exact (mem_union.mp h).elim (fun h' => disjoint_left.mp hd h' hz') hz
    · intro w hw ew
      rcases mem_union.mp hw with h | h
      · exact huniq w ⟨h, ew⟩
      · exact (hi z hz' w (sub w h) ew).elim

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- A bridge between two anticomplete sets. Every vertex of either set has
at most one neighbor in the bridge, and both sets touch it. -/
theorem star_bridge {u w : V} (p : G.Walk u w) (U W : Finset V)
    (hu : u ∈ U) (hw : w ∈ W) (hd : Disjoint U W)
    (ha : ∀ a ∈ U, ∀ b ∈ W, ¬ G.Adj a b) :
    ∃ Z : Finset V, Sprout G Z ∧ Disjoint (U ∪ W) Z ∧
      (∀ a ∈ U ∪ W, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c) ∧
      (∃ a ∈ U, ∃ b ∈ Z, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ Z, G.Adj a b) := by
  induction p generalizing U with
  | nil => exact (disjoint_left.mp hd hu hw).elim
  | @cons u z w e p ih =>
    have hzw : z ∉ W := fun h => ha u hu z h e
    by_cases hz : ∃ a ∈ W, G.Adj z a
    · obtain ⟨a, hW, ez⟩ := hz
      refine ⟨{z}, .start _, ?_, ?_, ⟨u, hu, z, mem_singleton_self _, e⟩,
        ⟨a, hW, z, mem_singleton_self _, ez.symm⟩⟩
      · exact disjoint_singleton_right.mpr (fun h =>
          (mem_union.mp h).elim (fun h' => ha z h' a hW ez) hzw)
      · intro _ _ b hb c hc _ _
        exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
    have hd' : Disjoint (insert z U) W := disjoint_insert_left.mpr ⟨hzw, hd⟩
    have ha' : ∀ a ∈ insert z U, ∀ b ∈ W, ¬ G.Adj a b := by
      intro a h b hb e'
      rcases mem_insert.mp h with rfl | h
      · exact hz ⟨b, hb, e'⟩
      · exact ha a h b hb e'
    obtain ⟨Z, hZ, hdis, huniq, ⟨a, haU, b, hbZ, eab⟩, hW⟩ :=
      ih (insert z U) (mem_insert_self _ _) hw hd' ha'
    have sub : U ∪ W ⊆ insert z U ∪ W := union_subset_union (subset_insert _ _) (Subset.refl _)
    by_cases hU : ∃ a ∈ U, ∃ b ∈ Z, G.Adj a b
    · exact ⟨Z, hZ, hdis.mono_left sub, fun a h => huniq a (sub h), hU, hW⟩
    have haz : a = z := (mem_insert.mp haU).resolve_right
      (fun h => hU ⟨a, h, b, hbZ, eab⟩)
    subst a
    have hzU : z ∉ U := fun h => hU ⟨z, h, b, hbZ, eab⟩
    have hz' : z ∈ insert z U ∪ W := mem_union_left _ (mem_insert_self _ _)
    have hZ' := Sprout.grow hZ z b (disjoint_left.mp hdis hz') hbZ eab
      (fun c hc ec => huniq z hz' c hc b hbZ ec eab)
    obtain ⟨v, hv, d, hdz, evd⟩ := hW
    refine ⟨insert z Z, hZ', disjoint_insert_right.mpr
      ⟨fun h => (mem_union.mp h).elim hzU hzw, hdis.mono_left sub⟩,
      ?_, ⟨u, hu, z, mem_insert_self _ _, e⟩, ⟨v, hv, d, mem_insert_of_mem hdz, evd⟩⟩
    intro t ht i hi j hj ei ej
    rcases mem_union.mp ht with htU | htW
    · have eq : ∀ q ∈ insert z Z, G.Adj t q → q = z :=
        fun q hq eqt => (mem_insert.mp hq).resolve_right (fun h => hU ⟨t, htU, q, h, eqt⟩)
      exact (eq i hi ei).trans (eq j hj ej).symm
    · have inn : ∀ q ∈ insert z Z, G.Adj t q → q ∈ Z := by
        intro q hq eqt
        rcases mem_insert.mp hq with rfl | h
        · exact (hz ⟨t, htW, eqt.symm⟩).elim
        · exact h
      exact huniq t (sub ht) i (inn i hi ei) j (inn j hj ej) ei ej

/-- Join one center to a tree, using a single leaf as a connector if needed. -/
theorem star_attach {T A : Finset V} {x : V} (hT : Sprout G T)
    (hd : Disjoint (insert x A) T)
    (hn : ∀ a ∈ insert x A, ∀ b ∈ T, ∀ c ∈ T, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ insert x A, ∃ b ∈ T, G.Adj a b)
    (ha : ∀ a ∈ A, G.Adj x a) :
    ∃ T' : Finset V, Sprout G T' ∧ x ∈ T' ∧ T ⊆ T' ∧
      ∀ a ∈ T', a ∈ T ∨ a = x ∨ (a ∈ A ∧ ∃ b ∈ T, G.Adj a b) := by
  have hx := mem_insert_self x A
  have hxT : x ∉ T := disjoint_left.mp hd hx
  by_cases he : ∃ b ∈ T, G.Adj x b
  · obtain ⟨b, hb, eb⟩ := he
    have ht := Sprout.grow hT x b hxT hb eb (fun c hc ec => hn x hx c hc b hb ec eb)
    refine ⟨_, ht, mem_insert_self _ _, subset_insert _ _, ?_⟩
    intro a h
    exact (mem_insert.mp h).elim (fun h' => .inr (.inl h')) Or.inl
  obtain ⟨a, ha', b, hb, eb⟩ := hsee
  have hax : a ≠ x := fun h => he ⟨b, hb, h ▸ eb⟩
  have haA := (mem_insert.mp ha').resolve_left hax
  have ht := Sprout.grow hT a b (disjoint_left.mp hd ha') hb eb
    (fun c hc ec => hn a ha' c hc b hb ec eb)
  have hxa : x ∉ insert a T := fun h => (mem_insert.mp h).elim hax.symm hxT
  have ht' := Sprout.grow ht x a hxa (mem_insert_self _ _) (ha a haA)
    (fun c hc ec => (mem_insert.mp hc).resolve_right (fun h => he ⟨c, h, ec⟩))
  refine ⟨_, ht', mem_insert_self _ _, (subset_insert _ _).trans (subset_insert _ _), ?_⟩
  intro c hc
  rcases mem_insert.mp hc with h | h
  · exact .inr (.inl h)
  rcases mem_insert.mp h with rfl | h
  · exact .inr (.inr ⟨haA, b, hb, eb⟩)
  · exact .inl h

/-- If the centers are already joined, all exclusive leaves which miss the
bridge can be attached to this tree. -/
private theorem star_pair_bound {A B Z C T : Finset V} {x y : V} {k : ℕ}
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxy : x ≠ y) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hd : Disjoint (insert x A ∪ insert y B) Z)
    (hc : A ∩ B ⊆ C) (hcs : C ⊆ A ∪ B) (hc' : ∀ z ∈ A ∪ B, ∀ w ∈ Z, G.Adj z w → z ∈ C)
    (hT : Sprout G T) (hxt : x ∈ T) (hyt : y ∈ T) (hzt : Z ⊆ T)
    (hsand : T ⊆ insert x (insert y (Z ∪ C))) :
    (A ∪ B).card + Z.card ≤ k + C.card := by
  let L := (A ∪ B) \ C
  have hsub : A ∪ B ⊆ insert x A ∪ insert y B :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have hl : ∀ z ∈ L, z ∈ A ∪ B := fun _ h => (mem_sdiff.mp h).1
  have hdL : Disjoint T L := by
    apply Finset.disjoint_left.mpr
    intro a hat hal
    have hm := hl a hal
    rcases mem_insert.mp (hsand hat) with h | h
    · exact hx (h ▸ hm)
    rcases mem_insert.mp h with h | h
    · exact hy (h ▸ hm)
    exact (mem_union.mp h).elim (disjoint_left.mp hd (hsub hm)) (mem_sdiff.mp hal).2
  have hiL : ∀ z ∈ L, ∀ w ∈ L, ¬ G.Adj z w :=
    fun z hz w hw => hi z (hl z hz) w (hl w hw)
  have hu : ∀ z ∈ L, ∃! v, v ∈ T ∧ G.Adj z v := by
    intro z hz
    obtain ⟨hm, hnc⟩ := mem_sdiff.mp hz
    have only : ∀ w ∈ T, G.Adj z w → w = x ∨ w = y := by
      intro w hw e
      rcases mem_insert.mp (hsand hw) with h | h
      · exact .inl h
      rcases mem_insert.mp h with h | h
      · exact .inr h
      rcases mem_union.mp h with h | h
      · exact (hnc (hc' z hm w h e)).elim
      · exact (hi z hm w (hcs h) e).elim
    rcases mem_union.mp hm with h | h
    · refine ⟨x, ⟨hxt, ((ha z hm).mpr h).symm⟩, ?_⟩
      rintro w ⟨hw, ew⟩
      exact (only w hw ew).resolve_right (fun hwy =>
        hnc (hc (mem_inter.mpr ⟨h, (hb z hm).mp (hwy ▸ ew.symm)⟩)))
    · refine ⟨y, ⟨hyt, ((hb z hm).mpr h).symm⟩, ?_⟩
      rintro w ⟨hw, ew⟩
      exact (only w hw ew).resolve_left (fun hwx =>
        hnc (hc (mem_inter.mpr ⟨(ha z hm).mp (hwx ▸ ew.symm), h⟩)))
  have hsize := ht _ (add_leaves hT L hdL hiL hu).tree
  rw [card_union_of_disjoint hdL] at hsize
  have hyZ : y ∉ Z := disjoint_left.mp hd (mem_union_right _ (mem_insert_self _ _))
  have hxZ : x ∉ Z := disjoint_left.mp hd (mem_union_left _ (mem_insert_self _ _))
  have hbase : insert x (insert y Z) ⊆ T := insert_subset hxt (insert_subset hyt hzt)
  have hn := card_le_card hbase
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hxy hxZ),
    card_insert_of_notMem hyZ] at hn
  have hcount : (A ∪ B).card ≤ L.card + C.card := card_le_card_sdiff_add_card
  omega

/-- Two disjoint anticomplete stars force one of two induced trees to
exceed the order bound, by counting the bridge in both trees. -/
private theorem star_disjoint {A B : Finset V} {x y : V} {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxy : x ≠ y) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hs : A.card = k + 1) (hk : k ≤ B.card) (hdAB : Disjoint A B)
    (hne : ¬ G.Adj x y) : False := by
  classical
  let U := insert x A
  let W := insert y B
  have hu : x ∈ U := mem_insert_self _ _
  have hw : y ∈ W := mem_insert_self _ _
  have hd : Disjoint U W := disjoint_insert_left.mpr
    ⟨fun h => (mem_insert.mp h).elim hxy (fun h' => hx (mem_union_right _ h')),
      disjoint_insert_right.mpr ⟨fun h => hy (mem_union_left _ h), hdAB⟩⟩
  have hanti : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w := by
    intro u hu' w hw' e
    rcases mem_insert.mp hu' with rfl | hU <;> rcases mem_insert.mp hw' with rfl | hW
    · exact hne e
    · exact disjoint_left.mp hdAB ((ha _ (mem_union_right _ hW)).mp e) hW
    · exact disjoint_left.mp hdAB hU ((hb _ (mem_union_left _ hU)).mp e.symm)
    · exact hi _ (mem_union_left _ hU) _ (mem_union_right _ hW) e
  obtain ⟨p⟩ := hc.preconnected x y
  obtain ⟨Z, hZ, hdZ, hnZ, hU, hW⟩ := star_bridge p U W hu hw hd hanti
  let C := (A ∪ B).filter (fun z => ∃ w ∈ Z, G.Adj z w)
  have hcs : C ⊆ A ∪ B := filter_subset _ _
  have hc' : ∀ z ∈ A ∪ B, ∀ w ∈ Z, G.Adj z w → z ∈ C :=
    fun z hz w hw' e => mem_filter.mpr ⟨hz, w, hw', e⟩
  have hsub : A ∪ B ⊆ U ∪ W :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have hdC : Disjoint Z C := (hdZ.mono_left (hcs.trans hsub)).symm
  have huC : ∀ z ∈ C, ∃! v, v ∈ Z ∧ G.Adj z v := by
    intro z hz
    obtain ⟨hm, v, hv, e⟩ := mem_filter.mp hz
    exact ⟨v, ⟨hv, e⟩, fun w h => hnZ z (hsub hm) w h.1 v hv h.2 e⟩
  have hsize := ht _ (add_leaves hZ C hdC
    (fun z hz w hw' => hi z (hcs hz) w (hcs hw')) huC).tree
  rw [card_union_of_disjoint hdC] at hsize
  obtain ⟨T₁, hT₁, hxt, hzt, h₁⟩ := star_attach (A := A) (x := x) hZ
    (hdZ.mono_left subset_union_left)
    (fun a h => hnZ a (mem_union_left _ h)) hU
    (fun a h => (ha _ (mem_union_left _ h)).mpr h)
  have h₁' : ∀ v ∈ T₁, v ∈ Z ∨ v ∈ U := by
    intro v hv
    rcases h₁ v hv with h | h | ⟨h, _⟩
    · exact .inl h
    · exact .inr (mem_insert.mpr (.inl h))
    · exact .inr (mem_insert_of_mem h)
  have hd₁ : Disjoint W T₁ := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (h₁' v hv').elim (disjoint_left.mp hdZ (mem_union_right _ hv))
      (fun h => disjoint_left.mp hd h hv)
  have he₁ : ∀ a ∈ W, ∀ v ∈ T₁, G.Adj a v → v ∈ Z :=
    fun a h v hv e => (h₁' v hv).resolve_right (fun h' => hanti _ h' _ h e.symm)
  obtain ⟨a, hw₁, b, hw₂, e⟩ := hW
  obtain ⟨T, hT, hyt, h₁t, h₂⟩ := star_attach (A := B) (x := y) hT₁ hd₁
    (fun w h i h' j h'' ei ej => hnZ w (mem_union_right _ h)
      i (he₁ w h i h' ei) j (he₁ w h j h'' ej) ei ej)
    ⟨a, hw₁, b, hzt hw₂, e⟩ (fun z h => (hb _ (mem_union_right _ h)).mpr h)
  have hsand : T ⊆ insert x (insert y (Z ∪ C)) := by
    intro v hv
    rcases h₂ v hv with h | h | ⟨h, w, hw', ew⟩
    · rcases h₁ v h with h | h | ⟨h, w, hw', ew⟩
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
          (hc' _ (mem_union_left _ h) _ hw' ew)))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
        (hc' _ (mem_union_right _ h) _ (he₁ _ (mem_insert_of_mem h) _ hw' ew) ew)))
  have hcc : A ∩ B ⊆ C := by
    intro a h
    exact (disjoint_left.mp hdAB (mem_inter.mp h).1 (mem_inter.mp h).2).elim
  have hbound := star_pair_bound ht hxy hx hy ha hb hi hdZ hcc hcs hc'
    hT (h₁t hxt) hyt (hzt.trans h₁t) hsand
  rw [card_union_of_disjoint hdAB] at hbound
  have hp := Finset.card_pos.mpr hZ.inhabited
  omega

/-- A saturated star overlaps every other large star on the same
independent leaf set in strictly more than half of its leaves. -/
theorem star_overlap {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B : Finset V) (x y : V) (hxy : x ≠ y) (hx : x ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 1 ≤ 2 * (A ∩ B).card := by
  have hlink : ∃ T : Finset V, Sprout G T ∧ x ∈ T ∧ y ∈ T ∧
      T ⊆ insert x (insert y (A ∩ B)) := by
    by_cases e : G.Adj x y
    · have hT := Sprout.grow (Sprout.start (G := G) y) x y
        (fun h => hxy (mem_singleton.mp h)) (mem_singleton_self _) e
        (fun _ h _ => mem_singleton.mp h)
      exact ⟨_, hT, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
        insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
          (mem_insert_of_mem (mem_insert_self _ _)))⟩
    by_cases h : (A ∩ B).Nonempty
    · obtain ⟨z, hz⟩ := h
      obtain ⟨hzA, hzB⟩ := mem_inter.mp hz
      have hz' : z ∈ A ∪ B := mem_union_left _ hzA
      have hxz : x ≠ z := fun h => hx (h.symm ▸ hz')
      have hyz : y ≠ z := fun h => hy (h.symm ▸ hz')
      have h₁ := Sprout.grow (Sprout.start (G := G) z) y z
        (fun h => hyz (mem_singleton.mp h)) (mem_singleton_self _) ((hb z hz').mpr hzB)
        (fun _ h _ => mem_singleton.mp h)
      have h₂ := Sprout.grow h₁ x z
        (fun h => (mem_insert.mp h).elim hxy (fun h' => hxz (mem_singleton.mp h')))
        (mem_insert_of_mem (mem_singleton_self _)) ((ha z hz').mpr hzA)
        (fun w hw ew => mem_singleton.mp ((mem_insert.mp hw).resolve_left
          (fun h => e (h ▸ ew))))
      refine ⟨_, h₂, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
      exact insert_subset_insert x (insert_subset_insert y (singleton_subset_iff.mpr hz))
    have hdAB : Disjoint A B := Finset.disjoint_left.mpr
      (fun a hA hB => h ⟨a, mem_inter.mpr ⟨hA, hB⟩⟩)
    exact (star_disjoint hc ht hxy hx hy ha hb hi hs (hh.resolve_right h) hdAB e).elim
  obtain ⟨T, hT, hxt, hyt, hsand⟩ := hlink
  have hbound := star_pair_bound (Z := ∅) (C := A ∩ B) ht hxy hx hy ha hb hi
    (disjoint_empty_right _) (Subset.refl _)
    (fun _ h => mem_union_left _ (mem_inter.mp h).1)
    (fun _ _ _ h => (notMem_empty _ h).elim) hT hxt hyt (empty_subset T)
    (by simpa only [empty_union] using hsand)
  rw [card_empty] at hbound
  have heq := card_union_add_card_inter A B
  omega

end
end Wow199

end

/- Model -/
section
/- Path indices start at zero and stop at n.  A turn at i reverses
   the part strictly before i.  We allow reversal of the whole path. -/
open SimpleGraph Finset Wow190

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n : ℕ}

inductive Reach (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : (ℕ → V) → Prop
  | base : Reach G p n p
  | flip {q : ℕ → V} (h : Reach G p n q) : Reach G p n (rev q n)
  | rotate {q : ℕ → V} (h : Reach G p n q) {i : ℕ}
      (hi : i ≤ n) (e : G.Adj (q 0) (q i)) : Reach G p n (turn q i)

/-- The set of vertices that occur first in a reachable ordering. -/
noncomputable def ends [Fintype V] (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ q, Reach G p n q ∧ q 0 = v)

theorem mem_ends [Fintype V] {v : V} :
    v ∈ ends G p n ↔ ∃ q, Reach G p n q ∧ q 0 = v := by
  classical
  simp [ends]

theorem Reach.first [Fintype V] (h : Reach G p n q) : q 0 ∈ ends G p n :=
  mem_ends.mpr ⟨q, h, rfl⟩

theorem Reach.last [Fintype V] (h : Reach G p n q) : q n ∈ ends G p n := by
  simpa only [Wow190.rev, Nat.sub_zero] using h.flip.first

theorem Reach.long {w : V} (h : Reach G p n q) (hp : Long G w p n) : Long G w q n := by
  induction h with
  | base => exact hp
  | flip _ ih => exact ih.flip
  | rotate _ hi e ih => exact ih.rotate hi e

theorem Reach.same (h : Reach G p n q) {v : V} : On q n v ↔ On p n v := by
  induction h with
  | base => exact Iff.rfl
  | flip _ ih => exact rev_on.trans ih
  | rotate _ hi _ ih => exact (turn_on hi).trans ih

theorem Reach.prev_mem [Fintype V] (h : Reach G p n q) {i : ℕ} (hi : i ≤ n)
    (e : G.Adj (q 0) (q i)) : q (i - 1) ∈ ends G p n := by
  have hh : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
  simpa [turn, hh] using (h.rotate hi e).first

theorem Reach.next_mem [Fintype V] (h : Reach G p n q) {i : ℕ} (hi : i ≤ n)
    (e : G.Adj (q n) (q i)) : q (i + 1) ∈ ends G p n := by
  have lt : i < n := lt_of_le_of_ne hi (fun eq => e.ne (congrArg q eq.symm))
  have e' : G.Adj (rev q n 0) (rev q n (n-i)) := by simpa [rev, Nat.sub_sub_self hi] using e
  have hh := h.flip.prev_mem (Nat.sub_le n i) e'
  simpa only [rev, show n-(n-i-1)=i+1 by omega] using hh

/-- A gap is a maximal nonempty run of vertices outside X, with an X vertex on each side. -/
structure Gap (p : ℕ → V) (n : ℕ) (X : Finset V) (b : ℕ × ℕ) : Prop where
  pos : 0 < b.1
  ord : b.1 ≤ b.2
  lt : b.2 < n
  prev : p (b.1 - 1) ∈ X
  next : p (b.2 + 1) ∈ X
  off : ∀ i, b.1 ≤ i → i ≤ b.2 → p i ∉ X

noncomputable def gaps (p : ℕ → V) (n : ℕ) (X : Finset V) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (n+1)) ×ˢ (range (n+1))).filter (Gap p n X)

theorem mem_gaps {X : Finset V} {b : ℕ × ℕ} : b ∈ gaps p n X ↔ Gap p n X b := by
  classical
  unfold gaps
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (h.ord.trans h.lt.le)), mem_range.mpr (Nat.lt_succ_of_lt h.lt)⟩, h⟩⟩

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V)
    (X : Finset V) (b : ℕ × ℕ) : Finset V :=
  X.filter (fun x => G.Adj x (p b.1) ∨ G.Adj x (p b.2))

theorem mem_contacts [DecidableRel G.Adj] {X : Finset V} {b : ℕ × ℕ} {x : V} :
    x ∈ contacts G p X b ↔ x ∈ X ∧ (G.Adj x (p b.1) ∨ G.Adj x (p b.2)) :=
  mem_filter

end Wow199

end

/- Bounds -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

def IsSeparator (G : SimpleGraph V) (C : Finset V) : Prop :=
  ¬ (G.induce ((C : Set V)ᶜ)).Connected ∨ C.card = Fintype.card V - 1

def TreeBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2

def CutBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : Finset V, IsSeparator G C → k ≤ C.card

def Stable (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y

def Trace (G : SimpleGraph V) : Prop :=
  ∃ u v : V, ∃ w : G.Walk u v, w.IsHamiltonian

omit [DecidableEq V] in
theorem closed_cut {S C : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (ha' : a ∉ C) (hb' : b ∉ C)
    (hstep : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C) : IsSeparator G C := by
  left
  intro hc
  let R := ((C : Set V)ᶜ)
  have hab := WowRadius84.spread hc (fun u : R => u.val ∈ S)
    (fun x y e hx => (hstep x.val hx y.val e).resolve_right y.property)
    ⟨a,ha'⟩ ha ⟨b,hb'⟩
  exact hb hab

theorem choose_bound [Nontrivial V] (hc : G.Connected)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).IsTree →
      ∀ C : Finset V, IsSeparator G C → S.card ≤ C.card + 2) :
    ∃ k : ℕ, 0 < k ∧ CutBound G k ∧ TreeBound G k := by
  classical
  let K : Finset (Finset V) := univ.filter (IsSeparator G)
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hK : K.Nonempty :=
    ⟨univ.erase v, mem_filter.mpr ⟨mem_univ _, Or.inr (by simp)⟩⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image K Finset.card hK
  have hcut := (mem_filter.mp hC).2
  refine ⟨C.card, ?_, fun D hD => hmin D (mem_filter.mpr ⟨mem_univ _,hD⟩),
    fun S hS => h S hS C hcut⟩
  by_contra! he
  have he' : C = ∅ := card_eq_zero.mp (by omega)
  rcases hcut with hcut | hcut
  · apply hcut
    rw [he', Finset.coe_empty, Set.compl_empty]
    exact (induceUnivIso G).connected_iff.mpr hc
  · have := Fintype.one_lt_card (α := V)
    omega

theorem CutBound.degree [DecidableRel G.Adj] (h : CutBound G k) (x : V) :
    k ≤ G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  apply h
  by_cases hfull : G.neighborFinset x = univ.erase x
  · right
    simp [hfull]
  have ex : ∃ v : V, v ≠ x ∧ v ∉ G.neighborFinset x := by
    by_contra! hn
    apply hfull
    ext v
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun hv => (Wow190.edge hv).ne.symm, hn v⟩
  obtain ⟨v, hv, ho⟩ := ex
  refine closed_cut (S := {x}) (mem_singleton_self _) (mt mem_singleton.mp hv)
    (by simp) ho ?_
  intro a ha y e
  exact Or.inr (Wow190.nb ((mem_singleton.mp ha) ▸ e : G.Adj x y))

omit [Fintype V] in
/-- The two terminals of a connected finite set can be joined inside it
    by a tree obtained by successive pendant insertions. -/
theorem inside_sprout {S : Finset V} (hc : (G.induce (S : Set V)).Connected)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ T : Finset V, Sprout G T ∧ T ⊆ S ∧ x ∈ T ∧ y ∈ T := by
  let a : (S : Set V) := ⟨x,hx⟩
  let b : (S : Set V) := ⟨y,hy⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨U,hU,ha,hb,_⟩ := WowRadius84.shortest hc p hp
  refine ⟨_, hU.lift, ?_, mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
  intro z hz
  obtain ⟨u, _, rfl⟩ := mem_image.mp hz
  exact u.property

omit [Fintype V] in
theorem star_of_stable {S : Finset V} {a : V} (ha : a ∉ S)
    (hi : Stable G S) (h : ∀ v ∈ S, G.Adj v a) : Sprout G (insert a S) := by
  rw [← singleton_union]
  exact add_leaves (.start a) S (disjoint_singleton_left.mpr ha) hi
    (fun v hv => ⟨a, ⟨mem_singleton_self _, h v hv⟩, fun _ hm => mem_singleton.mp hm.1⟩)

omit [Fintype V] in
theorem saturated_neighbour {S : Finset V} {a y : V} (ht : TreeBound G k)
    (ha : a ∉ S) (hi : Stable G S) (h : ∀ v ∈ S, G.Adj v a)
    (hs : S.card = k+1) (e : G.Adj a y) (hy : y ∉ S) :
    ∃ v ∈ S, G.Adj v y := by
  by_contra! hmiss
  have hS := star_of_stable ha hi h
  have ho : y ∉ insert a S := fun h' => (mem_insert.mp h').elim e.ne.symm hy
  have hT := Sprout.grow hS y a ho (mem_insert_self _ _) e.symm
    (fun z hz ez => (mem_insert.mp hz).resolve_right (fun hz' => hmiss z hz' ez.symm))
  have hlt := ht _ hT.tree
  rw [card_insert_of_notMem ho, card_insert_of_notMem ha, hs] at hlt
  omega

end Wow199

end

/- Tight -/
section
open SimpleGraph Finset Wow190

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n i j : ℕ} {w u v : V}

/-- No ordering of the same vertices as a path can be extended at its start. -/
structure Sealed (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  head_on : ∀ {q : ℕ → V} {v : V}, Line G q n → (∀ y, On q n y ↔ On p n y) →
    G.Adj (q 0) v → On q n v

theorem Sealed.ofLong (hp : Long G w p n) : Sealed G p n :=
  ⟨hp.toLine, fun {_ _} hq h => (hp.again hq ((h w).mpr hp.root)).head_on⟩

theorem line_ne (hp : Line G p n) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    p i ≠ p j := fun h => hne (hp.inj hi hj h)

/-- Reversing the first j vertices covers both a turn and a full reversal.
    In the latter case there is no joining edge to check. -/
private theorem reverse_start (hp : Line G p n) (hj : j ≤ n + 1)
    (he : j ≤ n → G.Adj (p 0) (p j))
    (hq : ∀ i, i ≤ n → q i = turn p j i) : Line G q n := by
  constructor
  · intro a b ha hb h
    rw [hq a ha, hq b hb, turn, turn] at h
    split_ifs at h <;> have := hp.inj (by omega) (by omega) h <;> omega
  intro a ha
  rw [hq a ha.le, hq (a+1) ha, turn, turn]
  split_ifs
  · rw [show j-1-a = j-1-(a+1)+1 by omega]
    exact (hp.adj _ (by omega)).symm
  · rw [show j-1-a = 0 by omega, show a+1 = j by omega]
    exact he (by omega)
  · omega
  exact hp.adj a ha

theorem Reach.line (h : Reach G p n q) (hp : Line G p n) : Line G q n := by
  induction h with
  | base => exact hp
  | flip _ ih =>
    refine reverse_start ih le_rfl (fun h => (Nat.not_succ_le_self _ h).elim) ?_
    intro i hi
    simp [rev, turn, Nat.lt_succ_of_le hi]
  | rotate _ hi e ih =>
    exact reverse_start ih (Nat.le_succ_of_le hi) (fun _ => e) (fun _ _ => rfl)

theorem Reach.stays (h : Reach G p n q) (hp : Sealed G p n) (e : G.Adj (q 0) v) :
    On p n v := h.same.mp (hp.head_on (h.line hp.toLine) (fun _ => h.same) e)

theorem Sealed.pos (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u) :
    0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  apply ho
  refine WowRadius84.spread hc (On p 0) ?_ (p 0) ⟨0, le_rfl, rfl⟩ u
  rintro x y e ⟨i, hi, rfl⟩
  rw [Nat.eq_zero_of_le_zero hi] at e
  exact hp.head_on hp.toLine (fun _ => Iff.rfl) e

/-- A closing edge permits a cyclic shift by one place at every step. -/
theorem Reach.cycle_start (h : Reach G p n q) (hp : Line G p n)
    (e : G.Adj (q 0) (q n)) (hi : i ≤ n) : ∃ r, Reach G p n r ∧ r 0 = q i := by
  induction i generalizing q with
  | zero => exact ⟨q, h, rfl⟩
  | succ i ih =>
    have hn : 0 < n := by omega
    have e' : G.Adj (rev q n 0) (rev q n n) := by simpa [rev] using e.symm
    have shift : ∀ a, a < n → turn (rev q n) n a = q (a+1) := by
      intro a ha
      rw [turn, ite_eq_left ha, rev, show n-(n-1-a) = a+1 by omega]
    have edge : G.Adj (turn (rev q n) n 0) (turn (rev q n) n n) := by
      rw [shift 0 hn, turn, ite_eq_right (lt_irrefl n), rev, Nat.sub_self]
      exact ((h.line hp).adj 0 hn).symm
    rw [← shift i hi]
    exact ih (h.flip.rotate le_rfl e') edge (by omega)

theorem Reach.separate (h : Reach G p n q) (hc : G.Connected)
    (hp : Sealed G p n) (ho : ¬On p n u) : ¬G.Adj (q 0) (q n) := by
  intro e
  apply ho
  refine WowRadius84.spread hc (On p n) ?_ (p 0) ⟨0, Nat.zero_le _, rfl⟩ u
  intro x y ex hx
  obtain ⟨i, hi, rfl⟩ := h.same.mpr hx
  obtain ⟨r, hr, he⟩ := h.cycle_start hp.toLine e hi
  exact hr.stays hp (he.symm ▸ ex)

end Wow199

end

/- Intervals -/
section
open Finset SimpleGraph Wow190

namespace Wow199

/-- Two maximal runs outside the set are equal if they share an index. -/
theorem Gap.eq_of_meet {V : Type} {p : ℕ → V} {n i : ℕ} {X : Finset V}
    {b c : ℕ × ℕ} (hb : Gap p n X b) (hc : Gap p n X c)
    (h1 : b.1 ≤ i) (h2 : i ≤ b.2) (h3 : c.1 ≤ i) (h4 : i ≤ c.2) : b = c := by
  apply Prod.ext
  · apply le_antisymm
    · by_contra h
      exact hc.off (b.1 - 1) (by omega) (by omega) hb.prev
    · by_contra h
      exact hb.off (c.1 - 1) (by omega) (by omega) hc.prev
  · apply le_antisymm
    · by_contra h
      exact hb.off (c.2 + 1) (by omega) (by omega) hc.next
    · by_contra h
      exact hc.off (b.2 + 1) (by omega) (by omega) hb.next

/-- An index outside the set lies between consecutive visits to the set. -/
theorem index_gap {V : Type} {p : ℕ → V} {n i : ℕ} {X : Finset V}
    (h0 : p 0 ∈ X) (hn : p n ∈ X) (hi : i ≤ n) (ho : p i ∉ X) :
    ∃ b ∈ gaps p n X, b.1 ≤ i ∧ i ≤ b.2 := by
  classical
  let L := (range (i + 1)).filter fun j => p j ∈ X
  let R := (Icc i n).filter fun j => p j ∈ X
  obtain ⟨a, ha, hmax⟩ := L.exists_max_image id
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ i), h0⟩⟩
  obtain ⟨b, hb, hmin⟩ := R.exists_min_image id
    ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, le_rfl⟩, hn⟩⟩
  obtain ⟨haL, haX⟩ := mem_filter.mp ha
  obtain ⟨hbR, hbX⟩ := mem_filter.mp hb
  have hai : a < i := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp haL))
    (by rintro rfl; exact ho haX)
  obtain ⟨hib, hbn⟩ := mem_Icc.mp hbR
  have hib' : i < b := lt_of_le_of_ne hib (by rintro rfl; exact ho hbX)
  refine ⟨(a + 1, b - 1), mem_gaps.mpr ?_, hai, Nat.le_sub_one_of_lt hib'⟩
  refine ⟨Nat.zero_lt_succ a, show a + 1 ≤ b - 1 by omega,
    show b - 1 < n by omega, ?_, ?_, ?_⟩
  · exact haX
  · change p (b - 1 + 1) ∈ X
    rwa [show b - 1 + 1 = b by omega]
  · intro j hj1 hj2 hjX
    change a + 1 ≤ j at hj1
    change j ≤ b - 1 at hj2
    rcases le_total j i with h | h
    · have : j ≤ a := hmax j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), hjX⟩)
      omega
    · have : b ≤ j := hmin j (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, by omega⟩, hjX⟩)
      omega

/-- Under independence, each endpoint except the last precedes exactly one gap. -/
theorem gap_size {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V} {p : ℕ → V} {n : ℕ} (hp : Long G w p n)
    (hi : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, ¬ G.Adj x y) :
    (ends G p n).card = (gaps p n (ends G p n)).card + 1 := by
  have hr : Reach G p n p := .base
  have he : (gaps p n (ends G p n)).card = ((ends G p n).erase (p n)).card := by
    refine card_bij (fun b _ => p (b.1 - 1)) ?_ ?_ ?_
    · intro b hb
      have h := mem_gaps.mp hb
      have hl := lt_of_le_of_lt h.ord h.lt
      exact mem_erase.mpr ⟨hp.ne (by omega) le_rfl (by omega), h.prev⟩
    · intro b hb c hc hbc
      have u := mem_gaps.mp hb
      have v := mem_gaps.mp hc
      have eb := lt_of_le_of_lt u.ord u.lt
      have ec := lt_of_le_of_lt v.ord v.lt
      have e := hp.inj (by omega) (by omega) hbc
      have pb := u.pos
      have pc := v.pos
      have e' : b.1 = c.1 := by omega
      exact u.eq_of_meet v le_rfl u.ord e'.ge (e'.le.trans v.ord)
    · intro x hx
      obtain ⟨hne, hxX⟩ := mem_erase.mp hx
      obtain ⟨q, hq, hqx⟩ := mem_ends.mp hxX
      obtain ⟨j, hj, rfl⟩ := hq.same.mp (show On q n x from ⟨0, Nat.zero_le n, hqx⟩)
      have hjn : j < n := lt_of_le_of_ne hj (fun e => hne (congrArg p e))
      have ho : p (j + 1) ∉ ends G p n := fun h => hi _ hxX _ h (hp.adj j hjn)
      obtain ⟨b, hb, hl, hu⟩ := index_gap hr.first hr.last hjn ho
      have heq : b.1 = j + 1 := by
        by_contra h
        exact (mem_gaps.mp hb).off j (by omega) (by omega) hxX
      exact ⟨b, hb, congrArg p (show b.1 - 1 = j by omega)⟩
  rw [he, card_erase_add_one hr.last]

end Wow199

end

/- Port -/
section
open Finset SimpleGraph

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X U : Finset V} {k n : ℕ} {p : ℕ → V} {w : V}

/-- Every neighbour of the last endpoint has a distinct successor on the path.
If the successors lie in X and avoid U, they contribute at least k vertices beyond U. -/
theorem endpoint_fan (hp : Wow190.Long G w p n) (hd : k ≤ G.degree (p n))
    (hright : ∀ j, j ≤ n → G.Adj (p n) (p j) → p (j + 1) ∈ X)
    (hU : U ⊆ X) (hmiss : ∀ j, j ≤ n → G.Adj (p n) (p j) → p (j + 1) ∉ U) :
    U.card + k ≤ X.card := by
  let R := Wow190.Ahead p n (G.neighborFinset (p n))
  have hsize : R.card = G.degree (p n) :=
    (hp.ahead_size (s := G.neighborFinset (p n))
      (fun _ h => hp.tail_on (Wow190.edge h)) (by simp)).trans
        (card_neighborFinset_eq_degree ..)
  have hR : R ⊆ X := by
    intro x hx
    obtain ⟨j, hj, he, rfl⟩ := Wow190.ahead.mp hx
    exact hright j hj.le (Wow190.edge he)
  have hdisj : Disjoint U R := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨j, hj, he, rfl⟩ := Wow190.ahead.mp h
    exact hmiss j hj.le (Wow190.edge he) hx
  exact (Nat.add_le_add_left (hd.trans hsize.ge) U.card).trans
    (Wow190.pair_count hU hR hdisj)

/-- When X has fewer than twice the minimum endpoint degree, a predecessor
from the first endpoint and a successor from the last must coincide. -/
theorem endpoint_count (hp : Wow190.Long G w p n) (hp0 : p 0 ∈ X) (hpn : p n ∈ X)
    (hd : ∀ z ∈ X, k ≤ G.degree z)
    (hleft : ∀ j, j ≤ n → G.Adj (p 0) (p j) → p (j - 1) ∈ X)
    (hright : ∀ j, j ≤ n → G.Adj (p n) (p j) → p (j + 1) ∈ X)
    (hm : X.card < 2 * k) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ G.Adj (p 0) (p i) ∧ G.Adj (p n) (p j) ∧ i = j + 2 := by
  let L := Wow190.Minus p n (G.neighborFinset (p 0))
  let U := L.erase (p n)
  have hcard : L.card = G.degree (p 0) + 1 := by
    have h := hp.minus_size (s := G.neighborFinset (p 0))
      (fun _ hz => hp.head_on (Wow190.edge hz)) (by simp)
    rwa [card_neighborFinset_eq_degree] at h
  have hUcard : U.card + 1 = G.degree (p 0) + 1 :=
    (card_erase_add_one (show p n ∈ L from Wow190.minus.mpr (.inl rfl))).trans hcard
  have hU : U ⊆ X := by
    intro x hx
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    obtain ⟨i, hi, he, rfl⟩ := (Wow190.minus.mp hmem).resolve_left hne
    exact hleft (i + 1) hi (Wow190.edge he)
  by_contra hn
  have hmiss : ∀ j, j ≤ n → G.Adj (p n) (p j) → p (j + 1) ∉ U := by
    intro j hj ej hmem
    obtain ⟨hne, hL⟩ := mem_erase.mp hmem
    obtain ⟨i, hi, he, eq⟩ := (Wow190.minus.mp hL).resolve_left hne
    have hjn : j < n := lt_of_le_of_ne hj (by rintro rfl; exact ej.ne rfl)
    have heq := hp.inj hi.le hjn eq
    exact hn ⟨i + 1, j, hi, hj, Wow190.edge he, ej, by omega⟩
  have := endpoint_fan hp (hd _ hpn) hright hU hmiss
  have := hd _ hp0
  omega

end Wow199

end

/- Orientation -/
section
open Finset SimpleGraph Wow190

namespace Wow199

section

variable {V : Type} {p q r : ℕ → V} {n i s t m : ℕ} {b : ℕ × ℕ} {X : Finset V}

/-- The block p[b.1..b.2] occupies q[s..t] in its original or reversed order. -/
structure GapView (p q : ℕ → V) (n : ℕ) (X : Finset V) (b : ℕ × ℕ) (s t : ℕ) : Prop where
  ord : s ≤ t
  le : t ≤ n
  len : b.1 + t = b.2 + s
  off : ∀ i, s ≤ i → i ≤ t → q i ∉ X
  order : (∀ i, s ≤ i → i ≤ t → q i = p (b.1 + (i - s))) ∨
    (∀ i, s ≤ i → i ≤ t → q i = p (b.2 - (i - s)))

theorem GapView.endpoints (hv : GapView p q n X b s t) :
    (q s = p b.1 ∧ q t = p b.2) ∨ (q s = p b.2 ∧ q t = p b.1) := by
  have hs := hv.ord
  have hl := hv.len
  rcases hv.order with h | h
  · left
    exact ⟨by rw [h s le_rfl hs, Nat.sub_self, Nat.add_zero],
      by rw [h t hs le_rfl, show b.1 + (t - s) = b.2 by omega]⟩
  right
  exact ⟨by rw [h s le_rfl hs, Nat.sub_self, Nat.sub_zero],
    by rw [h t hs le_rfl, show b.2 - (t - s) = b.1 by omega]⟩

theorem GapView.covers (hv : GapView p q n X b s t) (hi : b.1 ≤ i) (hi' : i ≤ b.2) :
    ∃ j, s ≤ j ∧ j ≤ t ∧ q j = p i := by
  have hl := hv.len
  rcases hv.order with h | h
  · refine ⟨s + (i - b.1), by omega, by omega, ?_⟩
    rw [h _ (by omega) (by omega), show b.1 + (s + (i - b.1) - s) = i by omega]
  refine ⟨s + (b.2 - i), by omega, by omega, ?_⟩
  rw [h _ (by omega) (by omega), show b.2 - (s + (b.2 - i) - s) = i by omega]

private theorem GapView.mirror (hv : GapView p q n X b s t) (ht : t ≤ m) (hm : m ≤ n)
    (hr : ∀ j, j ≤ m → r j = q (m - j)) : GapView p r n X b (m - t) (m - s) := by
  have hs := hv.ord
  have hl := hv.len
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i (by omega)]
    exact hv.off _ (by omega) (by omega)
  rcases hv.order with h | h
  · right
    intro i hi hi'
    rw [hr i (by omega), h _ (by omega) (by omega)]
    congr 1
    omega
  left
  intro i hi hi'
  rw [hr i (by omega), h _ (by omega) (by omega)]
  congr 1
  omega

private theorem GapView.unchanged (hv : GapView p q n X b s t)
    (hr : ∀ j, s ≤ j → j ≤ t → r j = q j) : GapView p r n X b s t := by
  refine ⟨hv.ord, hv.le, hv.len, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i hi hi']
    exact hv.off i hi hi'
  rcases hv.order with h | h
  · exact .inl fun i hi hi' => (hr i hi hi').trans (h i hi hi')
  · exact .inr fun i hi hi' => (hr i hi hi').trans (h i hi hi')

end

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {p q : ℕ → V}
  {n i j s t : ℕ} {b : ℕ × ℕ}

/-- A rotation cannot cut inside a gap, since the new first vertex belongs to X. -/
theorem Gap.orientation (hg : Gap p n (ends G p n) b) (hq : Reach G p n q) :
    ∃ s t, GapView p q n (ends G p n) b s t := by
  induction hq with
  | base =>
    refine ⟨b.1, b.2, hg.ord, hg.lt.le, Nat.add_comm .., hg.off, .inl ?_⟩
    intro i hi _
    rw [Nat.add_sub_of_le hi]
  | flip _ ih =>
    obtain ⟨s, t, hv⟩ := ih
    exact ⟨_, _, hv.mirror hv.le le_rfl (fun _ _ => rfl)⟩
  | @rotate q h i hi e ih =>
    obtain ⟨s, t, hv⟩ := ih
    by_cases his : i ≤ s
    · refine ⟨s, t, hv.unchanged ?_⟩
      intro j hj _
      rw [turn, ite_eq_right (by omega)]
    have ht : t < i - 1 := by
      by_contra! hle
      exact hv.off _ (by omega) hle (h.prev_mem hi e)
    refine ⟨_, _, hv.mirror ht.le (by omega) ?_⟩
    intro j hj
    rw [turn, ite_eq_left (by omega)]

/-- A neighbour of the first vertex inside a gap must be its first vertex in q. -/
theorem GapView.front (hv : GapView p q n (ends G p n) b s t) (hq : Reach G p n q)
    (hi : b.1 ≤ i) (hi' : i ≤ b.2) (e : G.Adj (q 0) (p i)) : q s = p i := by
  obtain ⟨j, hj, hj', eq⟩ := hv.covers hi hi'
  rw [← eq] at e
  have hjs : s = j := by
    by_contra hne
    exact hv.off (j - 1) (by omega) (by omega) (hq.prev_mem (hj'.trans hv.le) e)
  exact hjs.symm ▸ eq

theorem Gap.unique_contact (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hx : x ∈ ends G p n) (hi : b.1 ≤ i) (hi' : i ≤ b.2) (hj : b.1 ≤ j) (hj' : j ≤ b.2)
    (ei : G.Adj x (p i)) (ej : G.Adj x (p j)) : i = j := by
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  exact hp.inj (hi'.trans hg.lt.le) (hj'.trans hg.lt.le)
    ((hv.front hq hi hi' ei).symm.trans (hv.front hq hj hj' ej))

theorem Gap.portal (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hx : x ∈ ends G p n) (hi : b.1 ≤ i) (hi' : i ≤ b.2) (ei : G.Adj x (p i)) :
    i = b.1 ∨ i = b.2 := by
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  have h := (hv.front hq hi hi' ei).symm
  rcases hv.endpoints with hdir | hdir
  · exact .inl (hp.inj (hi'.trans hg.lt.le) (hg.ord.trans hg.lt.le) (h.trans hdir.1))
  exact .inr (hp.inj (hi'.trans hg.lt.le) hg.lt.le (h.trans hdir.1))

private theorem GapView.head_contact (hv : GapView p q n (ends G p n) b s t)
    (hq : Reach G p n q) (h : G.Adj (q 0) (p b.1) ∨ G.Adj (q 0) (p b.2)) :
    G.Adj (q 0) (q s) := by
  have hord : b.1 ≤ b.2 := by
    have := hv.ord
    have := hv.len
    omega
  rcases h with h | h
  · rwa [hv.front hq le_rfl hord h]
  rwa [hv.front hq hord le_rfl h]

/-- A left rotation at a pivot beyond t would put q (t-1) immediately after
q t while keeping the last vertex fixed. The next right rotation would then
make q (t-1) an endpoint. -/
theorem Reach.pivot_le (hq : Reach G p n q) (ht : 0 < t) (et : G.Adj (q n) (q t))
    (hoff : q (t - 1) ∉ ends G p n) (hi : i ≤ n) (ei : G.Adj (q 0) (q i)) :
    i ≤ t := by
  by_contra! hti
  have e : G.Adj (turn q i n) (turn q i (i - 1 - t)) := by
    rw [turn, ite_eq_right (by omega), turn, ite_eq_left (by omega),
      show i - 1 - (i - 1 - t) = t by omega]
    exact et
  have h := (hq.rotate hi ei).next_mem (show i - 1 - t ≤ n by omega) e
  rw [turn, ite_eq_left (by omega), show i - 1 - (i - 1 - t + 1) = t - 1 by omega] at h
  exact hoff h

omit [Fintype V] in
/-- Rotate at a neighbour of the last vertex, preserving the first vertex. -/
theorem Reach.roll (hq : Reach G p n q) (hj : j ≤ n) (ej : G.Adj (q n) (q j)) :
    ∃ r, Reach G p n r ∧ r 0 = q 0 ∧ r n = q (j + 1) := by
  have hjn : j < n := lt_of_le_of_ne hj (fun e => ej.ne (congrArg q e.symm))
  have e : G.Adj (rev q n 0) (rev q n (n - j)) := by
    simpa [rev, Nat.sub_sub_self hj] using ej
  refine ⟨_, (hq.flip.rotate (Nat.sub_le n j) e).flip, ?_, ?_⟩
  · simp [rev, turn]
  simp only [rev, Nat.sub_self, turn, ite_eq_left (show 0 < n - j by omega)]
  rw [show n - (n - j - 1 - 0) = j + 1 by omega]

end

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : V} {p q : ℕ → V} {n k : ℕ} {b : ℕ × ℕ}

/-- Two opposite endpoints cannot both contact the same nonsingleton gap
when X has fewer than twice the minimum endpoint degree. -/
theorem Gap.no_opposite_contacts (hg : Gap p n (ends G p n) b) (hp : Long G w p n)
    (hne : b.1 < b.2) (hd : ∀ z ∈ ends G p n, k ≤ G.degree z)
    (hm : (ends G p n).card < 2 * k) (hq : Reach G p n q)
    (h0 : q 0 ∈ contacts G p (ends G p n) b) (hn : q n ∈ contacts G p (ends G p n) b) :
    False := by
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  have ht := hv.le
  have hs : s < t := by have := hv.len; omega
  have e0 := hv.head_contact hq (mem_contacts.mp h0).2
  have hrv : GapView p (rev q n) n (ends G p n) b (n - t) (n - s) :=
    hv.mirror ht le_rfl (fun _ _ => rfl)
  have en : G.Adj (q n) (q t) := by
    have h0' : rev q n 0 ∈ contacts G p (ends G p n) b := by simpa [rev] using hn
    simpa only [rev, Nat.sub_zero, Nat.sub_sub_self ht] using
      hrv.head_contact hq.flip (mem_contacts.mp h0').2
  obtain ⟨i, j, hi, hj, ei, ej, hij⟩ := endpoint_count (hq.long hp) hq.first hq.last hd
    (fun _ h e => hq.prev_mem h e) (fun _ h e => hq.next_mem h e) hm
  have hi' : i ≤ t :=
    hq.pivot_le (by omega) en (hv.off (t - 1) (by omega) (by omega)) hi ei
  have hj' : n - j ≤ n - s := by
    refine hq.flip.pivot_le (by omega) ?_ (hrv.off _ (by omega) (by omega)) (Nat.sub_le n j) ?_
    · simpa [rev, Nat.sub_sub_self (show s ≤ n by omega)] using e0
    simpa [rev, Nat.sub_sub_self hj] using ej
  exact hv.off (i - 1) (by omega) (by omega) (hq.prev_mem hi ei)

/-- Holding one contacting endpoint fixed produces at least k distinct
opposite endpoints, all outside the set of contacts. -/
theorem Gap.few_contacts (hg : Gap p n (ends G p n) b) (hp : Long G w p n)
    (hne : b.1 < b.2) (hd : ∀ z ∈ ends G p n, k ≤ G.degree z)
    (hm : (ends G p n).card < 2 * k) : (contacts G p (ends G p n) b).card < k := by
  let L := contacts G p (ends G p n) b
  have hL : L ⊆ ends G p n := fun _ h => (mem_contacts.mp h).1
  by_contra! hbig
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card from
    lt_of_lt_of_le (by omega : 0 < k) hbig)
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp (hL hx)
  have hmiss : ∀ j, j ≤ n → G.Adj (q n) (q j) → q (j + 1) ∉ L := by
    intro j hj ej hy
    obtain ⟨r, hr, hr0, hrn⟩ := hq.roll hj ej
    exact hg.no_opposite_contacts hp hne hd hm hr (hr0.symm ▸ hx) (hrn.symm ▸ hy)
  have hcard := endpoint_fan (hq.long hp) (hd _ hq.last) (fun _ h e => hq.next_mem h e) hL hmiss
  change k ≤ L.card at hbig
  omega

end Wow199

end

/- Geometry -/
section
/- The incidence sets record distinct neighbours of each endpoint.  Once
   every possible endpoint is included, an internal path edge joining two
   nonendpoints survives each turn, which forces unique contact. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {a b : ℕ × ℕ} {x y w : V}

def portals (p : ℕ → V) (b : ℕ × ℕ) : Finset V := {p b.1, p b.2}

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_portals : y ∈ portals p b ↔ y = p b.1 ∨ y = p b.2 := by
  simp only [portals, mem_insert, mem_singleton]

omit [DecidableRel G.Adj] in
theorem Gap.port_info (h : Gap p n (ends G p n) b) (hy : y ∈ portals p b) :
    y ∉ ends G p n ∧ On p n y := by
  rcases mem_portals.mp hy with rfl | rfl
  · exact ⟨h.off _ le_rfl h.ord, _, h.ord.trans h.lt.le, rfl⟩
  · exact ⟨h.off _ h.ord le_rfl, _, h.lt.le, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem end_on (hx : x ∈ ends G p n) : On p n x := by
  obtain ⟨q, h, rfl⟩ := mem_ends.mp hx
  exact h.same.mp ⟨0, Nat.zero_le _, rfl⟩

omit [DecidableRel G.Adj] in
theorem at_port (hp : Sealed G p n) (hx : x ∈ ends G p n)
    (e : G.Adj x y) (hy : y ∉ ends G p n) :
    ∃ b ∈ gaps p n (ends G p n), y ∈ portals p b := by
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  obtain ⟨i,hin,rfl⟩ := hq.stays hp e
  have hr : Reach G p n p := .base
  obtain ⟨b,hb,hi,hj⟩ := index_gap hr.first hr.last hin hy
  refine ⟨b,hb,mem_portals.mpr ?_⟩
  exact Or.imp (congrArg p) (congrArg p) ((mem_gaps.mp hb).portal hp.toLine hx hi hj e)

/-- Each neighbour of an endpoint has a different gap, if endpoints are independent. -/
theorem degree_via_gaps (hp : Long G w p n) (hi : Stable G (ends G p n))
    (hx : x ∈ ends G p n) :
    G.degree x ≤ ((gaps p n (ends G p n)).filter
      (fun b => x ∈ contacts G p (ends G p n) b)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card_of_surjOn (fun b : ℕ × ℕ =>
    if G.Adj x (p b.1) then p b.1 else p b.2) ?_
  intro y hy
  have e : G.Adj x y := (G.mem_neighborFinset x y).mp hy
  obtain ⟨b,hb,hby⟩ := at_port (.ofLong hp) hx e (fun h => hi x hx y h e)
  have h := mem_gaps.mp hb
  refine ⟨b, mem_filter.mpr ⟨hb, mem_contacts.mpr ⟨hx,?_⟩⟩,?_⟩
  · rcases mem_portals.mp hby with rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
  · rcases mem_portals.mp hby with rfl | rfl
    · exact ite_eq_left e
    · change (if G.Adj x (p b.1) then p b.1 else p b.2) = p b.2
      split
      next e' => exact congrArg p (h.unique_contact hp.toLine hx le_rfl h.ord h.ord le_rfl e' e)
      next => rfl

omit [DecidableEq V] [Fintype V] in
theorem contacts_sub {X : Finset V} : contacts G p X b ⊆ X :=
  fun _ hz => (mem_contacts.mp hz).1

omit [DecidableRel G.Adj] in
theorem Gap.spine (h : Gap p n (ends G p n) b) (hp : Line G p n) :
    ∃ Q : Finset V, Sprout G Q ∧ Q ⊆ block p b.1 b.2 ∧ p b.1 ∈ Q ∧ p b.2 ∈ Q := by
  refine inside_sprout ?_ (block_mem le_rfl h.ord) (block_mem h.ord le_rfl)
  suffices ∀ j, b.1 ≤ j → j ≤ n → (G.induce (block p b.1 j : Set V)).Connected from
    this _ h.ord h.lt.le
  intro j hj hjn
  induction j, hj using Nat.le_induction with
  | base =>
    rw [block, Finset.Icc_self, image_singleton]
    exact one_con G (p b.1)
  | succ i hi ih =>
    have iv : insert (i+1) (Icc b.1 i) = Icc b.1 (i+1) :=
      Finset.insert_Icc_right_eq_Icc_succ (a := b.1) (b := i) (Nat.le_succ_of_le hi)
    rw [block, ← iv, image_insert]
    exact Wow190.join (ih (Nat.le_of_succ_le hjn)) (block_mem hi le_rfl) (hp.adj i hjn).symm

omit [DecidableRel G.Adj] in
theorem Gap.outside_other (ha : Gap p n (ends G p n) a) (hb : Gap p n (ends G p n) b)
    (hp : Line G p n) (hne : a ≠ b) : p a.1 ∉ block p b.1 b.2 := by
  intro hm
  obtain ⟨i, hi, he⟩ := mem_image.mp hm
  obtain ⟨hl, hr⟩ := mem_Icc.mp hi
  have hi' := hp.inj (hr.trans hb.lt.le) (ha.ord.trans ha.lt.le) he
  subst i
  exact hne (ha.eq_of_meet hb le_rfl ha.ord hl hr)

omit [DecidableRel G.Adj] in
theorem Gap.off_block (h : Gap p n (ends G p n) b) :
    Disjoint (block p b.1 b.2) (ends G p n) := by
  apply Finset.disjoint_left.mpr
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h.off j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2

omit [DecidableRel G.Adj] in
theorem Gap.contact_pair (h : Gap p n (ends G p n) b) (hp : Line G p n)
    (hne : b.1 ≠ b.2) (hx : x ∈ ends G p n) (hy : y ∈ block p b.1 b.2)
    (e : G.Adj x y) :
    (y = p b.1 ∧ ¬ G.Adj (p b.2) x) ∨ (y = p b.2 ∧ ¬ G.Adj (p b.1) x) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hil,hir⟩ := mem_Icc.mp hi
  rcases h.portal hp hx hil hir e with rfl | rfl
  · exact Or.inl ⟨rfl, fun e' => hne
      (h.unique_contact hp hx le_rfl h.ord h.ord le_rfl e e'.symm)⟩
  · exact Or.inr ⟨rfl, fun e' => hne
      (h.unique_contact hp hx le_rfl h.ord h.ord le_rfl e'.symm e)⟩

theorem Gap.contact_bound (h : Gap p n (ends G p n) b) (hp : Long G w p n)
    (hi : Stable G (ends G p n)) (ht : TreeBound G k) :
    (contacts G p (ends G p n) b).card ≤ k + 1 ∧
      ((contacts G p (ends G p n) b).card = k + 1 → b.1 = b.2) := by
  obtain ⟨Q,hQ,hsub,hu,hv⟩ := h.spine hp.toLine
  let L := contacts G p (ends G p n) b
  have hl : L ⊆ ends G p n := contacts_sub
  have hdis : Disjoint Q L := (h.off_block.mono_left hsub).mono_right hl
  have uniq : ∀ z ∈ L, ∃! v, v ∈ Q ∧ G.Adj z v := by
    intro z hz
    obtain ⟨u,hu',e⟩ : ∃ u, u ∈ Q ∧ G.Adj z u := by
      rcases (mem_contacts.mp hz).2 with e | e
      · exact ⟨_, hu, e⟩
      · exact ⟨_, hv, e⟩
    refine ⟨u, ⟨hu',e⟩, ?_⟩
    rintro v ⟨hv',e'⟩
    obtain ⟨i, si, rfl⟩ := mem_image.mp (hsub hv')
    obtain ⟨j, sj, rfl⟩ := mem_image.mp (hsub hu')
    exact congrArg p (h.unique_contact hp.toLine (hl hz) (mem_Icc.mp si).1 (mem_Icc.mp si).2
      (mem_Icc.mp sj).1 (mem_Icc.mp sj).2 e' e)
  have hb := ht _ (add_leaves hQ L hdis (fun z hz t ht' => hi z (hl hz) t (hl ht')) uniq).tree
  rw [card_union_of_disjoint hdis] at hb
  have hpos := card_pos.mpr (show Q.Nonempty from ⟨_,hu⟩)
  change L.card ≤ k + 1 ∧ (L.card = k + 1 → b.1 = b.2)
  refine ⟨by omega, fun he => ?_⟩
  by_contra hn
  have hne := hp.ne (h.ord.trans h.lt.le) h.lt.le hn
  have hh : ({p b.1, p b.2} : Finset V) ⊆ Q := insert_subset hu (singleton_subset_iff.mpr hv)
  have hn' := card_le_card hh
  rw [card_pair hne] at hn'
  omega

end Wow199

end

/- Boundary -/
section
/- A gap attaining the extra unit has only one vertex. That vertex and
   the endpoints are enclosed by the portals of the remaining gaps. -/
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {b : ℕ × ℕ} {x y w : V}

omit [Fintype V] [DecidableEq V] in
theorem mem_short {X : Finset V} (hb : b.1 = b.2) :
    x ∈ contacts G p X b ↔ x ∈ X ∧ G.Adj x (p b.1) := by
  rw [mem_contacts, hb, or_self]

omit [Fintype V] in
theorem mem_short_port (hb : b.1 = b.2) : x ∈ portals p b ↔ x = p b.1 := by
  rw [mem_portals, hb, or_self]

theorem Gap.centre (h : Gap p n (ends G p n) b) (hp : Long G w p n)
    (hi : Stable G (ends G p n)) (ht : TreeBound G k)
    (hs : k < (contacts G p (ends G p n) b).card)
    (hx : x ∈ portals p b) (e : G.Adj x y) (hy : y ∉ ends G p n) :
    ∃ v ∈ ends G p n, G.Adj v y := by
  have ha := h.contact_bound hp hi ht
  have hsz : (contacts G p (ends G p n) b).card = k+1 :=
    le_antisymm ha.1 hs
  have he := ha.2 hsz
  have ex := (mem_short_port he).mp hx
  refine Exists.imp ?_ (saturated_neighbour (S := contacts G p (ends G p n) b)
    ht (fun hm => (h.port_info hx).1 (contacts_sub hm))
    (fun v hv z hz => hi v (contacts_sub hv) z (contacts_sub hz))
    (fun v hv => ex.symm ▸ ((mem_short he).mp hv).2) hsz e (fun hm => hy (contacts_sub hm)))
  exact fun v h' => ⟨contacts_sub h'.1,h'.2⟩

theorem ordinary_cut (hp : Long G w p n) (hi : Stable G (ends G p n))
    (ht : TreeBound G k) (hcut : CutBound G k) (ho : ¬On p n y) :
    k ≤ (((gaps p n (ends G p n)).filter
      (fun b => (contacts G p (ends G p n) b).card ≤ k)).biUnion (portals p)).card := by
  let X := ends G p n
  let B := gaps p n X
  let L := contacts G p X
  let U := B.filter (fun b => k < (L b).card)
  let D := B.filter (fun b => (L b).card ≤ k)
  let S := X ∪ U.biUnion (portals p)
  let C := D.biUnion (portals p)
  have hr : Reach G p n p := .base
  have hcover : ∀ z ∈ X, ∀ v, G.Adj z v → v ∈ S ∨ v ∈ C := by
    intro z hz v e
    by_cases hv : v ∈ X
    · exact Or.inl (mem_union_left _ hv)
    obtain ⟨b,hb,hm⟩ := at_port (.ofLong hp) hz e hv
    rcases lt_or_ge k (L b).card with h | h
    · exact Or.inl (mem_union_right _ (mem_biUnion.mpr
        ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩))
    exact Or.inr (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩)
  have miss : ∀ T : Finset (ℕ × ℕ), T ⊆ B → y ∉ T.biUnion (portals p) := by
    intro T hT hy
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hy
    exact ho (((mem_gaps.mp (hT hb)).port_info h).2)
  have hyS : y ∉ S := fun h => (mem_union.mp h).elim (fun h' => ho (end_on h'))
    (miss U (filter_subset _ _))
  have hyC : y ∉ C := miss D (filter_subset _ _)
  have ha : p 0 ∈ S := mem_union_left _ hr.first
  have haC : p 0 ∉ C := by
    intro h
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    exact ((mem_gaps.mp (mem_filter.mp hb).1).port_info h).1 hr.first
  refine hcut C (closed_cut ha hyS haC hyC ?_)
  intro x hx v e
  rcases mem_union.mp hx with h | h
  · exact hcover x h v e
  by_cases hv : v ∈ X
  · exact Or.inl (mem_union_left _ hv)
  obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp h
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  obtain ⟨z,hz,ez⟩ := (mem_gaps.mp hb).centre hp hi ht hs hx' e hv
  exact hcover z hz v ez

end Wow199

end

/- Incidence -/
section
namespace Wow199

open Finset

/-- Give every row the same total weight. Taking the product of row sizes as
the common total keeps the calculation in the natural numbers. -/
private theorem gap_weighted_count {I : Type} [DecidableEq I]
    (H B : Finset I) (r : I → I → Prop) [∀ i j, Decidable (r i j)] (u : I → ℕ)
    (hrow : ∀ i ∈ H, 0 < (B.filter (r i)).card)
    (hbound : ∀ i ∈ H, ∀ j ∈ B, r i j →
      (H.filter fun a => r a j).card ≤ u j * (B.filter (r i)).card) :
    H.card ≤ ∑ j ∈ B, u j := by
  let M := fun i => B.filter (r i)
  let C := fun j => H.filter (fun i => r i j)
  let P := ∏ i ∈ H, (M i).card
  let w := fun i => ∏ a ∈ H.erase i, (M a).card
  have hP : 0 < P := prod_pos hrow
  have hweight (i : I) (hi : i ∈ H) : (M i).card * w i = P :=
    mul_prod_erase H (fun a => (M a).card) hi
  have hcolumn (j : I) (hj : j ∈ B) : (∑ i ∈ C j, w i) ≤ u j * P := by
    by_cases hC : (C j).Nonempty
    · apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hC)
      rw [mul_sum, ← Nat.nsmul_eq_mul (C j).card (u j * P), ← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hiH, hij⟩ := mem_filter.mp hi
      calc
        (C j).card * w i ≤ u j * (M i).card * w i :=
          Nat.mul_le_mul_right _ (hbound i hiH j hj hij)
        _ = u j * P := by rw [Nat.mul_assoc, hweight i hiH]
    · rw [not_nonempty_iff_eq_empty.mp hC, sum_empty]
      exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ hP
  calc
    H.card * P = ∑ _i ∈ H, P := by rw [sum_const, Nat.nsmul_eq_mul]
    _ = ∑ i ∈ H, ∑ _j ∈ M i, w i := by
      apply sum_congr rfl
      intro i hi
      rw [sum_const, Nat.nsmul_eq_mul, hweight i hi]
    _ = ∑ j ∈ B, ∑ i ∈ C j, w i :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow r
        (s := H) (t := B) (fun i _j => w i)
    _ ≤ ∑ j ∈ B, u j * P := sum_le_sum hcolumn
    _ = (∑ j ∈ B, u j) * P := (sum_mul B u P).symm

private theorem gap_degree_count {V I : Type} [DecidableEq V]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (Y : Finset V) (hY : Y ⊆ X) :
    Y.card * k ≤ ∑ i ∈ B, (Y ∩ L i).card := by
  calc
    Y.card * k = ∑ _x ∈ Y, k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ Y, (B.filter fun i => x ∈ L i).card :=
      sum_le_sum fun x hx => hdeg x (hY hx)
    _ = ∑ i ∈ B, (Y.filter fun x => x ∈ L i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => x ∈ L i)
        (s := Y) (t := B)
    _ = ∑ i ∈ B, (Y ∩ L i).card := by simp only [filter_mem_eq_inter]

private theorem gap_mark_sum {I : Type} [DecidableEq I] {S B : Finset I}
    (hs : S ⊆ B) (k : ℕ) :
    (∑ i ∈ B, if i ∈ S then k else 0) = S.card * k := by
  rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, Nat.nsmul_eq_mul]


private theorem gap_miss_small {V : Type} [DecidableEq V] (A T : Finset V) (k : ℕ)
    (hov : k ≤ T.card ∨ (A ∩ T).Nonempty → T.card + 1 ≤ 2 * (A ∩ T).card)
    (hmiss : A ∩ T = ∅) : T.card < k := by
  by_contra! h
  have hbad := hov (.inl h)
  rw [hmiss, card_empty] at hbad
  omega

/-- Bound the contacts with an arbitrary subset of the complement of a saturated
row. Every saturated row in S contributes zero. Any ordinary row gives strictness. -/
private theorem gap_outside_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hpos : ∃ i ∈ B, (L i).card ≤ k)
    (A : Finset V)
    (hov : ∀ j ∈ B, k ≤ (L j).card ∨ (A ∩ L j).Nonempty →
      (L j).card + 1 ≤ 2 * (A ∩ L j).card)
    (Y : Finset V) (hY : Y ⊆ X) (hdis : Disjoint A Y)
    (S : Finset I) (hS : S ⊆ B)
    (hsat : ∀ i ∈ S, (L i).card = k + 1)
    (hzero : ∀ i ∈ S, Disjoint (L i) Y) :
    2 * Y.card + S.card < B.card + (B.filter fun j => A ∩ L j = ∅).card := by
  let M := B.filter fun j => A ∩ L j = ∅
  let f := fun j => 2 * (Y ∩ L j).card + (if j ∈ S then k else 0)
  let g := fun j => k + (if j ∈ M then k else 0)
  have hpoint (j : I) (hj : j ∈ B) : f j + (if (L j).card ≤ k then 1 else 0) ≤ g j := by
    dsimp only [f, g]
    by_cases hs : j ∈ S
    · rw [ite_eq_left hs, disjoint_iff_inter_eq_empty.mp (hzero j hs).symm, card_empty,
        hsat j hs]
      split <;> split <;> omega
    rw [ite_eq_right hs]
    by_cases hm : j ∈ M
    · rw [ite_eq_left hm]
      have hlt := gap_miss_small A (L j) k (hov j hj) (mem_filter.mp hm).2
      have hle : (Y ∩ L j).card ≤ (L j).card := card_le_card inter_subset_right
      split <;> omega
    rw [ite_eq_right hm]
    have hne : (A ∩ L j).Nonempty := by
      by_contra hn
      exact hm (mem_filter.mpr ⟨hj, not_nonempty_iff_eq_empty.mp hn⟩)
    have hyj : Y ∩ L j ⊆ L j \ A := by
      intro x hx
      obtain ⟨hxy, hxj⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxj, disjoint_left.mp hdis.symm hxy⟩
    have hle := card_le_card hyj
    rw [card_sdiff] at hle
    have hover := hov j hj (.inr hne)
    have hhi := hcap j hj
    have hsub : (A ∩ L j).card ≤ (L j).card := card_le_card inter_subset_right
    split <;> omega
  have hsum : ∑ j ∈ B, f j < ∑ j ∈ B, g j := by
    apply sum_lt_sum
    · intro j hj
      exact le_trans (Nat.le_add_right _ _) (hpoint j hj)
    · obtain ⟨j, hj, hsmall⟩ := hpos
      refine ⟨j, hj, ?_⟩
      have hp := hpoint j hj
      rw [ite_eq_left hsmall] at hp
      exact hp
  have hmB : M ⊆ B := filter_subset _ _
  dsimp only [f, g] at hsum
  rw [sum_add_distrib, ← mul_sum, gap_mark_sum hS, sum_add_distrib, sum_const,
    Nat.nsmul_eq_mul, gap_mark_sum hmB] at hsum
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  exact lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (gap_degree_count X B L k hdeg Y hY)) _)
    hsum


theorem gap_deficit_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1) :
    k + (∑ i ∈ B, (k - (L i).card)) ≤ (B.filter fun i => (L i).card = k + 1).card := by
  let H := B.filter fun i => (L i).card = k + 1
  have hH : H ⊆ B := filter_subset _ _
  have hrow (i : I) (hi : i ∈ B) :
      (X ∩ L i).card + (k - (L i).card) = k + (if i ∈ H then 1 else 0) := by
    rw [inter_eq_right.mpr (hsub i hi)]
    by_cases hs : i ∈ H
    · rw [ite_eq_left hs, (mem_filter.mp hs).2]
      omega
    · rw [ite_eq_right hs]
      have hne : (L i).card ≠ k + 1 := fun heq => hs (mem_filter.mpr ⟨hi, heq⟩)
      have hhi := hcap i hi
      omega
  have hsum := sum_congr (s₁ := B) (s₂ := B) rfl hrow
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
    gap_mark_sum hH, Nat.mul_one] at hsum
  have h := gap_degree_count X B L k hdeg X (fun _x hx => hx)
  rw [hsize, Nat.add_mul, Nat.one_mul] at h
  change k + _ ≤ H.card
  omega


private theorem gap_pair_arithmetic {k q m a c t : ℕ}
    (hsize : q = m + 1) (hcompl : q < 2 * k + a) (hwide : 2 * k ≤ q)
    (hlocal : 2 * t + c < m + a) (hsmall : t < k) :
    c ≤ 2 * (k - t) * a := by
  have hmul := Nat.mul_le_mul_right (a - 1) (show 1 ≤ k - t by omega)
  rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at hmul
  have hma := Nat.mul_le_mul_left (k - t) (show 1 ≤ a by omega)
  rw [Nat.mul_one] at hma
  rw [Nat.mul_assoc]
  omega


/-- Incidence bound for gaps between independent rotation endpoints. -/
theorem gap_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ) (hk : 0 < k)
    (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hov : ∀ i ∈ B, (L i).card = k + 1 → ∀ j ∈ B,
      k ≤ (L j).card ∨ (L i ∩ L j).Nonempty → (L j).card + 1 ≤ 2 * (L i ∩ L j).card)
    (hpos : ∃ i ∈ B, (L i).card ≤ k) : X.card < 2 * k := by
  let H := B.filter fun i => (L i).card = k + 1
  let r := fun i j => L i ∩ L j = ∅
  let M := fun i => B.filter (r i)
  let C := fun j => H.filter (fun i => r i j)
  have hH : H ⊆ B := filter_subset _ _
  have hsat (i : I) (hi : i ∈ H) : (L i).card = k + 1 := (mem_filter.mp hi).2
  have hdef : k + (∑ i ∈ B, (k - (L i).card)) ≤ H.card :=
    gap_deficit_count X B L k hsize hsub hdeg hcap
  have hsmall (i : I) (hi : i ∈ H) (j : I) (hj : j ∈ B) (hr : r i j) :
      (L j).card < k :=
    gap_miss_small _ _ _ (hov i (hH hi) (hsat i hi) j hj) hr
  -- Count all contacts outside the row i, exempting i itself.
  have hcompl (i : I) (hi : i ∈ H) : X.card < 2 * k + (M i).card := by
    have hinc : {i} ⊆ H := singleton_subset_iff.mpr hi
    have hdis : Disjoint (L i) (X \ L i) :=
      disjoint_left.mpr fun _x hx hy => (mem_sdiff.mp hy).2 hx
    have hzero : ∀ j ∈ ({i} : Finset I), Disjoint (L j) (X \ L i) := by
      intro j hj
      rw [mem_singleton.mp hj]
      exact hdis
    have hcount : 2 * (X \ L i).card + ({i} : Finset I).card < B.card + (M i).card :=
      gap_outside_count X B L k hdeg hcap hpos (L i)
        (hov i (hH hi) (hsat i hi)) (X \ L i) sdiff_subset hdis {i}
        (Subset.trans hinc hH) (fun j hj => hsat j (hinc hj)) hzero
    rw [card_singleton] at hcount
    have hs := card_sdiff_add_card_eq_card (hsub i (hH hi))
    rw [hsat i hi] at hs
    omega
  have hh : H.card < 2 * k := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < H.card by omega)
    have hmi : M i ⊆ B \ H := by
      intro j hj
      obtain ⟨hjB, hr⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨hjB, fun hjH => ?_⟩
      have ht := hsmall i hi j hjB hr
      rw [hsat j hjH] at ht
      omega
    have hm := card_le_card hmi
    have hs := card_sdiff_add_card_eq_card hH
    have hc := hcompl i hi
    omega
  by_contra! hwide
  have hrow (i : I) (hi : i ∈ H) : 0 < (M i).card := by
    have hc := hcompl i hi
    omega
  -- Restrict to the missed row j and exempt every saturated row missing j.
  have hpair (i : I) (hi : i ∈ H) (j : I) (hj : j ∈ B) (hr : r i j) :
      (C j).card ≤ 2 * (k - (L j).card) * (M i).card := by
    have hcH : C j ⊆ H := filter_subset _ _
    have hzero (a : I) (ha : a ∈ C j) : Disjoint (L a) (L j) :=
      disjoint_iff_inter_eq_empty.mpr (mem_filter.mp ha).2
    have hlocal : 2 * (L j).card + (C j).card < B.card + (M i).card :=
      gap_outside_count X B L k hdeg hcap hpos (L i)
        (hov i (hH hi) (hsat i hi)) (L j) (hsub j hj)
        (disjoint_iff_inter_eq_empty.mpr hr) (C j)
        (Subset.trans hcH hH) (fun a ha => hsat a (hcH ha)) hzero
    exact gap_pair_arithmetic hsize (hcompl i hi) hwide hlocal (hsmall i hi j hj hr)
  have hw := gap_weighted_count H B r (fun j => 2 * (k - (L j).card)) hrow hpair
  rw [← mul_sum] at hw
  omega

end Wow199

end

/- EndCount -/
section
namespace Wow199

open Finset

/-- The ordinary gaps must have enough ends to separate the endpoints from
the exterior, but a second end always costs at least one incidence. -/
theorem portal_count {V I W : Type} [DecidableEq V] [DecidableEq I] [DecidableEq W]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (P : I → Finset W) (k : ℕ)
    (hk : 0 < k) (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hov : ∀ i ∈ B, (L i).card = k + 1 → ∀ j ∈ B,
      k ≤ (L j).card ∨ (L i ∩ L j).Nonempty → (L j).card + 1 ≤ 2 * (L i ∩ L j).card)
    (hcut : k ≤ ((B.filter fun i => (L i).card ≤ k).biUnion P).card)
    (hports : ∀ i ∈ B, (P i).card ≤ 2)
    (hlong : X.card < 2 * k → ∀ i ∈ B, 2 ≤ (P i).card → (L i).card < k) : False := by
  let Q := B.filter fun i => (L i).card ≤ k
  have hpos : ∃ i ∈ B, (L i).card ≤ k := by
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le hk hcut)
    obtain ⟨i, hi, _⟩ := mem_biUnion.mp hx
    exact ⟨i, mem_filter.mp hi⟩
  have hshort := gap_count X B L k hk hsize hsub hdeg hcap hov hpos
  have hdef := gap_deficit_count X B L k hsize hsub hdeg hcap
  -- Charge one unit for a saturated gap and its number of ends for an ordinary gap.
  -- Each gap pays at most one plus its deficit.
  have htotal : k + (B.filter fun i => (L i).card = k + 1).card ≤
      B.card + ∑ i ∈ B, (k - (L i).card) := by
    have hportsum : k ≤ ∑ i ∈ Q, (P i).card := le_trans hcut card_biUnion_le
    apply le_trans (Nat.add_le_add_right hportsum _)
    unfold Q
    rw [sum_filter, card_eq_sum_ones (B.filter _), sum_filter, ← sum_add_distrib,
      card_eq_sum_ones B, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp := hports i hi
    have hc := hcap i hi
    have hl := hlong hshort i hi
    split <;> split <;> omega
  omega

end Wow199

end

/- LongOverlap -/
section
namespace Wow199

open SimpleGraph Finset WowRadius84

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- Two induced trees joined by a single edge again form an induced tree.
Induction on the last insertion allows either endpoint to be the root. -/
theorem join_sprouts {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z) {a b : V} (ha : a ∈ T) (hb : b ∈ Z) (e : G.Adj a b)
    (hu : ∀ v ∈ T, ∀ w ∈ Z, G.Adj v w → v = a ∧ w = b) : Sprout G (Z ∪ T) := by
  induction hT generalizing a b Z with
  | start x =>
    obtain rfl := mem_singleton.mp ha
    rw [union_singleton]
    exact .grow hZ _ b (disjoint_left.mp hd (mem_singleton_self _)) hb e
      (fun c hc ec => (hu _ (mem_singleton_self _) c hc ec).2)
  | @grow T _ x y hx hy ex only ih =>
    have ht : Disjoint T Z := hd.mono_left (subset_insert x T)
    have hxZ := disjoint_left.mp hd (mem_insert_self _ _)
    rcases mem_insert.mp ha with rfl | ha'
    · have hZ' := Sprout.grow hZ a b hxZ hb e
        (fun c hc ec => (hu _ (mem_insert_self _ _) c hc ec).2)
      rw [union_insert, ← insert_union]
      refine ih hZ' (disjoint_insert_right.mpr ⟨hx, ht⟩) hy (mem_insert_self _ _) ex.symm ?_
      intro v hv w hw ew
      rcases mem_insert.mp hw with rfl | h
      · exact ⟨only v hv ew.symm, rfl⟩
      · exact (hx ((hu v (mem_insert_of_mem hv) w h ew).1 ▸ hv)).elim
    · have hT' := ih hZ ht ha' hb e (fun v hv => hu v (mem_insert_of_mem hv))
      rw [union_insert]
      refine .grow hT' x y (fun h => (mem_union.mp h).elim hxZ hx) (mem_union_right _ hy) ex ?_
      intro v hv ev
      rcases mem_union.mp hv with h | h
      · exact (hx ((hu x (mem_insert_self _ _) v h ev).1.symm ▸ ha')).elim
      · exact only v h ev

/-- Split a tree into two classes, each of which can be attached to Z.
An inserted vertex which touches Z takes the opposite class of its parent.
Other inserted vertices take the same class. -/
theorem split_sprout {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z)
    (hu : ∀ a ∈ T, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b) :
    ∃ R S : Finset V, R ∪ S = T ∧ Disjoint R S ∧ Sprout G (Z ∪ R) ∧ Sprout G (Z ∪ S) := by
  induction hT with
  | start x =>
    obtain ⟨a, ha, b, hb, e⟩ := hsee
    have hT := join_sprouts (Sprout.start x) hZ hd ha hb e (by
      intro v hv w hw ew
      obtain rfl := (mem_singleton.mp hv).trans (mem_singleton.mp ha).symm
      exact ⟨rfl, hu _ ha w hw b hb ew e⟩)
    exact ⟨{x}, ∅, union_empty _, disjoint_empty_right _, hT, by rwa [union_empty]⟩
  | @grow T hT x y hx hy ex only ih =>
    have ht : Disjoint T Z := hd.mono_left (subset_insert x T)
    have hxZ := disjoint_left.mp hd (mem_insert_self _ _)
    by_cases h : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b
    · obtain ⟨R, S, heq, hdis, hR, hS⟩ := ih ht (fun a h => hu a (mem_insert_of_mem h)) h
      have extend : ∀ L ⊆ T, Sprout G (Z ∪ L) →
          ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ L) → Sprout G (Z ∪ insert x L) := by
        intro L hL hspr hiff
        rw [union_insert]
        have hx' : x ∉ Z ∪ L := fun h' => (mem_union.mp h').elim hxZ (fun h'' => hx (hL h''))
        by_cases hyL : y ∈ L
        · refine .grow hspr x y hx' (mem_union_right _ hyL) ex ?_
          intro v hv ev
          rcases mem_union.mp hv with h | h
          · exact (hiff.mp ⟨v, h, ev⟩ hyL).elim
          · exact only v (hL h) ev
        · obtain ⟨w, hw, ew⟩ := hiff.mpr hyL
          refine .grow hspr x w hx' (mem_union_left _ hw) ew ?_
          intro v hv ev
          rcases mem_union.mp hv with h | h
          · exact hu x (mem_insert_self _ _) v h w hw ev ew
          · exact (hyL (only v (hL h) ev ▸ h)).elim
      have hr : R ⊆ T := heq ▸ (show R ⊆ R ∪ S from subset_union_left)
      have hs : S ⊆ T := heq ▸ (show S ⊆ R ∪ S from subset_union_right)
      have hiff : ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ R) ∨ ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ S) := by
        have hy' : y ∈ R ∪ S := heq.symm ▸ hy
        rcases mem_union.mp hy' with hyr | hys
        · have hys := disjoint_left.mp hdis hyr
          by_cases e : ∃ w ∈ Z, G.Adj x w
          · exact .inr (iff_of_true e hys)
          · exact .inl (iff_of_false e (not_not.mpr hyr))
        · have hyr := disjoint_right.mp hdis hys
          by_cases e : ∃ w ∈ Z, G.Adj x w
          · exact .inl (iff_of_true e hyr)
          · exact .inr (iff_of_false e (not_not.mpr hys))
      rcases hiff with h | h
      · exact ⟨insert x R, S, by rw [insert_union, heq],
          disjoint_insert_left.mpr ⟨fun h' => hx (hs h'), hdis⟩, extend R hr hR h, hS⟩
      · exact ⟨R, insert x S, by rw [union_insert, heq],
          disjoint_insert_right.mpr ⟨fun h' => hx (hr h'), hdis⟩, hR, extend S hs hS h⟩
    · obtain ⟨a, ha, b, hb, e⟩ := hsee
      have hax : a = x := (mem_insert.mp ha).resolve_right (fun h' => h ⟨a, h', b, hb, e⟩)
      subst a
      have ht' := join_sprouts (Sprout.grow hT x y hx hy ex only) hZ hd ha hb e (by
        intro v hv w hw ew
        have hvx : v = x := (mem_insert.mp hv).resolve_right (fun h' => h ⟨v, h', w, hw, ew⟩)
        subst v
        exact ⟨rfl, hu x ha w hw b hb ew e⟩)
      exact ⟨_, ∅, union_empty _, disjoint_empty_right _, ht', by rwa [union_empty]⟩

theorem keep_half {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z)
    (hu : ∀ a ∈ T, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b) :
    ∃ R ⊆ T, T.card ≤ 2 * R.card ∧ Sprout G (Z ∪ R) := by
  obtain ⟨R, S, heq, hdis, hR, hS⟩ := split_sprout hT hZ hd hu hsee
  subst T
  rw [card_union_of_disjoint hdis]
  by_cases h : R.card ≤ S.card
  · exact ⟨S, subset_union_right, by omega, hS⟩
  · exact ⟨R, subset_union_left, by omega, hR⟩

/-- The orders of disjoint anticomplete induced trees have sum at most
twice the induced tree bound minus two. -/
theorem separated_sprouts_bound {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    {U W : Finset V} (hU : Sprout G U) (hW : Sprout G W) (hd : Disjoint U W)
    (hanti : ∀ a ∈ U, ∀ b ∈ W, ¬ G.Adj a b) :
    U.card + W.card ≤ 2 * k + 2 := by
  obtain ⟨u, hu⟩ := hU.inhabited
  obtain ⟨w, hw⟩ := hW.inhabited
  obtain ⟨p⟩ := hc.preconnected u w
  obtain ⟨Z, hZ, hdZ, hnZ, hvU, hvW⟩ := star_bridge p U W hu hw hd hanti
  have hUZ : Disjoint U Z := hdZ.mono_left subset_union_left
  have hWZ : Disjoint W Z := hdZ.mono_left subset_union_right
  obtain ⟨R, hr, hR, htR⟩ := keep_half hU hZ hUZ (fun a h => hnZ a (mem_union_left _ h)) hvU
  have hWR : Disjoint W (Z ∪ R) := disjoint_union_right.mpr ⟨hWZ, hd.symm.mono_right hr⟩
  have hz : ∀ a ∈ W, ∀ b ∈ Z ∪ R, G.Adj a b → b ∈ Z :=
    fun a ha b hb e => (mem_union.mp hb).resolve_right (fun h => hanti b (hr h) a ha e.symm)
  obtain ⟨a, ha, b, hb, e⟩ := hvW
  obtain ⟨S, hs, hS, htS⟩ := keep_half hW htR hWR
    (fun v hv i hi j hj ei ej => hnZ v (mem_union_right _ hv)
      i (hz v hv i hi ei) j (hz v hv j hj ej) ei ej)
    ⟨a, ha, b, mem_union_left _ hb, e⟩
  have hsize := ht _ htS.tree
  rw [card_union_of_disjoint (hWR.symm.mono_right hs),
    card_union_of_disjoint (hUZ.symm.mono_right hr)] at hsize
  have hp := card_pos.mpr hZ.inhabited
  omega

/-- A contact with Q suffices to reach any chosen port through some
subset of Q, even if the center has several neighbors there. -/
private theorem port_piece {Q : Finset V} {x y : V} (hQ : Sprout G Q)
    (hx : x ∉ Q) (hy : y ∈ Q) (hcontact : ∃ v ∈ Q, G.Adj x v) :
    ∃ R ⊆ Q, y ∈ R ∧ Sprout G (insert x R) := by
  obtain ⟨v, hv, e⟩ := hcontact
  let U := insert x Q
  have hcon : (G.induce (U : Set V)).Connected := by
    have hpair := (Sprout.start (G := G) x).connected
    have hc := connected_induce_union hpair.preconnected hQ.connected.preconnected
      (show x ∈ (({x} : Finset V) : Set V) from mem_singleton_self _)
      (show v ∈ (Q : Set V) from hv) e
    rw [← Finset.coe_union, singleton_union] at hc
    exact hc
  let a : (U : Set V) := ⟨x, mem_insert_self _ _⟩
  let b : (U : Set V) := ⟨y, mem_insert_of_mem hy⟩
  obtain ⟨p, hp⟩ := hcon.exists_walk_length_eq_dist a b
  obtain ⟨T, hT, ha, hb, _, _⟩ := WowRadius84.shortest hcon p hp
  let S := T.image Subtype.val
  have hxS : x ∈ S := mem_image_of_mem _ ha
  have hyS : y ∈ S := mem_image_of_mem _ hb
  refine ⟨S.erase x, ?_, mem_erase.mpr ⟨fun h => hx (h ▸ hy), hyS⟩, ?_⟩
  · intro z hz
    obtain ⟨hne, h⟩ := mem_erase.mp hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact (mem_insert.mp w.property).resolve_left hne
  · rw [insert_erase hxS]
    exact hT.lift

/-- The center and a piece of the gap are joined, possibly by a common
leaf. Attach all leaves belonging to just one of the two sides. -/
private theorem piece_bound {A B Q T : Finset V} {x : V} {k : ℕ}
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxQ : x ∉ Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v)
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w) (hs : A.card = k + 1)
    (hT : Sprout G T) (hxt : x ∈ T) (hqt : Q ⊆ T)
    (hsub : T ⊆ insert x (Q ∪ (A ∩ B))) :
    B.card + Q.card ≤ 2 * (A ∩ B).card := by
  let L := (A ∪ B) \ (A ∩ B)
  have hl : L ⊆ A ∪ B := sdiff_subset
  have hdis : Disjoint T L := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    rcases mem_insert.mp (hsub hw) with h | h
    · exact hx (h ▸ hl hw')
    · exact (mem_union.mp h).elim (fun h' => disjoint_left.mp hd h' (hl hw'))
        (mem_sdiff.mp hw').2
  have huL : ∀ w ∈ L, ∃! v, v ∈ T ∧ G.Adj w v := by
    intro w hw
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hw
    have only : ∀ v ∈ T, G.Adj w v → v = x ∨ v ∈ Q := by
      intro v hv e
      rcases mem_insert.mp (hsub hv) with h | h
      · exact .inl h
      exact .inr ((mem_union.mp h).resolve_right
        (fun h' => hi _ hm _ (mem_union_left _ (mem_inter.mp h').1) e))
    rcases mem_union.mp hm with h | h
    · refine ⟨x, ⟨hxt, ((ha w hm).mpr h).symm⟩, ?_⟩
      rintro v ⟨hv, e⟩
      exact (only v hv e).resolve_right (fun h' => hn
        (mem_inter.mpr ⟨h, (hb w hm).mp ⟨v, h', e⟩⟩))
    · obtain ⟨u, hu', eu⟩ := (hb w hm).mpr h
      refine ⟨u, ⟨hqt hu', eu⟩, ?_⟩
      rintro v ⟨hv, e⟩
      have hv' := (only v hv e).resolve_left
        (fun he => hn (mem_inter.mpr ⟨(ha w hm).mp (he ▸ e.symm), h⟩))
      exact hu w hm v hv' u hu' e eu
  have hsize := ht _ (add_leaves hT L hdis (fun v hv w hw => hi v (hl hv) w (hl hw)) huL).tree
  rw [card_union_of_disjoint hdis] at hsize
  have htn := card_le_card (insert_subset hxt hqt)
  rw [card_insert_of_notMem hxQ] at htn
  have hdiff : (A ∪ B).card ≤ L.card + (A ∩ B).card := card_le_card_sdiff_add_card
  have heq := card_union_add_card_inter A B
  omega

/-- Without direct contact, use a common leaf as the bridge. If even that
is impossible, the two complete trees violate the separation bound. -/
private theorem missed_piece {A B Q : Finset V} {x : V} {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxQ : x ∉ Q) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v)
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w) (hs : A.card = k + 1)
    (hh : k ≤ B.card ∨ (A ∩ B).Nonempty)
    (hmiss : ¬ ∃ v ∈ Q, G.Adj x v) :
    B.card + Q.card ≤ 2 * (A ∩ B).card := by
  by_cases h : (A ∩ B).Nonempty
  · obtain ⟨w, hw⟩ := h
    obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
    have hm : w ∈ A ∪ B := mem_union_left _ hwA
    obtain ⟨v, hv, e⟩ := (hb w hm).mpr hwB
    have h₁ := Sprout.grow hQ w v (disjoint_right.mp hd hm) hv e
      (fun u h e' => hu w hm u h v hv e' e)
    have h₂ := Sprout.grow h₁ x w
      (fun h => (mem_insert.mp h).elim (fun h' => hx (h'.symm ▸ hm)) hxQ)
      (mem_insert_self _ _) ((ha w hm).mpr hwA)
      (fun u h e' => (mem_insert.mp h).resolve_right (fun h' => hmiss ⟨u, h', e'⟩))
    exact piece_bound ht hxQ hx hd ha hb hu hi hs h₂ (mem_insert_self _ _)
      ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset_insert _ (insert_subset (mem_union_right _ hw) subset_union_left))
  have hk := hh.resolve_right h
  have hAB : Disjoint A B := Finset.disjoint_left.mpr
    (fun w hA hB => h ⟨w, mem_inter.mpr ⟨hA, hB⟩⟩)
  have hxA : x ∉ A := fun h => hx (mem_union_left _ h)
  have hxB : x ∉ B := fun h => hx (mem_union_right _ h)
  have hQB : Disjoint Q B := hd.mono_right subset_union_right
  have hU : Sprout G (insert x A) := by
    rw [← singleton_union]
    refine add_leaves (.start x) A (disjoint_singleton_left.mpr hxA)
      (fun a ha b hb => hi a (mem_union_left _ ha) b (mem_union_left _ hb)) ?_
    intro a hA
    exact ⟨x, ⟨mem_singleton_self _, ((ha a (mem_union_left _ hA)).mpr hA).symm⟩,
      fun _ h' => mem_singleton.mp h'.1⟩
  have hW : Sprout G (Q ∪ B) := by
    refine add_leaves hQ B hQB
      (fun a ha b hb => hi a (mem_union_right _ ha) b (mem_union_right _ hb)) ?_
    intro b hB
    have hm : b ∈ A ∪ B := mem_union_right _ hB
    obtain ⟨u, hq, e⟩ := (hb b hm).mpr hB
    exact ⟨u, ⟨hq, e⟩, fun v h => hu b hm v h.1 u hq h.2 e⟩
  have hd' : Disjoint (insert x A) (Q ∪ B) := disjoint_insert_left.mpr
    ⟨fun h => (mem_union.mp h).elim hxQ hxB,
      disjoint_union_right.mpr ⟨(hd.mono_right subset_union_left).symm, hAB⟩⟩
  have hanti : ∀ a ∈ insert x A, ∀ b ∈ Q ∪ B, ¬ G.Adj a b := by
    intro a hA b hB e
    rcases mem_insert.mp hA with rfl | hA <;> rcases mem_union.mp hB with hB | hB
    · exact hmiss ⟨b, hB, e⟩
    · exact disjoint_left.mp hAB ((ha b (mem_union_right _ hB)).mp e) hB
    · exact disjoint_left.mp hAB hA ((hb a (mem_union_left _ hA)).mp ⟨b, hB, e⟩)
    · exact hi _ (mem_union_left _ hA) _ (mem_union_right _ hB) e
  have hsize := separated_sprouts_bound hc ht hU hW hd' hanti
  rw [card_insert_of_notMem hxA, card_union_of_disjoint hQB] at hsize
  have hp := card_pos.mpr hQ.inhabited
  omega

end

/-- With two distinct ports the stronger bound with an extra two holds.
If one connecting piece includes both ports, it carries every leaf. If not,
the two pieces carry disjoint sets of leaves covering B. -/
theorem long_overlap_two {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B Q : Finset V) (x y z : V) (hxQ : x ∉ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hyz : y ≠ z) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (G.Adj y w ∨ G.Adj z w) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ v ∈ Q, G.Adj w v →
      (v = y ∧ ¬ G.Adj z w) ∨ (v = z ∧ ¬ G.Adj y w))
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 2 ≤ 2 * (A ∩ B).card := by
  classical
  have hcard : ∀ R : Finset V, y ∈ R → z ∈ R → 2 ≤ R.card := by
    intro R h₁ h₂
    have h := card_le_card (insert_subset h₁ (singleton_subset_iff.mpr h₂))
    rwa [card_insert_of_notMem (fun h' => hyz (mem_singleton.mp h')), card_singleton] at h
  have hb' : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B := by
    intro w hw
    rw [← hb w hw]
    constructor
    · rintro ⟨v, hv, e⟩
      rcases hu w hw v hv e with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl e.symm
      · exact .inr e.symm
    · rintro (e | e)
      · exact ⟨y, hy, e.symm⟩
      · exact ⟨z, hz, e.symm⟩
  have hu' : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v := by
    intro w hw u hU v hV eu ev
    rcases hu w hw u hU eu with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;>
      rcases hu w hw v hV ev with ⟨h₂, _⟩ | ⟨h₂, _⟩
    · exact h₁.trans h₂.symm
    · exact (h (h₂ ▸ ev.symm)).elim
    · exact (h (h₂ ▸ ev.symm)).elim
    · exact h₁.trans h₂.symm
  by_cases he : ∃ v ∈ Q, G.Adj x v
  case neg =>
    have hsize := missed_piece hc ht hxQ hQ hx hd ha hb' hu' hi hs hh he
    have := hcard Q hy hz
    omega
  let leaves := fun R : Finset V => B.filter (fun w => ∃ v ∈ R, G.Adj w v)
  have hbound : ∀ R ⊆ Q, Sprout G (insert x R) →
      (leaves R).card + R.card ≤ 2 * (A ∩ leaves R).card := by
    intro R hr hR
    have sub : A ∪ leaves R ⊆ A ∪ B := union_subset_union (Subset.refl _) (filter_subset _ _)
    have hl : ∀ w ∈ A ∪ leaves R, (∃ v ∈ R, G.Adj w v) ↔ w ∈ leaves R := by
      intro w hw
      constructor
      · rintro ⟨v, hv, e⟩
        exact mem_filter.mpr ⟨(hb' w (sub hw)).mp ⟨v, hr hv, e⟩, v, hv, e⟩
      · exact fun h => (mem_filter.mp h).2
    exact piece_bound ht (fun h => hxQ (hr h)) (fun h => hx (sub h))
      ((hd.mono_left hr).mono_right sub) (fun w h => ha w (sub h)) hl
      (fun w h u h' v h'' => hu' w (sub h) u (hr h') v (hr h''))
      (fun v h w h' => hi v (sub h) w (sub h')) hs hR (mem_insert_self _ _)
      (subset_insert _ _) (insert_subset_insert _ subset_union_left)
  have full : ∀ R ⊆ Q, Sprout G (insert x R) → y ∈ R → z ∈ R →
      B.card + 2 ≤ 2 * (A ∩ B).card := by
    intro R hr hR hy' hz'
    have hfull : leaves R = B := by
      apply filter_eq_self.mpr
      intro w hw
      rcases (hb w (mem_union_right _ hw)).mpr hw with e | e
      · exact ⟨y, hy', e.symm⟩
      · exact ⟨z, hz', e.symm⟩
    have hn := hbound R hr hR
    rw [hfull] at hn
    have := hcard R hy' hz'
    omega
  obtain ⟨R, hr, hyr, hR⟩ := port_piece hQ hxQ hy he
  obtain ⟨S, hsq, hzs, hS⟩ := port_piece hQ hxQ hz he
  by_cases hzr : z ∈ R
  · exact full R hr hR hyr hzr
  by_cases hys : y ∈ S
  · exact full S hsq hS hys hzs
  have hcover : leaves R ∪ leaves S = B := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro w hw
    rcases (hb w (mem_union_right _ hw)).mpr hw with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, y, hyr, e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, z, hzs, e.symm⟩)
  have hdis : Disjoint (leaves R) (leaves S) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hB, u, huR, eu⟩ := mem_filter.mp hw
    obtain ⟨_, v, hvS, ev⟩ := mem_filter.mp hw'
    have hm : w ∈ A ∪ B := mem_union_right _ hB
    have huv := hu' w hm u (hr huR) v (hsq hvS) eu ev
    subst v
    rcases hu w hm u (hr huR) eu with ⟨h, _⟩ | ⟨h, _⟩
    · exact hys (h ▸ hvS)
    · exact hzr (h ▸ huR)
  have hsum := card_union_of_disjoint hdis
  rw [hcover] at hsum
  have hint : (A ∩ B).card = (A ∩ leaves R).card + (A ∩ leaves S).card := by
    rw [← card_union_of_disjoint ((hdis.mono_left inter_subset_right).mono_right inter_subset_right),
      ← Finset.inter_union_distrib_left, hcover]
  have hnR := hbound R hr hR
  have hnS := hbound S hsq hS
  have hpR := card_pos.mpr (show R.Nonempty from ⟨y, hyr⟩)
  have hpS := card_pos.mpr (show S.Nonempty from ⟨z, hzs⟩)
  omega

theorem long_overlap {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B Q : Finset V) (x y z : V) (hxQ : x ∉ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hyz : y ≠ z) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (G.Adj y w ∨ G.Adj z w) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ v ∈ Q, G.Adj w v →
      (v = y ∧ ¬ G.Adj z w) ∨ (v = z ∧ ¬ G.Adj y w))
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 1 ≤ 2 * (A ∩ B).card := by
  have h := long_overlap_two hc ht A B Q x y z hxQ hy hz hyz hQ hx hd ha hb hu hi hs hh
  omega

end Wow199

end

/- Independent -/
section
/- Rotation proof for Written on the Wall II, problem 199.
   Follow Jakob Schw's gap count for split graphs and the overlap
   approach of n1ghtr1der365. The count of disjoint pairs and the
   orientation argument apply at arbitrary connectivity.
   https://github.com/jakobschw17/wowii-199-split/blob/main/ROTATIONS.md
   https://github.com/n1ghtr1der365/wowii-199/blob/main/PROOFS.md -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {a b : ℕ × ℕ} {w u : V}

theorem Gap.overlap (ha : Gap p n (ends G p n) a) (hb : Gap p n (ends G p n) b)
    (hc : G.Connected) (hp : Long G w p n) (ht : TreeBound G k)
    (hi : Stable G (ends G p n))
    (hs : (contacts G p (ends G p n) a).card = k + 1)
    (hh : k ≤ (contacts G p (ends G p n) b).card ∨
      (contacts G p (ends G p n) a ∩ contacts G p (ends G p n) b).Nonempty) :
    (contacts G p (ends G p n) b).card + 1 ≤
      2 * (contacts G p (ends G p n) a ∩ contacts G p (ends G p n) b).card := by
  by_cases heq : a = b
  · subst b
    rw [inter_self, hs]
    omega
  let X := ends G p n
  let A := contacts G p X a
  let B := contacts G p X b
  have sub : A ∪ B ⊆ X := union_subset contacts_sub contacts_sub
  have hstable : ∀ v ∈ A ∪ B, ∀ z ∈ A ∪ B, ¬G.Adj v z :=
    fun v hv z hz => hi v (sub hv) z (sub hz)
  have ax := (ha.contact_bound hp hi ht).2 hs
  have hout : p a.1 ∉ A ∪ B := fun hm => ha.off _ le_rfl ha.ord (sub hm)
  have mask : ∀ z ∈ A ∪ B, G.Adj (p a.1) z ↔ z ∈ A := by
    intro z hz
    rw [adj_comm, show A = contacts G p X a from rfl, mem_short ax, and_iff_right (sub hz)]
  have non := ha.outside_other hb hp.toLine heq
  by_cases hsingle : b.1 = b.2
  · have hne : p a.1 ≠ p b.1 := fun h => non (h.symm ▸ block_mem le_rfl hb.ord)
    have hbo : p b.1 ∉ A ∪ B := fun hm => hb.off _ le_rfl hb.ord (sub hm)
    refine star_overlap hc ht A B (p a.1) (p b.1) hne hout hbo mask ?_ hstable hs hh
    intro z hz
    rw [adj_comm, show B = contacts G p X b from rfl, mem_short hsingle, and_iff_right (sub hz)]
  obtain ⟨Q,hQ,hsub,hy,hz⟩ := hb.spine hp.toLine
  have hne := hp.ne (hb.ord.trans hb.lt.le) hb.lt.le hsingle
  have hd := (hb.off_block.mono_left hsub).mono_right sub
  refine long_overlap hc ht A B Q (p a.1) (p b.1) (p b.2)
    (fun hm => non (hsub hm)) hy hz hne hQ hout hd mask ?_ ?_ hstable hs hh
  · intro z h
    rw [adj_comm (u := p b.1), adj_comm (u := p b.2),
      show B = contacts G p X b from rfl, mem_contacts, and_iff_right (sub h)]
  · exact fun z h v hv e => hb.contact_pair hp.toLine hsingle (sub h) (hsub hv) e

/-- If a longest path through a specified vertex misses a vertex, two
    vertices reachable as endpoints (possibly in different orderings)
    must be adjacent. -/
theorem endpoint_edge (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hp : Long G w p n)
    (ho : ¬ On p n u) :
    ∃ x ∈ ends G p n, ∃ y ∈ ends G p n, G.Adj x y := by
  by_contra! h
  have hd : ∀ z ∈ ends G p n, k ≤ G.degree z := fun z _ => hs.degree z
  refine portal_count (ends G p n) (gaps p n (ends G p n))
    (contacts G p (ends G p n)) (portals p) k hk (gap_size hp h)
    (fun _ _ => contacts_sub) (fun z hz => (hs.degree z).trans (degree_via_gaps hp h hz))
    (fun b hb => ((mem_gaps.mp hb).contact_bound hp h ht).1)
    (fun a ha ha' b hb hb' => (mem_gaps.mp ha).overlap (mem_gaps.mp hb) hc hp ht h ha' hb')
    (ordinary_cut hp h ht hs ho) ?_ ?_
  · intro b _
    by_cases he : p b.1 = p b.2
    · simp [portals, he]
    · exact (card_pair he).le
  · intro hm b hb hsz
    have g := mem_gaps.mp hb
    have hne : b.1 < b.2 := lt_of_le_of_ne g.ord (by
      intro he
      simp [portals, he] at hsz)
    exact g.few_contacts hp hne hd hm

end Wow199

end

/- Obstruction -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {w x y z u : V} {n k : ℕ} {p q : ℕ → V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Reach.not_joint (hr : Reach G p n q) (hc : G.Connected)
    (hp : Long G w p n) (ho : ¬On p n u) : ¬ G.Adj (q 0) (q n) :=
  hr.separate hc (.ofLong hp) ho

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Sealed.end_avoids (hp : Sealed G p n) (ho : ¬ On p n u) (hx : x ∈ ends G p n) :
    ¬ G.Adj u x := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp hx
  exact fun e => ho (hr.stays hp e.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem end_avoids (hp : Long G w p n) (ho : ¬ On p n u) (hx : x ∈ ends G p n) :
    ¬ G.Adj u x := (Sealed.ofLong hp).end_avoids ho hx

theorem fan_lower (hc : G.Connected) (hs : CutBound G k)
    (hp : Long G w p n) (ho : ¬ On p n u) (hx : x ∈ ends G p n) :
    ((ends G p n).filter (G.Adj x)).card + 1 + k ≤ (ends G p n).card := by
  let X := ends G p n
  let F := X.filter (G.Adj x)
  have ne : x ∉ F := fun h => (mem_filter.mp h).2.ne rfl
  rw [← show (insert x F).card = ((ends G p n).filter (G.Adj x)).card + 1 from
    card_insert_of_notMem ne]
  have sub : insert x F ⊆ X := insert_subset hx (filter_subset _ _)
  obtain ⟨q,hq,he⟩ := mem_ends.mp hx
  have hn := (Sealed.ofLong hp).pos hc ho
  refine endpoint_fan (hq.long hp) (hs.degree (q n)) (fun _ h => hq.next_mem h) sub ?_
  intro j hj ej hm
  obtain ⟨r,hr,hr0,hrn⟩ := hq.roll hj ej
  have e0 := hr0.trans he
  rcases mem_insert.mp hm with h | h
  · exact (hr.long hp).ne (Nat.zero_le _) le_rfl hn.ne (e0.trans (hrn.trans h).symm)
  · apply hr.not_joint hc hp ho
    rw [e0, hrn]
    exact (mem_filter.mp h).2

theorem many_ends (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    k + 2 ≤ (ends G p n).card := by
  obtain ⟨x,hx,y,hy,e⟩ := endpoint_edge hc hk hs ht hp ho
  have c := fan_lower hc hs hp ho hx
  have h' : 0 < ((ends G p n).filter (G.Adj x)).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
  omega

theorem order_lower (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    2 * k + 3 ≤ Fintype.card V := by
  let F := insert u (G.neighborFinset u)
  have dis : Disjoint (ends G p n) F := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    rcases mem_insert.mp h with rfl | hm
    · exact ho (end_on hx)
    · exact end_avoids hp ho hx (Wow190.edge hm)
  have hu := card_le_univ (ends G p n ∪ F)
  rw [card_union_of_disjoint dis, show F.card = G.degree u + 1 by
    simp only [F, card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]] at hu
  have := many_ends hc hk hs ht hp ho
  have := hs.degree u
  omega

/-- Data forced at every vertex of a putative counterexample. -/
structure Barrier (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (w : V) (p : ℕ → V) (n : ℕ) (u : V) : Prop where
  path : Long G w p n
  outside : ¬ On p n u
  adjacent : ∃ x ∈ ends G p n, ∃ y ∈ ends G p n, G.Adj x y
  separate : ∀ q, Reach G p n q → ¬ G.Adj (q 0) (q n)
  anticomplete : ∀ z, ¬ On p n z → ∀ x ∈ ends G p n, ¬G.Adj z x
  width : k + 2 ≤ (ends G p n).card
  fan : ∀ x ∈ ends G p n, ((ends G p n).filter (G.Adj x)).card + 1 + k ≤
    (ends G p n).card

theorem barrier_at (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hn : ¬Trace G) (w : V) :
    ∃ p n u, Barrier G k w p n u := by
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  obtain ⟨u, ho⟩ : ∃ u, ¬On p n u := by
    by_contra! h
    exact hn (hp.toLine.ham h)
  exact ⟨p,n,u,hp,ho,endpoint_edge hc hk hs ht hp ho,
    fun _ h => h.not_joint hc hp ho,
    fun _ h _ => end_avoids hp h, many_ends hc hk hs ht hp ho,
    fun _ => fan_lower hc hs hp ho⟩

end Wow199

end

/- Small -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
  {x y z u w : V} {p : ℕ → V} {n : ℕ}

omit [Fintype V] in
theorem common_at_one (hc : G.Connected) (ht : TreeBound G 1) (hn : x ≠ y)
    (he : ¬G.Adj x y) : ∃ v, G.Adj x v ∧ G.Adj y v := by
  obtain ⟨T,hT,hsize⟩ := WowRadius84.segment hc x y
  have hb := ht _ hT.tree
  have h0 : G.dist x y ≠ 0 := fun h => hn (hc.dist_eq_zero_iff.mp h)
  have h1 : G.dist x y ≠ 1 := fun h => he (dist_eq_one_iff_adj.mp h)
  have h2 : G.edist x y = 2 := by
    rw [← (hc.preconnected x y).coe_dist_eq_edist, show G.dist x y = 2 by omega]
    simp
  obtain ⟨v,hv⟩ := (edist_eq_two_iff.mp h2).2.2
  exact ⟨v, G.mem_commonNeighbors.mp hv⟩

omit [Fintype V] in
theorem miss_third (ht : TreeBound G 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : ¬G.Adj x y) (exz : ¬G.Adj x z) (eyz : ¬G.Adj y z)
    (a : V) (ex : G.Adj x a) (ey : G.Adj y a) : ¬G.Adj z a := by
  have h : Stable G {x,y} := by
    intro r hr s hs
    simp only [mem_insert, mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact fun e => e.ne rfl
    · exact exy
    · exact fun e => exy e.symm
    · exact fun e => e.ne rfl
  intro ez
  have ha : a ∉ ({x,y} : Finset V) := by simp [ex.ne.symm,ey.ne.symm]
  have hl : ∀ v ∈ ({x,y} : Finset V), G.Adj v a := by
    intro v hv
    rcases (show v=x ∨ v=y by simpa using hv) with rfl | rfl <;> assumption
  obtain ⟨v,hv,e⟩ := saturated_neighbour ht ha h hl (card_pair hxy) ez.symm
    (by simp [hxz.symm,hyz.symm])
  rcases (show v=x ∨ v=y by simpa using hv) with rfl | rfl
  · exact exz e
  · exact eyz e

theorem no_triple (hc : G.Connected) (ht : TreeBound G 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : ¬G.Adj x y) (exz : ¬G.Adj x z) (eyz : ¬G.Adj y z) : False := by
  obtain ⟨a,xa,ya⟩ := common_at_one hc ht hxy exy
  obtain ⟨b,xb,zb⟩ := common_at_one hc ht hxz exz
  have za := miss_third ht hxy hxz hyz exy exz eyz a xa ya
  have yb := miss_third ht hxz hxy hyz.symm exz exy (fun e => eyz e.symm) b xb zb
  have ab : a ≠ b := by rintro rfl; exact za zb
  have az : a ≠ z := by rintro rfl; exact exz xa
  have by' : b ≠ y := by rintro rfl; exact exy xb
  let A : Finset V := {x,y}
  let B : Finset V := {x,z}
  have hA : A.card = 2 := card_pair hxy
  have hB : B.card = 2 := card_pair hxz
  have hu : ∀ v, v ∈ A ∪ B ↔ v = x ∨ v = y ∨ v = z := by
    intro v
    simp only [A,B,mem_union,mem_insert,mem_singleton]
    tauto
  have hstable : Stable G (A ∪ B) := by
    intro r hr s hs e
    rcases (hu r).mp hr with rfl | rfl | rfl <;>
      rcases (hu s).mp hs with rfl | rfl | rfl <;>
      first | exact e.ne rfl | exact exy e | exact exy e.symm | exact exz e |
        exact exz e.symm | exact eyz e | exact eyz e.symm
  have az' : ¬G.Adj a z := fun e => za e.symm
  have byn : ¬G.Adj b y := fun e => yb e.symm
  have ma : ∀ v ∈ A ∪ B, G.Adj a v ↔ v ∈ A := by
    intro v hv
    rcases (hu v).mp hv with rfl | rfl | rfl <;>
      simp [A, xa.symm, ya.symm, az', hxz.symm, hyz.symm]
  have mb : ∀ v ∈ A ∪ B, G.Adj b v ↔ v ∈ B := by
    intro v hv
    rcases (hu v).mp hv with rfl | rfl | rfl <;>
      simp [B, xb.symm, zb.symm, byn, hxy.symm, hyz]
  have eq : A ∩ B = {x} := by
    ext v
    simp only [A, B, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h,h'⟩
      exact h.elim id (fun vy => h'.elim id fun vz => (hyz (vy.symm.trans vz)).elim)
    · exact fun h => ⟨.inl h, .inl h⟩
  have h := star_overlap hc ht A B a b ab
    (by rw [hu]; simp [xa.ne.symm,ya.ne.symm,az])
    (by rw [hu]; simp [xb.ne.symm,by',zb.ne.symm]) ma mb hstable hA (.inl (by omega))
  rw [eq,card_singleton] at h
  omega

theorem trace_at_one (hc : G.Connected) (ht : TreeBound G 1) : Trace G := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G v
  apply hp.toLine.ham
  intro u
  by_contra ho
  obtain ⟨t,ht',i,hin,e⟩ := hp.get_touch hc ho
  have hn : 0 < n := by
    by_contra! h
    exact hp.head ht' ((show i = 0 by omega) ▸ e)
  exact no_triple hc ht (hp.ne (Nat.zero_le _) le_rfl hn.ne)
    (fun h => ho ⟨0, Nat.zero_le _, h⟩) (fun h => ho ⟨n, le_rfl, h⟩)
    (hp.ends ht' ⟨i, hin, e⟩) (fun h => hp.head ho h.symm) (fun h => hp.tail ho h.symm)

end Wow199

end

/- Reduction -/
section
/- An equivalence with the remaining structural obstruction.  The
   statement below uses the frozen quantifiers, including the cut
   convention for complete graphs. -/
open SimpleGraph Finset Wow190
namespace Wow199

def Frozen : Prop := (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      (∀ S : Finset V, (G.induce (S : Set V)).IsTree →
        ∀ C : Finset V, (¬ (G.induce ((C : Set V)ᶜ)).Connected ∨ C.card = Fintype.card V - 1) →
          S.card ≤ C.card + 2) →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsHamiltonian)

def NoObstruction : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    2 * k + 3 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, ¬Barrier G k w p n u

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {w u : V} {p : ℕ → V}

theorem long_spans (ht : Trace G) (hp : Long G w p n) (v : V) : On p n v := by
  obtain ⟨a,b,r,hr⟩ := ht
  have hline : Line G r.getVert r.length :=
    ⟨fun _ _ i j => hr.isPath.getVert_injOn i j, fun _ h => r.adj_getVert_succ h⟩
  obtain ⟨i, hi⟩ := hr.getVertEquiv.surjective w
  have hi' : i.val < r.length + 1 := lt_of_lt_of_eq i.isLt r.length_support
  have hlen := hp.longest hline ⟨i.val, Nat.le_of_lt_succ hi', hi⟩
  by_contra ho
  have nin : v ∉ Set.range (fun z : Fin (n+1) => p z.val) := by
    rintro ⟨z,e⟩
    exact ho ⟨z.val, Nat.le_of_lt_succ z.isLt, e⟩
  have hlt := Fintype.card_lt_of_injective_of_notMem (fun z : Fin (n+1) => p z.val)
    (fun a b h => Fin.ext (hp.inj (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h)) nin
  rw [Fintype.card_fin] at hlt
  have he := hr.length_add_one_eq
  omega

theorem frozen_to_obstruction (ht : Frozen) : NoObstruction := by
  intro V _ _ _ G _ k _ _ hc hs hb w p n u h
  have trace : Trace G := ht V G hc (fun S hS C hC =>
    (hb S hS).trans (Nat.add_le_add_right (hs C hC) 2))
  exact h.outside (long_spans trace h.path u)

theorem obstruction_to_frozen (hr : NoObstruction) : Frozen := by
  intro V _ _ _ G _ hc hh
  obtain ⟨k,hk,hs,ht⟩ := choose_bound hc hh
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk'
  · exact trace_at_one hc ht
  by_contra hn
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,h⟩ := barrier_at hc hk hs ht hn w
  exact hr V G k hk' (order_lower hc hk hs ht h.path h.outside) hc hs ht w p n u h

theorem exact_reduction : Frozen ↔ NoObstruction :=
  ⟨frozen_to_obstruction, obstruction_to_frozen⟩

theorem trace_of_small_order (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hcard : Fintype.card V ≤ 2 * k + 2) : Trace G := by
  classical
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  have := order_lower hc hk hs ht hp ho
  omega

end Wow199

end
