import PrescribedPaths.K3.ForestBasics

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Forest. Imports, proofs and module boundaries
have been adjusted for this version of Mathlib.

MIT License

Copyright (c) 2026 David Torcivia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- Choose two leaves of the original tree. For the second one, avoid the first
-- leaf's neighbor in the four-vertex residual tree. Neither can lie in A.
-- Now remove a third leaf in A from the three-vertex tree.
private theorem five_tree_leaf_order {T A : Finset V} (ht : TreeOn G T)
    (hT : T.card = 5) (hAT : A ⊆ T) (hA : A.card = 2)
    (hn : ¬ ∃ v ∈ A, ∃ a ∈ T, G.Adj v a ∧
      ∀ x ∈ T, G.Adj v x → x = a) :
    ∃ v w x y z a b c : V,
      T = {v, w, x, y, z} ∧ A = {x,y} ∧
      v ∉ ({w, x, y, z} : Finset V) ∧ w ∉ ({x, y, z} : Finset V) ∧
      x ∉ ({y, z} : Finset V) ∧ y ≠ z ∧
      a ∈ ({x, y, z} : Finset V) ∧
      b ∈ ({x, y, z} : Finset V) ∧ c ∈ ({y, z} : Finset V) ∧
      G.Adj v a ∧ G.Adj w b ∧ G.Adj x c ∧ G.Adj y z ∧
      (∀ q ∈ ({w, x, y, z} : Finset V), G.Adj v q → q = a) ∧
      (∀ q ∈ ({x, y, z} : Finset V), G.Adj w q → q = b) ∧
      (∀ q ∈ ({y, z} : Finset V), G.Adj x q → q = c) := by
  obtain ⟨r, _⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, _, a, ha, hva, hva'⟩ := tree_leaf_ne ht (by omega) r
  have hvA : v ∉ A := fun h => hn ⟨v, h, a, ha, hva, hva'⟩
  have ht4 := tree_erase_leaf ht hv ha hva hva'
  have h4 : (T.erase v).card = 4 := by simp [Finset.card_erase_of_mem hv, hT]
  obtain ⟨w, hw, hwa, b, hb, hwb, hwb'⟩ := tree_leaf_ne ht4 (by omega) a
  have hwA : w ∉ A := by
    intro hwA
    refine hn ⟨w, hwA, b, Finset.mem_of_mem_erase hb, hwb, ?_⟩
    intro q hq hwq
    by_cases he : q = v
    · subst q
      exact (hwa (hva' w (Finset.mem_of_mem_erase hw) hwq.symm)).elim
    · exact hwb' q (Finset.mem_erase.mpr ⟨he,hq⟩) hwq
  let C := (T.erase v).erase w
  have ht3 : TreeOn G C := tree_erase_leaf ht4 hw hb hwb hwb'
  have h3 : C.card = 3 := by simp [C, Finset.card_erase_of_mem hw, h4]
  have hAC : A ⊆ C := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨fun he => hwA (he ▸ hq),
      Finset.mem_erase.mpr ⟨fun he => hvA (he ▸ hq), hAT hq⟩⟩
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (C \ A).card = 1 by
    rw [Finset.card_sdiff_of_subset hAC]; omega)
  have hzA : z ∉ A := (Finset.mem_sdiff.mp
    (show z ∈ C \ A by rw [hz]; simp)).2
  obtain ⟨x, hx, hxz, c, hc, hxc, hxc'⟩ := tree_leaf_ne ht3 (by omega) z
  have hxA : x ∈ A := by
    by_contra h
    have h' := Finset.mem_sdiff.mpr ⟨hx, h⟩
    rw [hz, Finset.mem_singleton] at h'
    exact hxz h'
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (A.erase x).card = 1 by
    rw [Finset.card_erase_of_mem hxA, hA])
  have hym := Finset.mem_erase.mp (show y ∈ A.erase x by rw [hy]; simp)
  have hyz : y ≠ z := fun h => hzA (h ▸ hym.2)
  have hAeq : A = {x,y} := by rw [← hy, Finset.insert_erase hxA]
  have h3eq : C = {x,y,z} := by
    rw [← Finset.union_sdiff_of_subset hAC, hz, hAeq]
    ext q
    simp
  have ht2 := tree_erase_leaf ht3 hx hc hxc hxc'
  have he : C.erase x = {y,z} := by rw [h3eq]; simp [hym.1.symm, hxz]
  have h4eq : T.erase v = {w, x, y, z} := by
    rw [← h3eq]
    exact (Finset.insert_erase hw).symm
  have h5eq : T = {v, w, x, y, z} := by
    rw [← h4eq, Finset.insert_erase hv]
  have hvn : v ∉ ({w, x, y, z} : Finset V) := by rw [← h4eq]; simp
  have hwn : w ∉ ({x, y, z} : Finset V) := by rw [← h3eq]; exact Finset.notMem_erase _ _
  have hxn : x ∉ ({y, z} : Finset V) := by rw [← he]; simp
  have haz : a ∈ ({x, y, z} : Finset V) := by
    rw [← h3eq]
    exact Finset.mem_erase.mpr ⟨hwa.symm, Finset.mem_erase.mpr ⟨hva.ne.symm,ha⟩⟩
  have hbz : b ∈ ({x, y, z} : Finset V) := by
    rw [← h3eq]; exact Finset.mem_erase.mpr ⟨hwb.ne.symm, hb⟩
  have hcz : c ∈ ({y, z} : Finset V) := by
    rw [← he]; exact Finset.mem_erase.mpr ⟨hxc.ne.symm, hc⟩
  have hyzadj : G.Adj y z := by
    obtain ⟨i, hi, j, hj, hjn, hij⟩ := crossing_edge ht2.connected
      (U := {y}) (by simp) (by rw [he]; simp) (by
        intro hh
        have hz : z ∈ ({y} : Finset V) := hh ▸ (by rw [he]; simp)
        exact hyz (Finset.mem_singleton.mp hz).symm)
    have hi' : i = y := Finset.mem_singleton.mp hi
    have hj' : j = z := by
      rw [he] at hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · exact (hjn (by simp [hj])).elim
      · exact Finset.mem_singleton.mp hj
    simpa [hi', hj'] using hij
  refine ⟨v, w, x, y, z, a, b, c, h5eq, hAeq, hvn, hwn, hxn, hyz,
    haz, hbz, hcz, hva, hwb, hxc, hyzadj, ?_, ?_, ?_⟩
  · intro q hq; exact hva' q (by rw [h5eq]; exact Finset.mem_insert_of_mem hq)
  · intro q hq; exact hwb' q (by rw [h4eq]; exact Finset.mem_insert_of_mem hq)
  · intro q hq; exact hxc' q (by rw [h3eq]; exact Finset.mem_insert_of_mem hq)

-- A finite insertion certificate: insert a new isolated root, or an
-- unmarked vertex with exactly one retained neighbour.
private def ForestStep (U E : Finset V) (v : V) : Prop :=
  (v ∈ U ∧ ∀ x ∈ E, ¬ G.Adj v x) ∨
  (v ∉ U ∧ ∃ a ∈ E, G.Adj v a ∧ ∀ x ∈ E, G.Adj v x → x = a)

private theorem forest_step {U E : Finset V} {v : V}
    (hf : RootedForest G U E) (hs : ForestStep (G := G) U E v)
    (ha : (G.induce ((insert v E : Finset V) : Set V)).IsAcyclic) :
    RootedForest G U (insert v E) := by
  rcases hs with ⟨hv, hi⟩ | ⟨hv, a, haE, hva, hu⟩
  · exact rooted_insert_isolated hf hv ha hi
  · exact rooted_insert_unmarked_leaf hf hv haE hva hu ha

private theorem four_vertex_forest {T U : Finset V} {a b c d : V}
    (ht : TreeOn G T) (hs : ({a, b, c, d} : Finset V) ⊆ T)
    (hd : d ∈ U) (hc : ForestStep (G := G) U {d} c)
    (hb : ForestStep (G := G) U {c, d} b)
    (ha : ForestStep (G := G) U {b, c, d} a) :
    RootedForest G U {a, b, c, d} := by
  apply forest_step (v := a) _ ha (acyclic_subset hs ht.isAcyclic)
  apply forest_step (v := b) _ hb
    (acyclic_subset ((Finset.subset_insert _ _).trans hs) ht.isAcyclic)
  apply forest_step (singleton_rooted_forest hd) hc
    (acyclic_subset ((Finset.subset_insert _ _).trans
      ((Finset.subset_insert _ _).trans hs)) ht.isAcyclic)

-- With both original leaves outside A, only seven placements are possible.
-- In each case, deleting a single vertex exhibits a four-vertex rooted forest.
theorem five_tree_two_three {T A B : Finset V} (ht : TreeOn G T)
    (hT : T.card = 5) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (hd : Disjoint A B) (hA : A.card = 2) (hB : B.card = 3)
    (hn : ¬ ∃ v ∈ A, ∃ a ∈ T, G.Adj v a ∧
      ∀ x ∈ T, G.Adj v x → x = a) :
    7 ≤ forestNumber G T A + forestNumber G T B := by
  have hloA := half_attachment T A ht (by
    rw [Finset.inter_eq_right.mpr hAT]; exact Finset.card_pos.mp (by omega))
  have hloB := half_attachment T B ht (by
    rw [Finset.inter_eq_right.mpr hBT]; exact Finset.card_pos.mp (by omega))
  have hcover : A ∪ B = T := Finset.eq_of_subset_of_card_le
    (Finset.union_subset hAT hBT) (by rw [Finset.card_union_of_disjoint hd]; omega)
  have hBeq : B = T \ A := by
    ext q
    simp only [Finset.mem_sdiff]
    constructor
    · intro hq; exact ⟨hBT hq, fun ha => Finset.disjoint_left.mp hd ha hq⟩
    · rintro ⟨hq, hqa⟩
      rw [← hcover] at hq
      exact (Finset.mem_union.mp hq).resolve_left hqa
  obtain ⟨v, w, x, y, z, a, b, c, rfl, rfl, hv, hw, hx, hyz, ha, hb, hc,
    hva, hwb, hxc, hyza, hvu, hwu, hxu⟩ := five_tree_leaf_order ht hT hAT hA hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw hx
  have hBexplicit : B = {v,w,z} := by
    rw [hBeq]
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind only
  clear hBeq
  subst B
  have hx_child : a = x ∨ b = x := by
    by_contra! h
    refine hn ⟨x, by simp, c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem hc)), hxc, ?_⟩
    intro q hq he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (h.1 (hvu _ (by simp) he.symm).symm).elim
    · exact (h.2 (hwu _ (by simp) he.symm).symm).elim
    · exact (G.irrefl he).elim
    · exact hxu _ (by simp) he
    · exact hxu _ (by simp) he
  have hy_child : a = y ∨ b = y ∨ c = y := by
    by_contra! h
    refine hn ⟨y, by simp, z, by simp, hyza, ?_⟩
    intro q hq he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (h.1 (hvu _ (by simp) he.symm).symm).elim
    · exact (h.2.1 (hwu _ (by simp) he.symm).symm).elim
    · exact (h.2.2 (hxu _ (by simp) he.symm).symm).elim
    · exact (G.irrefl he).elim
    · rfl
  have hvw : G.Adj v w ↔ w = a := ⟨hvu w (by simp), fun h => h ▸ hva⟩
  have hvx : G.Adj v x ↔ x = a := ⟨hvu x (by simp), fun h => h ▸ hva⟩
  have hvy : G.Adj v y ↔ y = a := ⟨hvu y (by simp), fun h => h ▸ hva⟩
  have hvz : G.Adj v z ↔ z = a := ⟨hvu z (by simp), fun h => h ▸ hva⟩
  have hwx : G.Adj w x ↔ x = b := ⟨hwu x (by simp), fun h => h ▸ hwb⟩
  have hwy : G.Adj w y ↔ y = b := ⟨hwu y (by simp), fun h => h ▸ hwb⟩
  have hwz : G.Adj w z ↔ z = b := ⟨hwu z (by simp), fun h => h ▸ hwb⟩
  have hxy : G.Adj x y ↔ y = c := ⟨hxu y (by simp), fun h => h ▸ hxc⟩
  have hxz : G.Adj x z ↔ z = c := ⟨hxu z (by simp), fun h => h ▸ hxc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  clear hn hAT hBT hcover hA hB hva hwb hxc hvu hwu hxu
  have cases : (a = x ∧ b = x ∧ c = y) ∨ (a = x ∧ b = y ∧ c = y) ∨
      (a = y ∧ b = x ∧ c = y) ∨ (a = x ∧ b = z ∧ c = y) ∨
      (a = z ∧ b = x ∧ c = y) ∨ (a = x ∧ b = y ∧ c = z) ∨
      (a = y ∧ b = x ∧ c = z) := by grind only
  clear hx_child hy_child ha hb hc
  rcases cases with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ |
      ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;> subst a <;> subst b <;> subst c
  all_goals simp only [iff_true] at hvw hvx hvy hvz hwx hwy hwz hxy hxz
  · have hf : RootedForest G {v,w,z} {y,v,w,z} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {v,w,z} {y,v,w,z} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({y,v,w,z} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {v,w,z} {x,v,w,z} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {v,w,z} {x,v,w,z} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({x,v,w,z} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {v,w,z} {x,v,w,z} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {v,w,z} {x,v,w,z} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({x,v,w,z} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {v,w,z} {y,x,v,w} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {v,w,z} {y,x,v,w} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({y,x,v,w} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {v,w,z} {y,x,v,w} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, SimpleGraph.adj_comm, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {v,w,z} {y,x,v,w} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({y,x,v,w} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {x,y} {v,w,x,y} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {x,y} {v,w,x,y} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({v,w,x,y} : Finset V).card = 4 := by simp_all [ne_comm]
    omega
  · have hf : RootedForest G {x,y} {v,w,x,y} := by
      apply four_vertex_forest ht (by simp [Finset.insert_subset_iff]) <;>
        simp_all [ForestStep, ne_comm]
    have hh := forest_le_number {v,w,x,y,z} {x,y} {v,w,x,y} (by simp [Finset.insert_subset_iff]) hf
    have hcard : ({v,w,x,y} : Finset V).card = 4 := by simp_all [ne_comm]
    omega

end K3
