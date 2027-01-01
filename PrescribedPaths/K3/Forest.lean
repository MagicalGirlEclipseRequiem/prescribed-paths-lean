import PrescribedPaths.K3.ForestFive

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

-- lem:f-mask(a), sec1_foundations.tex:675–680.
theorem disjoint_mask_boost (H U W : Finset V) (hc : ConnectedOn G H)
    (_hn : 2 ≤ H.card) (ht : treeNumber G H ≤ 5)
    (hu : U.Nonempty) (hw : W.Nonempty) (huH : U ⊆ H) (hwH : W ⊆ H)
    (hd : Disjoint U W) :
    2 * weight G H + 1 ≤ forestNumber G H U + forestNumber G H W ∧
    (Clique G H → 4 ≤ forestNumber G H U + forestNumber G H W) := by
  refine ⟨?_, fun hk => disjoint_clique_masks_four hk hu hw huH hwH hd⟩
  obtain ⟨T, hTH, htree, hsize⟩ := maximum_tree_on (hu.mono huH)
  have hwgt : weight G H = (T.card + 1) / 2 := by rw [weight, hsize]
  have hT : T.card ≤ 5 := by omega
  by_cases huT : (T ∩ U).Nonempty
  · by_cases hwT : (T ∩ W).Nonempty
    · have hdis : Disjoint (T ∩ U) (T ∩ W) :=
        hd.mono Finset.inter_subset_right Finset.inter_subset_right
      have hh := small_tree_boost_reduction htree Finset.inter_subset_left
        Finset.inter_subset_left huT hwT hdis hT ?_
      · have hU := forest_restrict_ambient (G := G) (U := U) hTH
        have hW := forest_restrict_ambient (G := G) (U := W) hTH
        omega
      · intro A B hAT hBT hAB hT5 hA2 hB3
        -- Remaining finite-tree case from the paper: A is the smaller mask.
        -- A marked leaf already gives four vertices; only two internal A vertices remain.
        by_cases hleaf : ∃ v ∈ A, ∃ a ∈ T, G.Adj v a ∧
            ∀ x ∈ T, G.Adj v x → x = a
        · obtain ⟨v, hv, a, ha, hva, huniq⟩ := hleaf
          have hh := tree_leaf_mask_two htree hAT hA2 hv ha hva huniq
          have hbne : B.Nonempty := Finset.card_pos.mp (by omega)
          have hlo := half_attachment T B htree
            (by simpa [Finset.inter_eq_right.mpr hBT] using hbne)
          omega
        · exact five_tree_two_three htree hT5 hAT hBT hAB hA2 hB3 hleaf
    · have hdWT : Disjoint W T := Finset.disjoint_left.mpr (by
        intro x hxW hxT
        exact hwT ⟨x, Finset.mem_inter.mpr ⟨hxT, hxW⟩⟩)
      have hh := forest_from_disjoint_tree hc hw hwH hTH htree hdWT
      have hlo := component_attachment H U hc hu huH
      omega
  · have hdUT : Disjoint U T := Finset.disjoint_left.mpr (by
      intro x hxU hxT
      exact huT ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩)
    have hh := forest_from_disjoint_tree hc hu huH hTH htree hdUT
    have hlo := component_attachment H W hc hw hwH
    omega

-- lem:f-mask(b), sec1_foundations.tex:681–686. No tree-number bound here.
theorem unique_value_two_mask (H : Finset V) (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H) :
    (∀ U ⊆ H, U.Nonempty → 2 ≤ forestNumber G H U) ∧
    (∀ U ⊆ H, ∀ W ⊆ H, U.Nonempty → W.Nonempty →
      forestNumber G H U = 2 → forestNumber G H W = 2 → U = W) ∧
    (∀ U ⊆ H, U.Nonempty → forestNumber G H U = 2 →
      U ≠ H ∧ 2 ≤ (components G (H \ U)).card) := by
  have hn : ¬ Clique G H := fun h => by
    have hh := clique_independence_le_one h
    omega
  have proper : ∀ U, forestNumber G H U = 2 → U ≠ H :=
    fun U hv => value_two_mask_proper hi hv
  have many : ∀ U ⊆ H, U.Nonempty → forestNumber G H U = 2 →
      2 ≤ (components G (H \ U)).card := by
    intro U hUH hu hv
    exact (value_two_structure H U hc hu hUH hv).2.2.2.2 (proper U hv) hj
  refine ⟨fun U hUH hu => forest_two_le_of_nonclique hc hn hu hUH, ?_, ?_⟩
  · intro U hUH W hWH hu hw hvU hvW
    exact Finset.Subset.antisymm
      (value_two_mask_subset hc hw hWH hvW hUH hvU (proper U hvU) (many W hWH hw hvW))
      (value_two_mask_subset hc hu hUH hvU hWH hvW (proper W hvW) (many U hUH hu hvU))
  · intro U hUH hu hv
    exact ⟨proper U hv, many U hUH hu hv⟩

theorem rooted_insert_isolated_bound {H U E : Finset V} {v : V}
    (hEH : E ⊆ H) (hf : RootedForest G U E) (hvH : v ∈ H) (hvU : v ∈ U)
    (hvE : v ∉ E) (hn : ∀ x ∈ E, ¬ G.Adj v x) :
    E.card + 1 ≤ forestNumber G H U := by
  have h := forest_le_number H U (insert v E) (Finset.insert_subset hvH hEH)
    (rooted_insert_isolated hf hvU (acyclic_insert_isolated hf.1 hn) hn)
  simpa [Finset.card_insert_of_notMem hvE] using h

theorem path_four_tree {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d)
    (hbd : ¬ G.Adj b d) (hbd' : b ≠ d) (had' : a ≠ d) (hac' : a ≠ c) :
    TreeOn G {a, b, c, d} := by
  have ht : TreeOn G {b, c, d} := (edge_tree hcd).induce_insert_of_unique_adj
    (by simp [hbc.ne, hbd']) (by simp) hbc (by
      intro x hx hbx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rfl
      · exact (hbd ((Finset.mem_singleton.mp hx) ▸ hbx)).elim)
  exact ht.induce_insert_of_unique_adj (by simp [hab.ne, hac', had']) (by simp) hab (by
    intro x hx hax
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hac hax).elim
      · exact (had ((Finset.mem_singleton.mp hx) ▸ hax)).elim)

omit [Fintype V] in
theorem independent_le_two_clique_cover {H C D : Finset V}
    (hcover : H ⊆ C ∪ D) (hC : Clique G C) (hD : Clique G D) :
    independenceNumber G H ≤ 2 := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨hEH, hi⟩ := Finset.mem_filter.mp hE
  have hs := (Finset.mem_powerset.mp hEH).trans hcover
  have hc : (E ∩ C).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hi a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      (hC a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hn))
  have hd : (E ∩ D).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hi a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      (hD a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hn))
  have hh : E ⊆ (E ∩ C) ∪ (E ∩ D) := by
    intro x hx
    rcases Finset.mem_union.mp (hs hx) with hxC | hxD
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxC⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxD⟩)
  have := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  omega

theorem disjoint_value_two_four {H A W : Finset V} (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H)
    (ha : A.Nonempty) (hw : W.Nonempty) (hAH : A ⊆ H) (hWH : W ⊆ H)
    (hd : Disjoint A W) (hv : forestNumber G H A = 2) :
    4 ≤ forestNumber G H W := by
  by_contra hlt
  have hsmall : forestNumber G H W ≤ 3 := by omega
  obtain ⟨_, hleaf, hcollar, hdis, hmany⟩ := value_two_structure H A hc ha hAH hv
  have htwo := hmany (value_two_mask_proper hi hv) hj
  have hs : ∀ K ∈ components G (H \ A), K ⊆ H :=
    fun K hK => (Finset.mem_filter.mp hK).2.1.trans Finset.sdiff_subset
  have hnotA : ∀ K ∈ components G (H \ A), ∀ k ∈ K, k ∉ A :=
    fun K hK k hk => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hK).2.1 hk)).2
  have hnotW : ∀ a ∈ A, a ∉ W := fun a ha hw => Finset.disjoint_left.mp hd ha hw
  have wrong : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, ∀ a ∈ boundary G L ∩ A, ¬ G.Adj k a := by
    intro K hK L hL hne k hk a ha hka
    have haBK : a ∈ boundary G K ∩ A := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun haK => hnotA K hK a haK (Finset.mem_inter.mp ha).2,
        k, hk, hka.symm⟩, (Finset.mem_inter.mp ha).2⟩
    exact Finset.disjoint_left.mp (hdis K hK L hL hne) haBK ha
  have force : ∀ K ∈ components G (H \ A), ∀ L ∈ components G (H \ A),
      K ≠ L → ∀ k ∈ K, k ∈ W → L ⊆ W := by
    intro K hK L hL hne k hk hkW l hl
    by_contra hlW
    obtain ⟨a, ha⟩ := (hcollar K hK).1
    obtain ⟨b, hb⟩ := (hcollar L hL).1
    have haA := (Finset.mem_inter.mp ha).2
    have hbA := (Finset.mem_inter.mp hb).2
    have hka := (hleaf K hK).2.1 k hk a ha
    have hbl := ((hleaf L hL).2.1 l hl b hb).symm
    have hab := (hcollar K hK).2 a ha b (Finset.mem_sdiff.mpr ⟨hbA,
      fun h => Finset.disjoint_left.mp (hdis K hK L hL hne) h hb⟩)
    have hkb := wrong K hK L hL hne k hk b hb
    have hal : ¬ G.Adj a l := fun h => wrong L hL K hK hne.symm l hl a ha h.symm
    have hanti := components_anticomplete hK hL hne
    have hkl : k ≠ l := fun he => Finset.disjoint_left.mp hanti.1 hk (he ▸ hl)
    have hkb' : k ≠ b := fun he => hnotA K hK k hk (he ▸ hbA)
    have hal' : a ≠ l := fun he => hnotA L hL l hl (he ▸ haA)
    have ht := path_four_tree hka hab hbl hkb (hanti.2 k hk l hl) hal hal' hkl hkb'
    have hf := tree_rooted_forest (U := W) ht (by simp [hkW, hnotW a haA, hnotW b hbA, hlW])
    have hh := forest_le_number H W {k, a, b, l}
      (by simp [Finset.insert_subset_iff, hs K hK hk, hs L hL hl, hAH haA, hAH hbA]) hf
    have hcard : ({k, a, b, l} : Finset V).card = 4 := by
      simp [hka.ne, hkb', hkl, hab.ne, hal', hbl.ne]
    omega
  obtain ⟨k, hkW⟩ := hw
  have hkA : k ∉ A := fun h => hnotW k h hkW
  obtain ⟨K, hK, hk⟩ := component_cover (H \ A) k (Finset.mem_sdiff.mpr ⟨hWH hkW, hkA⟩)
  obtain ⟨L, hL, hKL⟩ : ∃ L ∈ components G (H \ A), K ≠ L := by
    by_contra! hn
    have hh : (components G (H \ A)).card ≤ 1 := Finset.card_le_one.mpr
      (fun L hL M hM => (hn L hL).symm.trans (hn M hM))
    omega
  obtain ⟨l, hl⟩ := component_nonempty hL
  have hLU := force K hK L hL hKL k hk hkW
  have hKU := force L hL K hK hKL.symm l hl (hLU hl)
  have hall : ∀ C ∈ components G (H \ A), C ⊆ W := by
    intro C hC
    by_cases he : K = C
    · exact he ▸ hKU
    · exact force K hK C hC he k hk hkW
  have anti := components_anticomplete hK hL hKL
  have hkl : k ≠ l := fun he => Finset.disjoint_left.mp anti.1 hk (he ▸ hl)
  -- A three-vertex rooted tree at one leaf, plus a vertex of the other leaf,
  -- would already give four vertices.
  have no3 : ∀ C ∈ components G (H \ A), ∀ D ∈ components G (H \ A),
      C ≠ D → ∀ c ∈ C, ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ A,
      a ≠ b → TreeOn G {c, a, b} → ¬ G.Adj d a → ¬ G.Adj d b → False := by
    intro C hC D hD hCD c hcC d hdD a haA b hbA hab ht hda hdb
    have han := components_anticomplete hC hD hCD
    have hcd : c ≠ d := fun he => Finset.disjoint_left.mp han.1 hcC (he ▸ hdD)
    have hca : c ≠ a := fun he => hnotA C hC c hcC (he ▸ haA)
    have hcb : c ≠ b := fun he => hnotA C hC c hcC (he ▸ hbA)
    have hda' : d ≠ a := fun he => hnotA D hD d hdD (he ▸ haA)
    have hdb' : d ≠ b := fun he => hnotA D hD d hdD (he ▸ hbA)
    have hf := tree_rooted_forest (U := W) ht
      (by simp [hall C hC hcC, hnotW a haA, hnotW b hbA])
    have hh := rooted_insert_isolated_bound
      (H := H) (by simp [Finset.insert_subset_iff, hs C hC hcC, hAH haA, hAH hbA])
      hf (hs D hD hdD) (hall D hD hdD) (by simp [hcd.symm, hda', hdb']) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with he | he | he
        · rw [he]; exact fun h => han.2 c hcC d hdD h.symm
        · rw [he]; exact hda
        · rw [he]; exact hdb)
    have hcard : ({c, a, b} : Finset V).card = 3 := by simp [hca, hcb, hab]
    omega
  have allC : ∀ C ∈ components G (H \ A), C = K ∨ C = L := by
    intro C hC
    by_contra! hn
    obtain ⟨c, hcC⟩ := component_nonempty hC
    obtain ⟨a, ha⟩ := (hcollar K hK).1
    have haA := (Finset.mem_inter.mp ha).2
    have hka := (hleaf K hK).2.1 k hk a ha
    have hf : RootedForest G W {k, a} := tree_rooted_forest (edge_tree hka)
      (by simp [hkW, hnotW a haA])
    have hil : ∀ x ∈ ({k, a} : Finset V), ¬ G.Adj l x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hx
      · rw [he]; exact fun h => anti.2 k hk l hl h.symm
      · exact (Finset.mem_singleton.mp hx) ▸ wrong L hL K hK hKL.symm l hl a ha
    have hf' := rooted_insert_isolated hf (hall L hL hl) (acyclic_insert_isolated hf.1 hil) hil
    have hcK := components_anticomplete hC hK hn.1
    have hcL := components_anticomplete hC hL hn.2
    have hcl : c ≠ l := fun he => Finset.disjoint_left.mp hcL.1 hcC (he ▸ hl)
    have hck : c ≠ k := fun he => Finset.disjoint_left.mp hcK.1 hcC (he ▸ hk)
    have hca : c ≠ a := fun he => hnotA C hC c hcC (he ▸ haA)
    have hh := rooted_insert_isolated_bound (H := H)
      (by simp [Finset.insert_subset_iff, hs K hK hk, hs L hL hl, hAH haA]) hf'
      (hs C hC hcC) (hall C hC hcC) (by simp [hcl, hck, hca]) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with he | he | he
        · rw [he]; exact hcL.2 c hcC l hl
        · rw [he]; exact hcK.2 c hcC k hk
        · rw [he]; exact wrong C hC K hK hn.1 c hcC a ha)
    have hla : l ≠ a := fun he => hnotA L hL l hl (he ▸ haA)
    have hcard : ({l, k, a} : Finset V).card = 3 := by simp [hkl.symm, hla, hka.ne]
    omega
  have coverA : A ⊆ (boundary G K ∩ A) ∪ (boundary G L ∩ A) := by
    intro a haA
    by_contra hn
    have haK : a ∉ boundary G K ∩ A := fun h => hn (Finset.mem_union_left _ h)
    have haL : a ∉ boundary G L ∩ A := fun h => hn (Finset.mem_union_right _ h)
    obtain ⟨b, hb⟩ := (hcollar K hK).1
    have hbA := (Finset.mem_inter.mp hb).2
    have hba := (hcollar K hK).2 b hb a (Finset.mem_sdiff.mpr ⟨haA, haK⟩)
    have hka : ¬ G.Adj k a := by
      intro h
      exact haK (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hh => hnotA K hK a hh haA, k, hk, h.symm⟩, haA⟩)
    have hla : ¬ G.Adj l a := by
      intro h
      exact haL (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hh => hnotA L hL a hh haA, l, hl, h.symm⟩, haA⟩)
    have hkb := (hleaf K hK).2.1 k hk b hb
    have hka' : k ≠ a := fun he => hnotA K hK k hk (he ▸ haA)
    have ht : TreeOn G {k, b, a} := (edge_tree hba).induce_insert_of_unique_adj
      (by simp [hkb.ne, hka']) (by simp) hkb (by
        intro x hx hkx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rfl
        · exact (hka ((Finset.mem_singleton.mp hx) ▸ hkx)).elim)
    exact no3 K hK L hL hKL k hk l hl b hbA a haA hba.ne ht
      (wrong L hL K hK hKL.symm l hl b hb) hla
  have cliqueB : ∀ C ∈ components G (H \ A), Clique G (boundary G C ∩ A) := by
    intro C hC a ha b hb hab
    have haA := (Finset.mem_inter.mp ha).2
    have hbA := (Finset.mem_inter.mp hb).2
    obtain ⟨D, hD, hCD⟩ : ∃ D ∈ components G (H \ A), C ≠ D := by
      rcases allC C hC with rfl | rfl
      · exact ⟨L, hL, hKL⟩
      · exact ⟨K, hK, hKL.symm⟩
    obtain ⟨c, hcC⟩ := component_nonempty hC
    obtain ⟨d, hdD⟩ := component_nonempty hD
    have hca := (hleaf C hC).2.1 c hcC a ha
    have hcb := (hleaf C hC).2.1 c hcC b hb
    by_contra hn
    have ht : TreeOn G {b, c, a} := (edge_tree hca).induce_insert_of_unique_adj
      (by simp [hcb.ne.symm, hab.symm]) (by simp) hcb.symm (by
        intro x hx hbx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rfl
        · exact (hn (((Finset.mem_singleton.mp hx) ▸ hbx).symm)).elim)
    have ht' : TreeOn G {c, a, b} := by
      simpa [Finset.insert_comm, Finset.pair_comm] using ht
    exact no3 C hC D hD hCD c hcC d hdD a haA b hbA hab ht'
      (wrong D hD C hC hCD.symm d hdD a ha) (wrong D hD C hC hCD.symm d hdD b hb)
  have cliqueUnion : ∀ C ∈ components G (H \ A), Clique G (C ∪ (boundary G C ∩ A)) := by
    intro C hC a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact (hleaf C hC).1 a ha b hb hab
    · exact (hleaf C hC).2.1 a ha b hb
    · exact ((hleaf C hC).2.1 b hb a ha).symm
    · exact cliqueB C hC a ha b hb hab
  have coverH : H ⊆ (K ∪ (boundary G K ∩ A)) ∪ (L ∪ (boundary G L ∩ A)) := by
    intro x hx
    by_cases hxA : x ∈ A
    · rcases Finset.mem_union.mp (coverA hxA) with hxK | hxL
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxK)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxL)
    · obtain ⟨C, hC, hxC⟩ := component_cover (H \ A) x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
      rcases allC C hC with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxC)
  have hh := independent_le_two_clique_cover coverH (cliqueUnion K hK) (cliqueUnion L hL)
  omega

-- lem:f-mask(c), sec1_foundations.tex:687–690; again no tree bound.
theorem disjoint_masks_sum_six (H U W : Finset V) (hc : ConnectedOn G H)
    (hj : ¬ IsJoin G H) (hi : 3 ≤ independenceNumber G H)
    (hu : U.Nonempty) (hw : W.Nonempty) (huH : U ⊆ H) (hwH : W ⊆ H)
    (hd : Disjoint U W) : 6 ≤ forestNumber G H U + forestNumber G H W := by
  have lower := (unique_value_two_mask H hc hj hi).1
  have hU := lower U huH hu
  have hW := lower W hwH hw
  by_cases hvU : forestNumber G H U = 2
  · have hh := disjoint_value_two_four hc hj hi hu hw huH hwH hd hvU
    omega
  · by_cases hvW : forestNumber G H W = 2
    · have hh := disjoint_value_two_four hc hj hi hw hu hwH huH hd.symm hvW
      omega
    · omega

-- Basic finite maximum API, needed by all the attachment constructions.
theorem forest_le_card (H U : Finset V) : forestNumber G H U ≤ H.card := by
  apply Finset.sup_le
  intro E hE
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)

theorem forest_mono_ambient (H H' U : Finset V) (h : H ⊆ H') :
    forestNumber G H U ≤ forestNumber G H' U := by
  apply Finset.sup_le
  intro E hE
  obtain ⟨hEH, hf⟩ := Finset.mem_filter.mp hE
  exact forest_le_number H' U E ((Finset.mem_powerset.mp hEH).trans h) hf

theorem forest_maximum (H U : Finset V) :
    ∃ E ⊆ H, RootedForest G U E ∧ E.card = forestNumber G H U := by
  have hn : (H.powerset.filter (RootedForest G U)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨by simp, empty_rooted_forest U⟩⟩
  obtain ⟨E, hE, heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  exact ⟨E, Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1,
    (Finset.mem_filter.mp hE).2, heq.symm⟩

theorem forest_empty_mask (H : Finset V) : forestNumber G H ∅ = 0 := by
  obtain ⟨E, hEH, hf, heq⟩ := forest_maximum (G := G) H ∅
  have hE : E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨K, hK, _⟩ := component_cover E x hx
    have hh := hf.2 K hK
    simp at hh
  simpa [hE] using heq.symm
theorem optimalForest_spec (H U : Finset V) :
    optimalForest G H U ⊆ H ∧ RootedForest G U (optimalForest G H U) ∧
      (optimalForest G H U).card = forestNumber G H U :=
  Classical.epsilon_spec (forest_maximum H U)
end K3
