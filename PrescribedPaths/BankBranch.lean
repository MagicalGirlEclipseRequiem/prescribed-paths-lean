import PrescribedPaths.Sheet

/- The strip bound with a specific witnessing tree. Only classes met by
   the retained indices contribute leaves, so every class missed by the
   full strip is anticomplete to the witness. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H : Finset V}
    {b m : ℕ} {C : Fin b → Finset V} {f : ℕ → V} {D : Finset ℕ}

/-- Add one leaf for each selected label. The last clause certifies
    the origin of every vertex added to the path. -/
private theorem Strip.add_classes (h : Strip G H C f m D) (hc : Classes G H C)
    {P : Finset ℕ} (hP : ∀ a ∈ P, a ≤ m) (ht : Sprout G (P.image f))
    (L : Finset (Fin b)) (hL : L ⊆ P.biUnion (fun a => tags G C (f a))) :
    ∃ U : Finset V, Sprout G (P.image f ∪ U) ∧ U.card = L.card ∧
      ∀ v ∈ U, ∃ i ∈ L, v ∈ C i := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,by simpa using ht,rfl,by simp⟩
  | @insert j L hj ih =>
    obtain ⟨U,hu,hcard,horigin⟩ := ih ((subset_insert _ _).trans hL)
    obtain ⟨a,ha,htag⟩ := mem_biUnion.mp (hL (mem_insert_self j L))
    obtain ⟨v,hv,e⟩ := mem_tags.mp htag
    have fresh : v ∉ P.image f := by
      intro hm
      obtain ⟨c,hc',rfl⟩ := mem_image.mp hm
      exact h.avoids c (hP _ hc') j hv
    have hvU : v ∉ U := by
      intro hm
      obtain ⟨i,hi,hvi⟩ := horigin v hm
      have hne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
      exact Finset.disjoint_left.mp (hc.2.2 j i hne).1 hv hvi
    refine ⟨insert v U,?_,by rw [card_insert_of_notMem hvU,card_insert_of_notMem hj,hcard],?_⟩
    · rw [union_insert]
      refine .grow hu v (f a) (notMem_union.mpr ⟨fresh,hvU⟩)
        (mem_union_left _ (mem_image_of_mem _ ha)) e.symm ?_
      intro w hw ew
      rcases mem_union.mp hw with hw | hw
      · obtain ⟨c,hc',rfl⟩ := mem_image.mp hw
        apply congrArg f
        by_contra hn
        exact Finset.disjoint_left.mp (h.unique c (hP _ hc') a (hP _ ha) hn)
          (mem_tags.mpr ⟨v,hv,ew.symm⟩) htag
      obtain ⟨i,hi,hwi⟩ := horigin w hw
      have hne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
      exact ((hc.2.2 j i hne).2 v hv w hwi ew).elim
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨j,mem_insert_self ..,hv⟩
    obtain ⟨i,hi,hwi⟩ := horigin w hw
    exact ⟨i,mem_insert_of_mem hi,hwi⟩

/-- The strip pays its full charge while staying apart from every
    class with no contact at any position of the strip. -/
theorem Strip.branch (h : Strip G H C f m D) (hc : Classes G H C) :
    ∃ A ⊆ H, Sprout G (insert (f 0) A) ∧
      demand G C (f 0) + D.card + (∑ a ∈ Icc 1 m, demand G C (f a)) ≤ A.card ∧
      ∀ j, (∀ a, a ≤ m → ¬Hits G (f a) (C j)) → Apart G (C j) A := by
  obtain ⟨P,h0,_,hP,ht,hpay⟩ := h.spine m le_rfl
  let L := P.biUnion fun a => tags G C (f a)
  have hL : L.card = ∑ a ∈ P, demand G C (f a) := by
    apply card_biUnion
    intro a ha c hc' hne
    exact h.unique a (hP _ ha) c (hP _ hc') hne
  obtain ⟨U,hu,hcard,horigin⟩ := h.add_classes hc hP ht L Subset.rfl
  have hroot : f 0 ∈ P.image f ∪ U := mem_union_left _ (mem_image_of_mem _ h0)
  refine ⟨(P.image f ∪ U).erase (f 0),?_,by rwa [insert_erase hroot],?_,?_⟩
  · intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact h.within a (Nat.pos_of_ne_zero (fun e => hne (congrArg f e))) (hP _ ha)
    obtain ⟨i,_,hi⟩ := horigin v hv
    exact hc.1 i hi
  · have hd : Disjoint (P.image f) U := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      obtain ⟨i,_,hi⟩ := horigin _ hv'
      exact h.avoids a (hP _ ha) i hi
    have hf : Set.InjOn f (P : Set ℕ) := fun _ ha _ hc' =>
      h.path.inj (hP _ ha) (hP _ hc')
    have hcount := card_erase_add_one hroot
    rw [card_union_of_disjoint hd,card_image_of_injOn hf,hcard,hL] at hcount
    have he : range (m+1) = insert 0 (Icc 1 m) := by
      ext a
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    rw [inter_eq_left.mpr h.slots,he,sum_insert (by simp)] at hpay
    omega
  intro j hj
  have hmiss : j ∉ L := by
    intro hm
    obtain ⟨a,ha,ht'⟩ := mem_biUnion.mp hm
    exact hj a (hP _ ha) (mem_tags.mp ht')
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases mem_union.mp (mem_erase.mp hv').2 with hv' | hv'
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hv'
      exact h.avoids a (hP _ ha) j hv
    obtain ⟨i,hi,hvi⟩ := horigin _ hv'
    have hne : j ≠ i := fun eq => hmiss (eq.symm ▸ hi)
    exact Finset.disjoint_left.mp (hc.2.2 j i hne).1 hv hvi
  intro v hv w hw e
  rcases mem_union.mp (mem_erase.mp hw).2 with hw | hw
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact hj _ (hP _ ha) ⟨v,hv,e.symm⟩
  obtain ⟨i,hi,hwi⟩ := horigin _ hw
  have hne : j ≠ i := fun eq => hmiss (eq.symm ▸ hi)
  exact (hc.2.2 j i hne).2 _ hv _ hwi e

/-- A separator without a strip uses the same construction with just
    the initial vertex and no charged edges. -/
theorem Classes.plain {s : V} (hc : Classes G H C) (hs : s ∉ H) :
    ∃ A ⊆ H, Sprout G (insert s A) ∧ demand G C s ≤ A.card ∧
      ∀ j, ¬Hits G s (C j) → Apart G (C j) A := by
  have h : Strip G H C (fun _ => s) 0 ∅ := {
    path := ⟨fun _ _ hi hj _ => by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    outside := hs
    within := fun _ ha ha' => (not_lt_of_ge ha' ha).elim
    avoids := fun _ _ i hv => hs (hc.1 i hv)
    unique := fun _ ha _ hc' hne => (hne (by omega)).elim
    short := fun _ _ h₁ h₂ => by omega
    single := fun _ ha => by omega
    slots := empty_subset _
    cost := fun _ ha => by omega }
  obtain ⟨A,hA,ht,hn,hmiss⟩ := h.branch hc
  exact ⟨A,hA,ht,by simpa using hn,fun j hj => hmiss j (fun _ _ => hj)⟩

end Wow199.Budget
