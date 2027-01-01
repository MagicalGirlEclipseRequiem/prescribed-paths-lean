import PrescribedPaths.GateGain

/- A cut immediately after a separator cannot start at another separator.
   Raising vertices of H to the separator therefore preserves the old
   openers and adds their distinct successors. -/

open SimpleGraph Finset Wow190
namespace Wow199.Gate
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {n : ℕ} {S H U : Finset V} {x y : V}

omit [DecidableEq V] in
private theorem next_outside (g : Gate G p n S H) (hx : x ∈ S)
    (e : Arc p n x y) : y ∉ S := by
  obtain ⟨q,gq,he,_,arcs,_,_⟩ := g.cut e.on.1
  have ha : Arc p n x (q 0) := (arcs _ _).mp (.inr ⟨he,rfl⟩)
  have eq := g.toCircuit.out_eq ha e
  exact fun hy => gq.forbid .base (eq.symm ▸ hy) (he.symm ▸ hx)

theorem extra_openers (g : Gate G p n S H) (h : Gate G p n (S ∪ U) (H \ U))
    (hu : U ⊆ H) (on : ∀ u ∈ U, On p n u) :
    (openers p n (S ∪ U) (H \ U)).card = (openers p n S H).card + U.card := by
  have : Nonempty V := ⟨p 0⟩
  choose! f hf using fun u ha => g.toCircuit.next (on u ha)
  have inj : Set.InjOn f (U : Set V) := by
    intro a ha b hb e
    exact g.toCircuit.in_eq (hf a ha) (e.symm ▸ hf b hb)
  have room (a : V) (ha : a ∈ U) : f a ∈ H \ U := by
    have e := hf a ha
    have ho := h.next_outside (mem_union_right _ ha) e
    have hin := (g.border a (hu ha) _ e.on.2 (g.toCircuit.arc_adj e)).resolve_right
      (fun hs => ho (mem_union_left _ hs))
    exact mem_sdiff.mpr ⟨hin,fun hx => ho (mem_union_right _ hx)⟩
  have dis : Disjoint (openers p n S H) (U.image f) := by
    apply Finset.disjoint_left.mpr
    intro v hv hF
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hF
    obtain ⟨_,s,hs,e⟩ := mem_openers.mp hv
    have eq := g.toCircuit.in_eq e (hf a ha)
    exact Finset.disjoint_left.mp g.split (hu ha) (eq ▸ hs)
  have split : openers p n (S ∪ U) (H \ U) = openers p n S H ∪ U.image f := by
    ext v
    rw [mem_openers,mem_union,mem_openers,mem_image]
    constructor
    · rintro ⟨hv,s,hs,e⟩
      rcases mem_union.mp hs with hs | hs
      · exact .inl ⟨(mem_sdiff.mp hv).1,s,hs,e⟩
      exact .inr ⟨s,hs,g.toCircuit.out_eq (hf s hs) e⟩
    rintro (⟨hv,s,hs,e⟩ | ⟨a,ha,rfl⟩)
    · have hs' : s ∈ S ∪ U := mem_union_left _ hs
      exact ⟨mem_sdiff.mpr ⟨hv,fun hU => h.next_outside hs' e (mem_union_right _ hU)⟩,
        s,hs',e⟩
    exact ⟨room a ha,a,mem_union_right _ ha,hf a ha⟩
  rw [split,card_union_of_disjoint dis,card_image_of_injOn inj]

omit [DecidableEq V] in
/-- Each exit to F has a distinct predecessor among the reverse openers. -/
theorem count_exits {F : Finset V} (g : Gate G p n S H) (hf : F ⊆ S)
    (ha : ∀ v ∈ F, ∃ u ∈ H, Arc p n u v) :
    F.card ≤ (openers p n S H).card := by
  have : Nonempty V := ⟨p 0⟩
  choose! f hm he using ha
  rw [← g.equal_tips]
  apply card_le_card_of_injOn f
  · intro v hv
    exact mem_closers.mpr ⟨hm v hv,v,hf hv,he v hv⟩
  intro v hv w hw eq
  exact g.toCircuit.out_eq (he v hv) (eq.symm ▸ he w hw)

end Wow199.Gate
