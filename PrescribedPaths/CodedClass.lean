import PrescribedPaths.AllTargets

open SimpleGraph Finset
namespace Wow199.Alpha

/-- Refine the old labels by components of the graph induced on E.
    Every component is either a clique or rich at each of its vertices. -/
theorem split_color {V I : Type} [DecidableEq V] {F : SimpleGraph V}
    {E : Finset V} {f : V → I}
    (same : ∀ x ∈ E, ∀ y ∈ E, F.Adj x y → f x = f y) :
    ∃ g : V → Finset V,
      (∀ x ∈ E, ∀ y ∈ E, F.Adj x y → g x = g y) ∧
      (∀ x ∈ E, ∀ y ∈ E, g x = g y → f x = f y) ∧
      (∀ z, ¬RichLabel F E g z → ∀ x ∈ E, ∀ y ∈ E, g x = z → g y = z →
        x ≠ y → F.Adj x y) := by
  classical
  -- The component of x is the least subset of E containing x and
  -- closed under edges of E. This description gives induction directly.
  let g : V → Finset V := fun x => E.filter fun y =>
    ∀ P : V → Prop, P x → (∀ u ∈ E, ∀ v ∈ E, P u → F.Adj u v → P v) → P y
  have step {x y : V} (hx : x ∈ E) (hy : y ∈ E) (e : F.Adj x y) : g x ⊆ g y := by
    intro w hw
    obtain ⟨hw,all⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,fun P start next =>
      all P (next y hy x hx start e.symm) next⟩
  have along : ∀ x ∈ E, ∀ y ∈ E, F.Adj x y → g x = g y := fun _ hx _ hy e =>
    Finset.Subset.antisymm (step hx hy e) (step hy hx e.symm)
  have reach {x y : V} (hy : y ∈ E) (eq : g x = g y) (P : V → Prop)
      (start : P x) (next : ∀ u ∈ E, ∀ v ∈ E, P u → F.Adj u v → P v) : P y := by
    have mem : y ∈ g x := by
      rw [eq]
      exact mem_filter.mpr ⟨hy,fun _ init _ => init⟩
    exact (mem_filter.mp mem).2 P start next
  refine ⟨g,along,?_,?_⟩
  · intro x _ y hy eq
    exact reach hy eq (fun u => f x = f u) rfl
      (fun u hu v hv h e => h.trans (same u hu v hv e))
  intro z poor x hx y hy gx gy ne
  unfold RichLabel at poor
  obtain ⟨v,hv⟩ := not_forall.mp poor
  obtain ⟨pv,missing⟩ := not_imp.mp hv
  -- Leaving the closed neighbourhood of v would exhibit v as a leaf
  -- of an induced three-vertex path.
  have near (w : V) (hw : w ∈ E) (gw : g w = z) : v = w ∨ F.Adj v w := by
    have hit : g w = z ∧ (v = w ∨ F.Adj v w) := by
      refine reach hw (pv.2.trans gw.symm) (fun t => g t = z ∧ (v = t ∨ F.Adj v t))
        ⟨pv.2,.inl rfl⟩ ?_
      intro u hu t ht h e
      have gt := (along u hu t ht e).symm.trans h.1
      refine ⟨gt,?_⟩
      rcases h.2 with eq | vu
      · exact .inr (eq.symm ▸ e)
      by_cases eq : v = t
      · exact .inl eq
      refine .inr ?_
      by_contra no
      exact missing ⟨v,t,u,pv,⟨ht,gt⟩,⟨hu,h.1⟩,eq,no,vu,e,.inl rfl⟩
    exact hit.2
  -- Two nonadjacent neighbours would instead put v in the middle.
  rcases near x hx gx with rfl | vx
  · exact (near y hy gy).resolve_left ne
  rcases near y hy gy with rfl | vy
  · exact vx.symm
  by_contra no
  exact missing ⟨x,y,v,⟨hx,gx⟩,⟨hy,gy⟩,pv,ne,no,vx.symm,vy,.inr (.inr rfl)⟩

end Wow199.Alpha
