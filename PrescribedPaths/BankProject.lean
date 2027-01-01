import PrescribedPaths.Sheet

/- A ticket in the graph with an added universal vertex uses only real
   rows and real vertices. Project its classes and tree witnesses together. -/
open SimpleGraph Finset
namespace Wow199.Bank

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {S H A B : Finset V} {x : V} {k b : ℕ}

private theorem project_hits :
    Hits (K3.plus G) (some x) (A.image some) ↔ Hits G x A := by
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact ⟨u,hu,e⟩
  rintro ⟨v,hv,e⟩
  exact ⟨some v,mem_image_of_mem _ hv,e⟩

private theorem project_apart
    (h : Apart (K3.plus G) (A.image some) (B.image some)) : Apart G A B := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro v ha hb
    exact Finset.disjoint_left.mp h.1 (mem_image_of_mem some ha) (mem_image_of_mem some hb)
  intro v hv w hw e
  exact h.2 (some v) (mem_image_of_mem _ hv) (some w) (mem_image_of_mem _ hw) e

private theorem project_pieces (G : SimpleGraph V) (A S : Finset V) :
    piecesAt (K3.plus G) (A.image some) (S.image some) = (piecesAt G A S).image some := by
  ext v
  constructor
  · intro hv
    obtain ⟨hs,hh⟩ := mem_piecesAt.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (mem_piecesAt.mpr ⟨hx,project_hits.mp hh⟩)
  intro hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hs,hh⟩ := mem_piecesAt.mp hx
  exact mem_piecesAt.mpr ⟨mem_image_of_mem _ hs,project_hits.mpr hh⟩

/-- Transfer a ticket supported on original vertices from the enlarged
    graph to the original graph, with the same quota and column count. -/
theorem project_ticket_with (t : Ticket (K3.plus G) k (S.image some) (H.image some) b) :
    ∃ s : Ticket G k S H b, s.E.image some = t.E := by
  choose C hC using (fun j => take_some (t.classes.1 j))
  have he (j : Fin b) : t.C j = (C j).image some := (hC j).2.1
  obtain ⟨E,hE,heE,hsize⟩ := take_some t.sub
  have hdem (x : V) : Budget.demand (K3.plus G) t.C (some x) = Budget.demand G C x := by
    unfold Budget.demand
    congr 1
    ext j
    rw [Budget.mem_tags,Budget.mem_tags,he,project_hits]
  refine ⟨⟨C,fun x => t.z (some x),E,?_,hE,hsize.symm.trans_le t.size,?_,?_,?_⟩,heE.symm⟩
  · refine ⟨fun j => (hC j).1,?_,?_⟩
    · intro j
      obtain ⟨v,hv⟩ := t.classes.2.1 j
      rw [he j] at hv
      obtain ⟨u,hu,_⟩ := mem_image.mp hv
      exact ⟨u,hu⟩
    intro i j hij
    have ha := t.classes.2.2 i j hij
    rw [he i,he j] at ha
    exact project_apart ha
  · intro x hx j
    apply t.zero (some x) _ j
    rw [heE]
    simpa using hx
  · intro j
    have hq := t.quota j
    rw [he j,project_pieces,card_image_of_injective _ (Option.some_injective V),
      heE,sum_image (Option.some_injective V).injOn] at hq
    exact hq
  intro x hx
  obtain ⟨P,hP,hp,hl,ha⟩ := t.tree (some x) (mem_image_of_mem _ hx)
  obtain ⟨Q,hQ,rfl,hcard⟩ := take_some hP
  obtain ⟨B,hB,hb⟩ := Budget.project_sprout hp (by simp)
  rw [← image_insert] at hB
  have eq : insert x Q = B := image_injective (Option.some_injective V) hB
  rw [hdem,hcard] at hl
  refine ⟨Q,hQ,eq.symm ▸ hb,hl,?_⟩
  intro j hn hz
  have hn' : ¬ Hits (K3.plus G) (some x) (t.C j) := by
    rwa [he j,project_hits]
  have hsep := ha j hn' hz
  rw [he j] at hsep
  exact project_apart hsep

theorem project_ticket (t : Ticket (K3.plus G) k (S.image some) (H.image some) b) :
    Nonempty (Ticket G k S H b) := by
  obtain ⟨s,_⟩ := project_ticket_with t
  exact ⟨s⟩

end Wow199.Bank
