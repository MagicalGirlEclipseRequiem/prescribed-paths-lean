import PrescribedPaths.Frame
import PrescribedPaths.TightGlobal
import PrescribedPaths.RaiseTips

/- Move a set of vertices to the separator. The new decomposition has
   additional runs, but every charged row outside that set is still
   an exit of the original component. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {w u : V} {n k : ℕ} {H R S Y I T U : Finset V}

omit [Fintype V] in
private theorem quota_move (hq : Budget.Quota G k S T) (U : Finset V) :
    Budget.Quota G k (S ∪ U) (T \ U) := by
  intro A ha hn
  apply (hq A (ha.trans sdiff_subset) hn).trans
  apply card_le_card
  intro v hv
  obtain ⟨hm,hit⟩ := mem_piecesAt.mp hv
  refine mem_piecesAt.mpr ⟨?_,hit⟩
  rcases mem_union.mp hm with hs | ht
  · exact mem_union_left _ (mem_union_left _ hs)
  by_cases hu : v ∈ U
  · exact mem_union_left _ (mem_union_right _ hu)
  obtain ⟨hvT,hvA⟩ := mem_sdiff.mp ht
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvT,hu⟩,hvA⟩)

omit [Fintype V] in
private theorem raised_openers {F : SimpleGraph (Option V)}
    (g : Gate F (rise p) (n+1) (insert none (S.image some)) (T.image some))
    (hu : U ⊆ T) (on : ∀ z ∈ U, On p n z)
    (gate : Gate F (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((T \ U).image some)) :
    (openers (rise p) (n+1) (insert none ((S ∪ U).image some))
      ((T \ U).image some)).card =
    (openers (rise p) (n+1) (insert none (S.image some)) (T.image some)).card + U.card := by
  have g' : Gate F (rise p) (n+1)
      (insert none (S.image some) ∪ U.image some) (T.image some \ U.image some) := by
    rw [insert_union,← image_union,← image_sdiff _ _ (Option.some_injective V)]
    exact gate
  have hon : ∀ v ∈ U.image some, On (rise p) (n+1) v := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact on_rise_some.mpr (on _ ha)
  have he := g.extra_openers g' (image_subset_image hu) hon
  rw [insert_union,← image_union,← image_sdiff _ _ (Option.some_injective V),
    card_image_of_injective _ (Option.some_injective V)] at he
  exact he

/-- Keep the exit certificates along the shortest decomposition and its
    ledger. Projection preserves the exact set of charged real rows. -/
theorem Configuration.raised_ticket_in {F : SimpleGraph (Option V)}
    (frame : Frame (K3.plus G) F ((T \ U).image some))
    (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k) (t : Piece G Y T)
    (hb : 2 ≤ (I ∩ T).card) (hu : U ⊆ T) (on : ∀ z ∈ U, On p n z)
    (gate : Gate F (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((T \ U).image some))
    (bound : ∀ J ⊆ T \ U, Stable G J → J.card ≤ (I ∩ T).card + U.card) :
    ∃ a : Bank.Ticket G k (S ∪ U) (T \ U) ((I ∩ T).card + U.card),
      (a.E \ U).card ≤ (I ∩ T).card := by
  have g := (d.gate hp hn t).shrink frame.sub gate.toCircuit
  have hop := raised_openers g hu on gate
  rw [d.openers_card T] at hop
  have hb' : 2 ≤ (I ∩ T).card + U.card := by omega
  have : NeZero ((I ∩ T).card + U.card) := ⟨by omega⟩
  have free : ∀ v ∈ (T \ U).image some, F.Adj none v := by
    intro v hv
    apply (frame.keep v hv none ?_).symm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    trivial
  obtain ⟨l,exits⟩ := Budget.loom_of_gate_in frame.sub free hp hn gate hb' hop
  obtain ⟨m,ready,minimal⟩ := l.best (fun _ h i => Budget.lift_indep bound _ h (frame.stable h i))
  obtain ⟨r,hr⟩ := ready.ribbon_with minimal
  obtain ⟨ledger,hl⟩ := r.ledger_with
  have hq := quota_move (Budget.lift_quota d.toSides t hs) (U.image some)
  rw [← image_union,← image_sdiff _ _ (Option.some_injective V)] at hq
  have dis : Disjoint ((S ∪ U).image some) ((T \ U).image some) :=
    gate.split.symm.mono_left (subset_insert _ _)
  obtain ⟨small,charged⟩ := Bank.ticket_of_ledger_with ledger (frame.quota hq) dis
  obtain ⟨lifted,eq⟩ := frame.ticket small
  rw [← eq] at charged
  rw [hl,hr] at charged
  obtain ⟨a,ha⟩ := Bank.project_ticket_with lifted
  have sub : (a.E \ U).image some ⊆ insert none (S.image some) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨hzE,hzU⟩ := mem_sdiff.mp hz
    exact mem_insert_of_mem (mem_image_of_mem _ ((mem_union.mp (a.sub hzE)).resolve_right hzU))
  have prior : ∀ v ∈ (a.E \ U).image some, ∃ z ∈ T.image some, Arc (rise p) (n+1) z v := by
    intro v hv
    have hvE : v ∈ lifted.E := by
      rw [← ha]
      exact image_subset_image sdiff_subset hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (charged hvE)
    obtain ⟨z,hz,e⟩ := exits i
    exact ⟨z,image_subset_image sdiff_subset hz,e⟩
  have hc := g.count_exits sub prior
  rw [card_image_of_injective _ (Option.some_injective V),d.openers_card T] at hc
  exact ⟨a,hc⟩

theorem Configuration.raised_ticket (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k) (t : Piece G Y T)
    (hb : 2 ≤ (I ∩ T).card) (hu : U ⊆ T) (on : ∀ z ∈ U, On p n z)
    (gate : Gate (K3.plus G) (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((T \ U).image some))
    (bound : ∀ J ⊆ T \ U, Stable G J → J.card ≤ (I ∩ T).card + U.card) :
    ∃ a : Bank.Ticket G k (S ∪ U) (T \ U) ((I ∩ T).card + U.card),
      (a.E \ U).card ≤ (I ∩ T).card :=
  d.raised_ticket_in (Frame.refl ..) hp hn hs t hb hu on gate bound

end Wow199
