import PrescribedPaths.OutsideCount

/- The chosen component has either two excess independent vertices
   or a pointwise degree restriction. The latter includes even those
   vertices which were not on the original path. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {n k : ℕ} {x w u : V} {R S Y I T H : Finset V}

theorem Gate.optional_missing (g : Gate G p n S T) (hx : x ∈ T) (off : ¬On p n x) :
    (openers p n S T).card ≤ (missedBy G x T).card + 1 := by
  classical
  let A := (openers p n S T).filter (G.Adj x)
  have few : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    exact by_contra fun e => off (g.shared_on hx hv hw e ev ew)
  have sub : openers p n S T ⊆ missedBy G x T ∪ A := by
    intro v hv
    by_cases e : G.Adj x v
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,e⟩)
    exact mem_union_left _ (mem_missedBy.mpr
      ⟨opener_sub hv,fun h => off (h ▸ opener_on hv),e⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left few _))

theorem missedBy_lift (G : SimpleGraph V) (x : V) (T : Finset V) :
    (missedBy (K3.plus G) (some x) (T.image some)).card = (missedBy G x T).card := by
  have eq : missedBy (K3.plus G) (some x) (T.image some) = (missedBy G x T).image some := by
    ext v
    cases v with
    | none => simp [mem_missedBy]
    | some v => simp [mem_missedBy,K3.plus]
  rw [eq,card_image_of_injective _ (Option.some_injective V)]

def ExtraTwo (G : SimpleGraph V) (I T : Finset V) : Prop :=
  ∃ J ⊆ T, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card

variable [Fintype V]

theorem Firm.missing (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (hx : x ∈ T) :
    (I ∩ T).card ≤ (missedBy G x T).card + 1 ∨
      ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card := by
  have g := d.gate hp hn t.part
  have hx' : some x ∈ T.image some := mem_image_of_mem _ hx
  rw [← d.openers_card T,← missedBy_lift]
  by_cases on : On p n x
  · have sub := image_subset_image (f := (some : V → Option V)) (sdiff_subset : T \ {x} ⊆ T)
    have frame := (rim_frame (K3.plus G) (rise p) (n+1) (T.image some)).mono sub
    rcases t.expose_or_two_in frame (g.toCircuit.rim _) d hp hn hk hs ht hx on with h | h
    · exact .inl (Outside.edge_count g hx' h)
    right
    rwa [d.openers_card T]
  exact .inl (g.optional_missing hx' (mt on_rise_some.mp on))

theorem Firm.alternative (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) :
    ExtraTwo G I T ∨ ∀ x ∈ T, (I ∩ T).card ≤ (missedBy G x T).card + 1 := by
  by_cases h : ExtraTwo G I T
  · exact .inl h
  right
  intro x hx
  rcases t.missing d hp hn hk hs ht hx with easy | ⟨J,hJ,hi,he⟩
  · exact easy
  exact (h ⟨J,hJ.trans sdiff_subset,hi,he⟩).elim

omit [Fintype V] in
theorem Sides.exchange_bound (d : Sides G R S Y I) (t : Piece G Y T)
    {J : Finset V} (hJ : J ⊆ T) (hj : Stable G J) {r : ℕ}
    (ha : ∀ L, Stable G L → L.card ≤ r) :
    S.card + J.card + 2 ≤ r + (I ∩ T).card := by
  obtain ⟨sub,hi,hc⟩ := t.exchange d.inner d.stable hJ hj
  obtain ⟨z,hz⟩ := d.exterior
  let A := (I \ T) ∪ J
  have hn : z ∉ A := fun h => Finset.disjoint_left.mp d.split.1 (sub h) hz
  have bound := ha (insert z A) (by
    intro v hv w hw e
    rcases mem_insert.mp hv with ev | hv' <;> rcases mem_insert.mp hw with ew | hw'
    · exact e.ne (ev.trans ew.symm)
    · exact d.split.2 _ (sub hw') _ hz (ev ▸ e.symm)
    · exact d.split.2 _ (sub hv') _ hz (ew ▸ e)
    exact hi _ hv' _ hw' e)
  rw [card_insert_of_notMem hn] at bound
  have := d.size
  unfold A at bound
  omega

theorem Firm.at_one_extra (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ J, Stable G J → J.card ≤ k+3) :
    S.card = k ∧ ¬ExtraTwo G I T ∧
    (∀ x ∈ T, (I ∩ T).card ≤ (missedBy G x T).card + 1) ∧
    (∀ x ∈ T, On p n x → Exposed (K3.plus G) (rise p) (n+1)
      (insert none (S.image some)) (T.image some) (some x)) := by
  have width := d.wide
  have no : ¬ExtraTwo G I T := by
    rintro ⟨J,hJ,hj,hc⟩
    have := d.toSides.exchange_bound t.part hJ hj ha
    omega
  obtain ⟨J,hJ,hj,hc⟩ := t.surplus
  have := d.toSides.exchange_bound t.part hJ hj ha
  refine ⟨by omega,no,(t.alternative d hp hn hk hs ht).resolve_left no,?_⟩
  intro x hx on
  rcases t.expose_or_two d hp hn hk hs ht hx on with ex | ⟨A,hA,hi,hle⟩
  · exact ex
  exact (no ⟨A,hA.trans sdiff_subset,hi,hle⟩).elim

end Wow199
