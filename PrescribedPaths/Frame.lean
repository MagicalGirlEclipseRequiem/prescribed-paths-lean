import PrescribedPaths.Sheet

/- We may discard edges with both ends outside the region. This does
   not affect any induced tree rooted at a single real row, a class,
   its neighbourhood, or any certificate of the column quotas. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} {G F : SimpleGraph V}
  {T S A B : Finset V} {x y : V} {k b n : ℕ} {p : ℕ → V}

structure Frame (G F : SimpleGraph V) (T : Finset V) : Prop where
  sub : F ≤ G
  keep : ∀ x ∈ T, ∀ y, G.Adj x y → F.Adj x y

theorem Gate.shrink (g : Gate G p n S T) (sub : F ≤ G) (cycle : Circuit F p n) :
    Gate F p n S T := by
  refine ⟨cycle,g.split,fun a ha b hb e => g.border a ha b hb (sub e),?_⟩
  intro q m hq
  exact g.blocked q m ⟨hq.inj,fun i hi => sub (hq.adj i hi)⟩

namespace Frame

theorem refl (G : SimpleGraph V) (T : Finset V) : Frame G G T :=
  ⟨le_rfl,fun _ _ _ e => e⟩

theorem mono (d : Frame G F T) (h : A ⊆ T) : Frame G F A :=
  ⟨d.sub,fun _ ha => d.keep _ (h ha)⟩

theorem hits (d : Frame G F T) (ha : A ⊆ T) : Hits F x A ↔ Hits G x A := by
  constructor
  · rintro ⟨v,hv,e⟩
    exact ⟨v,hv,d.sub e⟩
  rintro ⟨v,hv,e⟩
  exact ⟨v,hv,(d.keep v (ha hv) _ e.symm).symm⟩

theorem stable (d : Frame G F T) (ha : A ⊆ T) (hi : Stable F A) : Stable G A :=
  fun v hv w hw e => hi v hv w hw (d.keep v (ha hv) _ e)

theorem apart (d : Frame G F T) (ha : A ⊆ T) (h : Apart F A B) : Apart G A B :=
  ⟨h.1,fun v hv w hw e => h.2 v hv w hw (d.keep v (ha hv) _ e)⟩

variable [DecidableEq V]

theorem sprout (d : Frame G F T) (h : Sprout F A) (ha : A ⊆ insert x T) :
    Sprout G A := by
  induction h with
  | start v => exact .start _
  | @grow B _ v w hv hw e fresh ih =>
    have hb : B ⊆ insert x T := (subset_insert v B).trans ha
    refine .grow (ih hb) v w hv hw (d.sub e) ?_
    intro z hz ez
    apply fresh z hz
    rcases mem_insert.mp (ha (mem_insert_self ..)) with rfl | h
    · exact (d.keep z ((mem_insert.mp (hb hz)).resolve_left ez.ne.symm) _ ez.symm).symm
    exact d.keep v h _ ez

theorem quota (d : Frame G F T) (h : Budget.Quota G k S T) : Budget.Quota F k S T := by
  intro A ha hn
  apply (h A ha hn).trans
  apply card_le_card
  intro v hv
  obtain ⟨hm,e⟩ := mem_piecesAt.mp hv
  exact mem_piecesAt.mpr ⟨hm,(d.hits ha).mpr e⟩

theorem ticket (d : Frame G F T) (t : Bank.Ticket F k S T b) :
    ∃ a : Bank.Ticket G k S T b, a.E = t.E := by
  have cl := t.classes.1
  refine ⟨⟨t.C,t.z,t.E,⟨cl,t.classes.2.1,fun i j ne =>
    d.apart (cl i) (t.classes.2.2 i j ne)⟩,t.sub,t.size,t.zero,?_,?_⟩,rfl⟩
  · intro j
    apply (t.quota j).trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro v hv
    obtain ⟨hs,hv⟩ := mem_piecesAt.mp hv
    exact mem_piecesAt.mpr ⟨hs,(d.hits (cl j)).mp hv⟩
  intro v hv
  obtain ⟨A,ha,hA,hl,hmiss⟩ := t.tree v hv
  have eq : Budget.tags G t.C v = Budget.tags F t.C v := by
    ext j
    rw [Budget.mem_tags,Budget.mem_tags,d.hits (cl j)]
  refine ⟨A,ha,d.sprout hA (insert_subset_insert v ha),?_,?_⟩
  · unfold Budget.demand
    rw [eq]
    exact hl
  intro j h₁ h₂
  exact d.apart (cl j) (hmiss j (mt (d.hits (cl j)).mp h₁) h₂)

end Frame
end Wow199
