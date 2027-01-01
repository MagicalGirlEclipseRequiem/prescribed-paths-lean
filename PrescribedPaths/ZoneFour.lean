import PrescribedPaths.Zones
import PrescribedPaths.PricedArms

/- ZoneFour -/
section
/- Choose a start outside the core and a finish outside the core.
   If they lie on different runs there are at most two core requests.
   When these exhaust a positive class, both tips of the third run
   lie outside the core, so switching to that run frees a request. -/

open SimpleGraph Finset
namespace Wow199.ThreeRuns

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M D : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {i j : Fin 3}

private theorem outside_tip (dz : Zones G H M col) (f : Fin 3 → V)
    (hinj : Function.Injective f) (hi : ∀ i j, ¬G.Adj (f i) (f j)) :
    ∃ i, f i ∉ M := by
  by_contra! hall
  have sub : univ.image f ⊆ M := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact hall a
  have stab : Stable G (univ.image f) := by
    intro v hv w hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    exact hi a b
  have h := (stable_le_independence sub stab).trans dz.small
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at h
  omega

private theorem spare (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (h : ∀ c, ¬sliceOf col M (some c) ⊆ D) : Available col H M r.used ∅ D := by
  intro c hc
  rw [sdiff_empty] at hc
  exact (hc.elim (not_lt.mpr (dz.arms c).size) (h c)).elim

private theorem one_core (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (hij : i ≠ j) (hi : r.L i ≠ r.R i) (hj : r.L j ≠ r.R j)
    (hl : r.L i ∉ M) (hr : r.R i ∉ M) (h : r.L j ∉ M) :
    FourChoice r M col i j := by
  refine ⟨hij,hi,hj,r.petal_left_ne dz hl hij,r.petal_right_ne dz hr hij,r.spare dz ?_⟩
  intro c sub
  have only : sliceOf col M (some c) ⊆ {r.R j} := by
    intro v hv
    have hm := (mem_sliceOf.mp hv).1
    have hd := sub hv
    simp only [mem_insert] at hd
    exact ((hd.resolve_left (fun e => hl (e ▸ hm))).resolve_left
      (fun e => hr (e ▸ hm))).resolve_left (fun e => h (e ▸ hm))
  have := (dz.arms c).size.trans (card_le_card only)
  rw [card_singleton] at this
  omega

private theorem other_two (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  exact (show ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i

private theorem initial_pair (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (hc : ∀ i, r.L i = r.R i → r.L i ∈ M)
    (hone : ∀ i j, r.L i = r.R i → r.L j = r.R j → i = j) :
    ∃ i j, i ≠ j ∧ r.L i ≠ r.R i ∧ r.L j ≠ r.R j ∧
      r.L i ∉ M ∧ (r.R i ∉ M ∨ r.R j ∉ M) := by
  obtain ⟨i,hi⟩ := outside_tip dz r.L r.left_inj
    (fun a b => r.gate.independent _ (r.starts a) _ (r.starts b))
  obtain ⟨j,hj⟩ := outside_tip dz r.R r.right_inj
    (fun a b => r.gate.reverse.independent _ (r.finishes a) _ (r.finishes b))
  have hin : r.L i ≠ r.R i := fun e => hi (hc i e)
  by_cases he : i = j
  · subst j
    obtain ⟨a,b,hia,hib,hab⟩ := other_two i
    by_cases ha : r.L a = r.R a
    · exact ⟨i,b,hib,hin,fun h => hab (hone a b ha h),hi,.inl hj⟩
    exact ⟨i,a,hia,hin,ha,hi,.inl hj⟩
  exact ⟨i,j,he,hin,fun e => hj (e ▸ hc j e),hi,.inr hj⟩

/-- A positive core used up by this pair has one request on each side. -/
private theorem both_sides (r : ThreeRuns G p n S H)
    (dz : Zones G H M col) {c : C}
    (hl : r.L i ∉ M) (hr : r.R i ∉ M ∨ r.R j ∉ M)
    (he : sliceOf col M (some c) ⊆ {r.L i,r.R i,r.L j,r.R j}) :
    r.L j ∈ sliceOf col M (some c) ∧ ∃ t, r.R t ∈ sliceOf col M (some c) := by
  let A := sliceOf col M (some c)
  have trim : ∀ v ∈ A, v = r.R i ∨ v = r.L j ∨ v = r.R j := by
    intro v hv
    have hm := (mem_sliceOf.mp hv).1
    have hd := he hv
    simp only [mem_insert,mem_singleton] at hd
    exact hd.resolve_left (fun e => hl (e ▸ hm))
  obtain ⟨t,rows⟩ : ∃ t, ∀ v ∈ A, v = r.L j ∨ v = r.R t := by
    rcases hr with h | h
    · exact ⟨j,fun v hv => (trim v hv).resolve_left
        (fun e => h (e ▸ (mem_sliceOf.mp hv).1))⟩
    refine ⟨i,fun v hv => ?_⟩
    rcases trim v hv with h' | h' | h'
    · exact .inr h'
    · exact .inl h'
    exact (h (h' ▸ (mem_sliceOf.mp hv).1)).elim
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (dz.arms c).size
  rcases rows a ha with ea | ea
  · have eb := (rows b hb).resolve_left (fun eb => hne (ea.trans eb.symm))
    exact ⟨ea ▸ ha,t,eb ▸ hb⟩
  have eb := (rows b hb).resolve_right (fun eb => hne (ea.trans eb.symm))
  exact ⟨eb ▸ hb,t,ea ▸ ha⟩

theorem four_choice (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (hc : ∀ i, r.L i = r.R i → r.L i ∈ M)
    (hone : ∀ i j, r.L i = r.R i → r.L j = r.R j → i = j) :
    ∃ i j, FourChoice r M col i j := by
  obtain ⟨i,j,hij,hi,hj,hl,hr⟩ := r.initial_pair dz hc hone
  by_cases h : ∀ c, ¬sliceOf col M (some c) ⊆ {r.L i,r.R i,r.L j,r.R j}
  · refine ⟨i,j,hij,hi,hj,r.petal_left_ne dz hl hij,?_,r.spare dz h⟩
    exact hr.elim (fun h' => r.petal_right_ne dz h' hij)
      (fun h' => (r.petal_right_ne dz h' hij.symm).symm)
  push Not at h
  obtain ⟨c,he⟩ := h
  obtain ⟨hL,t,hR⟩ := r.both_sides dz hl hr he
  obtain ⟨k,hki,hkj⟩ := (show ∀ a b : Fin 3, a ≠ b → ∃ k, k ≠ a ∧ k ≠ b by decide) i j hij
  have miss : ∀ v ∈ r.Q k, v ∈ M → col v ≠ some c := by
    intro v hv hm heq
    have hout := he (mem_sliceOf.mpr ⟨hm,heq⟩)
    have hni := Finset.disjoint_left.mp (r.disjoint hki) hv
    have hnj := Finset.disjoint_left.mp (r.disjoint hkj) hv
    simp only [mem_insert,mem_singleton] at hout
    rcases hout with rfl | rfl | rfl | rfl
    · exact hni (r.run i).first
    · exact hni (r.run i).last
    · exact hnj (r.run j).first
    exact hnj (r.run j).last
  have hkl : r.L k ∉ M := by
    intro hk
    obtain ⟨hm,hcol⟩ := mem_sliceOf.mp hL
    exact r.gate.independent _ (r.starts k) _ (r.starts j)
      (dz.cross _ hk _ hm (fun e => miss _ (r.run k).first hk (e.trans hcol)))
  have hkr : r.R k ∉ M := by
    intro hk
    obtain ⟨hm,hcol⟩ := mem_sliceOf.mp hR
    exact r.gate.reverse.independent _ (r.finishes k) _ (r.finishes t)
      (dz.cross _ hk _ hm (fun e => miss _ (r.run k).last hk (e.trans hcol)))
  exact ⟨k,i,r.one_core dz hki (fun e => hkl (hc k e)) hi hkl hkr hl⟩

end Wow199.ThreeRuns

end

/- ZoneFourBalance -/
section
/- The only class that can use three fragments is the unlabelled core.
   One prescribed start is in a private clique. Its class needs at least
   two fragments and another positive class supplies at least one more. -/

open SimpleGraph Finset
namespace Wow199.FourChoice

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M U : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j : Fin 3}

private theorem four_card (h : FourChoice r M col i j) :
    ({r.L i,r.R i,r.L j,r.R j} : Finset V).card = 4 := by
  obtain ⟨hij,hi,hj,_⟩ := h
  obtain ⟨hLL,hLR,hRL,hRR⟩ := r.tips_ne hij
  simp [hi,hj,hLL,hLR,hRL,hRR]

private theorem two_positive (h : FourChoice r M col i j) (dz : Zones G H M col)
    (hp : Prices col H M ∅ {r.L i,r.R i,r.L j,r.R j} U) :
    ∃ a : C, 2 ≤ (sliceOf col U (some a)).card := by
  obtain ⟨x,hx,hh,hm⟩ : ∃ x ∈ ({r.L i,r.R i,r.L j,r.R j} : Finset V), x ∈ H ∧ x ∉ M := by
    by_cases hi : r.L i ∈ M
    · have hj : r.L j ∉ M := fun hj => r.gate.independent _ (r.starts i) _ (r.starts j)
        (dz.cross _ hi _ hj h.2.2.2.1)
      exact ⟨r.L j,by simp,r.inside j (r.run j).first,hj⟩
    exact ⟨r.L i,by simp,r.inside i (r.run i).first,hi⟩
  cases e : col x with
  | none => exact (hm (dz.base x hh e)).elim
  | some a => exact ⟨a,(hp (some a)).petal ⟨x,mem_sliceOf.mpr ⟨hx,e⟩,hm⟩⟩

variable [Nontrivial C]

theorem balance (h : FourChoice r M col i j) (dz : Zones G H M col)
    (hs : Supply G col H M r.used ∅ {r.L i,r.R i,r.L j,r.R j} U)
    (hp : Prices col H M ∅ {r.L i,r.R i,r.L j,r.R j} U) :
    Balanced col {r.L i,r.R i,r.L j,r.R j} U := by
  intro t
  have hd := h.four_card
  have hs' := slice_plus (col := col) hs.roots t
  by_cases ht : t = none
  · subst t
    rcases (hp none).plain rfl with hm | ⟨he,hm⟩
    · omega
    obtain ⟨a,ha⟩ := h.two_positive dz hp
    obtain ⟨b,hba⟩ := exists_ne a
    have hb := (hp (some b)).nonzero (by simp)
    have hall := Wow190.triple (sliceOf_sub col U none) (sliceOf_sub col U (some a))
      (sliceOf_sub col U (some b)) (sliceOf_disjoint _ _ (by simp))
      (sliceOf_disjoint _ _ (by simp)) (sliceOf_disjoint _ _ (by simp [hba.symm]))
    omega
  have hm := (hp t).positive ht
  omega

theorem contradiction (h : FourChoice r M col i j) (dz : Zones G H M col)
    (hs : Supply G col H M r.used ∅ {r.L i,r.R i,r.L j,r.R j} U)
    (hp : Prices col H M ∅ {r.L i,r.R i,r.L j,r.R j} U) : False := by
  have hb := h.balance dz hs hp
  have hd := h.four_card
  obtain ⟨W,hsub,hw,hbundle⟩ := hs
  rw [sdiff_empty] at hsub hw
  apply h.impossible hbundle dz.cross hw hsub
  intro t
  have := hb t
  omega

end Wow199.FourChoice

end
