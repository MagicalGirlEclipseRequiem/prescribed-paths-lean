import PrescribedPaths.Zones
import PrescribedPaths.PricedArms

/- ZoneTwoBase -/
section
/- Availability after reserving a singleton. If a collar is depleted,
   its two sides both have a core representative. The only possible
   visit to its petal then consumes the selected run. -/

open SimpleGraph Finset
namespace Wow199.ThreeRuns

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {i j k : Fin 3} {c : C}

private theorem pair_members {A : Finset V} {x y : V} (h : 2 ≤ A.card)
    (hs : A ⊆ {x,y}) : x ∈ A ∧ y ∈ A := by
  have he : A = {x,y} := eq_of_subset_of_card_le hs (by
    have hc := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at hc
    exact hc.trans h)
  rw [he]
  simp

theorem two_tips_away (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hj : r.L j = r.R j)
    (hs : (sliceOf col (M \ {r.L j}) (some c)).card < 2 ∨
      sliceOf col (M \ {r.L j}) (some c) ⊆ {r.L i, r.R i}) (k : Fin 3) :
    r.L k ∉ sliceOf col (H \ M) (some c) ∧
    r.R k ∉ sliceOf col (H \ M) (some c) := by
  have both : ∃ t, r.L t ∈ sliceOf col M (some c) ∧
      r.R t ∈ sliceOf col M (some c) := by
    by_cases h : r.L j ∈ sliceOf col M (some c)
    · exact ⟨j,h,hj ▸ h⟩
    have he : sliceOf col (M \ {r.L j}) (some c) = sliceOf col M (some c) := by
      apply Subset.antisymm (sliceOf_mono sdiff_subset)
      intro v hv
      obtain ⟨hm,hc⟩ := mem_sliceOf.mp hv
      exact mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,fun e => h ((mem_singleton.mp e) ▸ hv)⟩,hc⟩
    rw [he] at hs
    have hb := (d.arms c).size
    exact ⟨i,pair_members hb (hs.resolve_left (not_lt.mpr hb))⟩
  obtain ⟨t,hl,hr⟩ := both
  exact ⟨fun h => r.gate.independent _ (r.starts t) _ (r.starts k)
    ((d.arms c).cross _ hl _ h),
    fun h => r.gate.reverse.independent _ (r.finishes t) _ (r.finishes k)
    ((d.arms c).cross _ hr _ h)⟩

/-- The third start cannot be in the core. Its private clique then forces
    its entire collar onto the original runs, where there is no room. -/
theorem two_not_confined (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hij : i ≠ j) (hj : r.L j = r.R j)
    (pref : r.L i ∈ M → r.R i ∈ M →
      ∀ h, r.L h ≠ r.R h → r.L h ∈ M ∧ r.R h ∈ M)
    (hl : r.L i ∈ sliceOf col M (some c))
    (hr : r.R i ∈ sliceOf col M (some c))
    (hs : sliceOf col (M \ {r.L j}) (some c) ⊆ {r.L i, r.R i})
    (whole : r.Q i ⊆ sliceOf col H (some c)) : False := by
  obtain ⟨l,hli,hlj⟩ :=
    (show ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ j by decide) i j
  obtain ⟨hm,hc⟩ := mem_sliceOf.mp hl
  have hother : r.L l ∉ M := by
    intro ht
    have same : col (r.L l) = col (r.L i) := by
      by_contra hne
      exact r.gate.independent _ (r.starts l) _ (r.starts i) (d.cross _ ht _ hm hne)
    have hnot : r.L l ∉ ({r.L j} : Finset V) :=
      fun h => (r.tips_ne hlj).1 (mem_singleton.mp h)
    have he := hs (mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨ht,hnot⟩,same.trans hc⟩)
    rw [mem_insert,mem_singleton] at he
    exact he.elim (r.tips_ne hli).1 (r.tips_ne hli).2.1
  have hsingle : r.L l = r.R l := by
    by_contra hne
    exact hother (pref hm (mem_sliceOf.mp hr).1 l hne).1
  have hb : r.L l ∈ H := r.inside l (r.run l).first
  have hp := mem_sdiff.mpr ⟨hb,hother⟩
  obtain ⟨e,he⟩ : ∃ e : C, col (r.L l) = some e := by
    cases h : col (r.L l) with
    | none => exact (hother (d.base _ hb h)).elim
    | some e => exact ⟨e,rfl⟩
  have hne : some e ≠ some c := by
    intro eq
    exact r.gate.independent _ (r.starts l) _ (r.starts i)
      (d.root_adj hp (d.inside hm) ((he.trans eq).trans hc.symm) (r.tips_ne hli).1)
  have hsmall : sliceOf col M (some e) ⊆ {r.L j} := by
    intro v hv
    obtain ⟨vM,ve⟩ := mem_sliceOf.mp hv
    have hvi : col v ≠ col (r.L i) := fun eq => hne ((ve.symm.trans eq).trans hc)
    have hu := r.shared_left (d.inside vM) hli
      ((d.arms e).cross _ hv _ (mem_sliceOf.mpr ⟨hp,he⟩)) (d.cross _ vM _ hm hvi)
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hu
    have hcases : ∀ i j l t : Fin 3, i ≠ j → l ≠ i → l ≠ j →
        t = i ∨ t = j ∨ t = l := by decide
    rcases hcases i j l t hij hli hlj with rfl | rfl | rfl
    · exact (hne (ve.symm.trans (mem_sliceOf.mp (whole ht)).2)).elim
    · rwa [← (r.singleton_iff _).mp hj]
    rw [(r.singleton_iff _).mp hsingle,mem_singleton] at ht
    exact (hother (ht ▸ vM)).elim
  have hn := ((d.arms e).size.trans (card_le_card hsmall))
  rw [card_singleton] at hn
  omega

end Wow199.ThreeRuns

end

/- ZoneTwo -/
section
/- Reserve one singleton and favor a remaining run with a petal tip.
   An occupied petal always has enough unused core for this choice. -/

open SimpleGraph Finset
namespace Wow199.ThreeRuns

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {i j : Fin 3}

theorem two_available (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hij : i ≠ j) (hj : r.L j = r.R j)
    (pref : r.L i ∈ M → r.R i ∈ M →
      ∀ h, r.L h ≠ r.R h → r.L h ∈ M ∧ r.R h ∈ M) :
    Available col H M r.used {r.L j} {r.L i,r.R i} := by
  intro c hs
  apply Finset.disjoint_left.mpr
  intro x hu hx
  obtain ⟨hused,hout⟩ := mem_sdiff.mp hx
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hused
  have hkj : k ≠ j := by
    intro e
    rw [e,(r.singleton_iff j).mp hj] at hk
    exact hout hk
  obtain ⟨hl,hr⟩ := r.two_tips_away d hj hs k
  obtain ⟨a,ha,b,hb,hne,hac,hbc⟩ := r.petal_visit d hk hu hl hr
  have keep (v) (hv : v ∈ r.Q k) (hc : v ∈ sliceOf col M (some c)) :
      v ∈ sliceOf col (M \ {r.L j}) (some c) := by
    obtain ⟨hm,he⟩ := mem_sliceOf.mp hc
    refine mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,?_⟩,he⟩
    rw [← (r.singleton_iff j).mp hj]
    exact Finset.disjoint_left.mp (r.disjoint hkj) hv
  have hcard : 2 ≤ (sliceOf col (M \ {r.L j}) (some c)).card :=
    one_lt_card.mpr ⟨a,keep _ ha hac,b,keep _ hb hbc,hne⟩
  have sub := hs.resolve_left (not_lt.mpr hcard)
  have eq : sliceOf col (M \ {r.L j}) (some c) = {r.L i,r.R i} := by
    apply eq_of_subset_of_card_le sub
    have hp := card_insert_le (r.L i) ({r.R i} : Finset V)
    rw [card_singleton] at hp
    exact hp.trans hcard
  have hki : k = i := by
    by_contra h
    have ht := sub (keep _ ha hac)
    rw [mem_insert,mem_singleton] at ht
    exact Finset.disjoint_left.mp (r.disjoint h) ha
      (ht.elim (fun e => e.symm ▸ (r.run i).first) (fun e => e.symm ▸ (r.run i).last))
  subst k
  have both : ({r.L i,r.R i} : Finset V) ⊆ sliceOf col M (some c) := by
    rw [← eq]
    exact sliceOf_mono sdiff_subset
  apply r.two_not_confined d hij hj pref (both (by simp)) (both (by simp)) sub
  apply r.petal_confined d hk hu hl hr
  intro v hv hm
  have h := sub (keep _ hv hm)
  rwa [mem_insert,mem_singleton] at h

/-- A singleton can be kept whenever one exists. Prefer a core singleton,
    and among nonsingletons prefer a run with an end outside the core. -/
theorem two_of_single (r : ThreeRuns G p n S H) (d : Zones G H M col)
    (hex : ∃ i, r.L i ≠ r.R i) (hs : ∃ j, r.L j = r.R j) :
    ∃ i j, TwoChoice r M col i j := by
  have chooseJ : ∃ j, r.L j = r.R j ∧
      (r.L j ∉ M → ∀ h, r.L h = r.R h → r.L h ∉ M) := by
    by_cases h : ∃ a, r.L a = r.R a ∧ r.L a ∈ M
    · obtain ⟨j,hj,hM⟩ := h
      exact ⟨j,hj,fun hn => (hn hM).elim⟩
    obtain ⟨j,hj⟩ := hs
    exact ⟨j,hj,fun _ a ha hm => h ⟨a,ha,hm⟩⟩
  have chooseI : ∃ i, r.L i ≠ r.R i ∧
      (r.L i ∈ M → r.R i ∈ M → ∀ h, r.L h ≠ r.R h → r.L h ∈ M ∧ r.R h ∈ M) := by
    by_cases h : ∃ a, r.L a ≠ r.R a ∧ ¬ (r.L a ∈ M ∧ r.R a ∈ M)
    · obtain ⟨i,hi,hM⟩ := h
      exact ⟨i,hi,fun hl hr => (hM ⟨hl,hr⟩).elim⟩
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,hi,fun _ _ a ha => ?_⟩
    by_contra hn
    exact h ⟨a,ha,hn⟩
  obtain ⟨j,hj,pj⟩ := chooseJ
  obtain ⟨i,hi,pi⟩ := chooseI
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
  exact ⟨i,j,hij,hi,hj,r.two_available d hij hj pi,pj,pi⟩

theorem two_choice (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (hex : ∃ i, r.L i ≠ r.R i)
    (h : (∃ i, r.L i = r.R i ∧ r.L i ∉ M) ∨
      (∃ i j, i ≠ j ∧ r.L i = r.R i ∧ r.L j = r.R j)) :
    ∃ i j, TwoChoice r M col i j := by
  apply r.two_of_single dz hex
  rcases h with ⟨i,hi,_⟩ | ⟨i,_,_,hi,_⟩ <;> exact ⟨i,hi⟩

end Wow199.ThreeRuns

end

/- ZoneTwoBalanceBase -/
section
/- If two requests fail the balance test, exactly one color uses a
   free piece. Every other color must use just its rooted pieces. -/

open SimpleGraph Finset
namespace Wow199.TwoChoice

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M U D Z : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j : Fin 3} {t : Option C} {v : V}

theorem excess_class [Nontrivial C] (hd : D.card = 2) (hs : D ⊆ U)
    (hp : Prices col H M Z D U) (hn : ¬ Balanced col D U) :
    ∃ t, (sliceOf col U t).card = 2 ∧ (sliceOf col D t).card ≤ 1 ∧
      ∀ c, c ≠ t → (sliceOf col U c).card = (sliceOf col D c).card := by
  obtain ⟨t,ht⟩ := not_forall.mp hn
  obtain ⟨a⟩ := (inferInstance : Nonempty C)
  obtain ⟨b,hba⟩ := exists_ne a
  have pos (z : C) := (hp (some z)).nonzero (by simp)
  have room : (sliceOf col U t).card + 1 ≤ U.card := by
    obtain ⟨z,hz⟩ : ∃ z : C, t ≠ some z := by
      by_cases e : t = some a
      · exact ⟨b,by rw [e]; simp [hba.symm]⟩
      exact ⟨a,e⟩
    have h := card_le_card (union_subset (sliceOf_sub col U t) (sliceOf_sub col U (some z)))
    rw [card_union_of_disjoint (sliceOf_disjoint _ _ hz)] at h
    exact (Nat.add_le_add_left (pos z) _).trans h
  have htwo : (sliceOf col U t).card ≤ 2 := by
    by_cases e : t = none
    · subst t
      rcases (hp none).plain rfl with h | ⟨he,hm⟩
      · exact h
      have ha := pos a
      have hb := pos b
      have hall := Wow190.triple (sliceOf_sub col U none) (sliceOf_sub col U (some a))
        (sliceOf_sub col U (some b)) (sliceOf_disjoint _ _ (by simp))
        (sliceOf_disjoint _ _ (by simp)) (sliceOf_disjoint _ _ (by simp [hba.symm]))
      omega
    exact (hp t).positive e
  have hplus := slice_plus (col := col) hs t
  refine ⟨t,by omega,by omega,?_⟩
  intro c hne
  apply le_antisymm _ (hp c).roots
  by_contra! h
  have := slice_gap (col := col) hs hne h
  omega

theorem supported (dz : Zones G H M col)
    (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (he : ∀ c, c ≠ t → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card)
    (hv : v ∈ H) (hne : v ≠ r.L j) (ht : col v ≠ t) :
    col v = col (r.L i) ∨ col v = col (r.R i) := by
  have pos : 1 ≤ (sliceOf col U (col v)).card := by
    by_cases e : col v = none
    · exact (hp _).core ⟨v,mem_sliceOf.mpr ⟨mem_sdiff.mpr
        ⟨dz.base _ hv e,fun h => hne (mem_singleton.mp h)⟩,rfl⟩⟩
    exact (hp _).nonzero e
  rw [he _ ht] at pos
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨hxD,hcol⟩ := mem_sliceOf.mp hx
  rw [mem_insert,mem_singleton] at hxD
  rcases hxD with rfl | rfl
  · exact .inl hcol.symm
  exact .inr hcol.symm

theorem petal_both (h : TwoChoice r M col i j)
    (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (he : ∀ c, c ≠ t → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card)
    (hv : v ∈ ({r.L i,r.R i} : Finset V)) (hM : v ∉ M) (ht : col v ≠ t) :
    col (r.L i) = col v ∧ col (r.R i) = col v := by
  have pos := (hp (col v)).petal ⟨v,in_own _ hv,hM⟩
  rw [he _ ht] at pos
  have eq := eq_of_subset_of_card_le (sliceOf_sub col {r.L i,r.R i} (col v))
    ((card_pair h.2.1).le.trans pos)
  constructor
  · exact (mem_sliceOf.mp (show r.L i ∈ sliceOf col {r.L i,r.R i} (col v)
      by rw [eq]; simp)).2
  exact (mem_sliceOf.mp (show r.R i ∈ sliceOf col {r.L i,r.R i} (col v)
    by rw [eq]; simp)).2

theorem singleton_color (dz : Zones G H M col)
    (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (he : ∀ c, c ≠ t → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card)
    {l : Fin 3} (hli : l ≠ i) (hl : r.L l = r.R l) (hM : r.L l ∉ M) :
    col (r.L l) = t := by
  by_contra ht
  have hpos := (hp (col (r.L l))).nonzero
    (fun e => hM (dz.base _ (r.inside l (r.run l).first) e))
  rw [he _ ht] at hpos
  obtain ⟨v,hv⟩ := card_pos.mp hpos
  obtain ⟨hd,hc⟩ := mem_sliceOf.mp hv
  rw [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact r.petal_left_ne dz hM hli hc.symm
  rw [hl] at hM hc
  exact r.petal_right_ne dz hM hli hc.symm

end Wow199.TwoChoice

end

/- ZoneTwoBalance -/
section
/- Isolate the only obstruction to balancing the two requested terminals.
   A second singleton would force an additional positive color. -/

open SimpleGraph Finset
namespace Wow199.TwoChoice

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M U : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j l : Fin 3} {t : Option C}

private theorem third_outside (dz : Zones G H M col) (f : Fin 3 → V)
    (hinj : Function.Injective f) (hs : ∀ a b, ¬ G.Adj (f a) (f b))
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hj : f j ∈ M) (hl : f l ∈ M) : f i ∉ M := by
  intro hi
  have sub : univ.image f ⊆ M := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    have hc : ∀ i j l a : Fin 3, i ≠ j → l ≠ i → l ≠ j →
        a = i ∨ a = j ∨ a = l := by decide
    rcases hc i j l a hij hli hlj with rfl | rfl | rfl
    · exact hi
    · exact hj
    exact hl
  have stab : Stable G (univ.image f) := by
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact hs x y
  have hn := (stable_le_independence sub stab).trans dz.small
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at hn
  omega

private theorem no_spare (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (hj : r.L j ∈ M) (ht : t ≠ none)
    (hm : (sliceOf col U t).card = 2) (hd : (sliceOf col {r.L i,r.R i} t).card ≤ 1)
    (hl : col (r.L i) ≠ t) (hr : col (r.R i) ≠ t) : False := by
  have sub : sliceOf col {r.L i,r.R i} t ⊆ M := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_sliceOf.mp hv
    rw [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (hl he).elim
    exact (hr he).elim
  rcases (hp t).unused ht hd sub with he | ⟨v,hv,hvM,_⟩
  · omega
  rw [mem_singleton] at hv
  exact (mem_sdiff.mp hvM).2 (hv.symm ▸ hj)

private theorem both_petals [Nontrivial C] (h : TwoChoice r M col i j)
    (dz : Zones G H M col) (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (hj : r.L j ∈ M) (hl : r.L i ∉ M) (hr : r.R i ∉ M)
    (hm : (sliceOf col U t).card = 2) (hd : (sliceOf col {r.L i,r.R i} t).card ≤ 1)
    (he : ∀ c, c ≠ t → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card) : False := by
  have outside : col (r.L i) ≠ t ∨ col (r.R i) ≠ t := by
    by_contra! e
    have sub : ({r.L i,r.R i} : Finset V) ⊆ sliceOf col {r.L i,r.R i} t := by
      intro v hv
      refine mem_sliceOf.mpr ⟨hv,?_⟩
      rw [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact e.1
      exact e.2
    have hn := (card_le_card sub).trans hd
    rw [card_pair h.2.1] at hn
    omega
  have same : col (r.R i) = col (r.L i) := by
    rcases outside with hne | hne
    · exact (h.petal_both hp he (by simp) hl hne).2
    exact (h.petal_both hp he (by simp) hr hne).1.symm
  have ht : t = none := by
    by_contra hne
    rw [same] at outside
    exact no_spare hp hj hne hm hd (outside.elim id id) (by rw [same]; exact outside.elim id id)
  obtain ⟨a,ha⟩ : ∃ a : C, col (r.L i) = some a := by
    cases e : col (r.L i) with
    | none => exact (hl (dz.base _ (r.inside i (r.run i).first) e)).elim
    | some a => exact ⟨a,rfl⟩
  obtain ⟨b,hba⟩ := exists_ne a
  have hb := (hp (some b)).nonzero (by simp)
  rw [he _ (by simp [ht])] at hb
  obtain ⟨v,hv⟩ := card_pos.mp hb
  obtain ⟨hv,hc⟩ := mem_sliceOf.mp hv
  rw [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hba (Option.some.inj (hc.symm.trans ha))
  exact hba (Option.some.inj (hc.symm.trans (same.trans ha)))

theorem balance [Nontrivial C] (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hh : (∃ l, l ≠ j ∧ r.L l = r.R l) ∨ r.L j ∉ M)
    (hs : Supply G col H M r.used {r.L j} {r.L i,r.R i} U)
    (hp : Prices col H M {r.L j} {r.L i,r.R i} U)
    (hn : ¬ Balanced col {r.L i,r.R i} U) :
    r.L j ∉ M ∧ (sliceOf col U (col (r.L j))).card = 2 ∧
    (∀ c, c ≠ col (r.L j) → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card) := by
  obtain ⟨t,hm,hd,he⟩ := excess_class (card_pair h.2.1) hs.roots hp hn
  have out : r.L j ∉ M := by
    intro hj
    obtain ⟨l,hlj,hl⟩ := hh.resolve_right (fun hn => hn hj)
    have hli : l ≠ i := fun e => h.2.1 (e ▸ hl)
    by_cases hm' : r.L l ∈ M
    · have hL := third_outside dz r.L r.left_inj
        (fun a b => r.gate.independent _ (r.starts a) _ (r.starts b))
        h.1 hli hlj hj hm'
      have hR := third_outside dz r.R r.right_inj
        (fun a b => r.gate.reverse.independent _ (r.finishes a) _ (r.finishes b))
        h.1 hli hlj (h.2.2.1 ▸ hj) (hl ▸ hm')
      exact h.both_petals dz hp hj hL hR hm hd he
    have ec := singleton_color dz hp he hli hl hm'
    subst t
    refine no_spare hp hj (fun e => hm' (dz.base _ (r.inside l (r.run l).first) e))
      hm hd (r.petal_left_ne dz hm' hli).symm ?_
    rw [hl] at hm' ⊢
    exact (r.petal_right_ne dz hm' hli).symm
  have eq := singleton_color dz hp he h.1.symm h.2.2.1 out
  exact ⟨out,by rwa [eq],by rwa [eq]⟩

theorem exceptional (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hp : Prices col H M {r.L j} {r.L i,r.R i} U) (hJ : r.L j ∉ M)
    (hEq : ∀ c, c ≠ col (r.L j) → (sliceOf col U c).card =
      (sliceOf col {r.L i,r.R i} c).card) :
    r.L i ∈ M ∧ r.R i ∈ M ∧ (∀ l, r.L l = r.R l → l = j) := by
  obtain ⟨l,hli,hlj⟩ :=
    (show ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ j by decide) i j
  have hJR : r.R j ∉ M := h.2.2.1 ▸ hJ
  have fl : col (r.L i) ≠ col (r.L j) := (r.petal_left_ne dz hJ h.1.symm).symm
  have fr : col (r.R i) ≠ col (r.L j) := by
    rw [h.2.2.1]
    exact (r.petal_right_ne dz hJR h.1.symm).symm
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    have same := (h.petal_both hp hEq (by simp) hn fl).2
    have hcol := supported dz hp hEq (r.inside l (r.run l).first) (r.tips_ne hlj).1
      (r.petal_left_ne dz hJ hlj.symm).symm
    exact r.petal_left_ne dz hn hli.symm (hcol.elim id (fun e => e.trans same)).symm
  · by_contra hn
    have same := (h.petal_both hp hEq (by simp) hn fr).1
    have hcol := supported dz hp hEq (r.inside l (r.run l).last) (r.tips_ne hlj).2.2.1
      (by rw [h.2.2.1]; exact (r.petal_right_ne dz hJR hlj.symm).symm)
    exact r.petal_right_ne dz hn hli.symm (hcol.elim (fun e => e.trans same) id).symm
  intro a ha
  by_contra haj
  have hai : a ≠ i := fun e => h.2.1 (e ▸ ha)
  have hout := h.2.2.2.2.1 hJ a ha
  exact r.petal_left_ne dz hout haj (singleton_color dz hp hEq hai ha hout)

end Wow199.TwoChoice

end
