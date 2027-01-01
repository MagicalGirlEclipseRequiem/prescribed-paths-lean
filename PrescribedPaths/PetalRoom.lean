import PrescribedPaths.PetalPlan

/- PetalBalanceCount -/
section
/- Count the tips outside a given color. Every shut run removes exactly
   two tips of its own color, even if it is a singleton. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S U D W : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X K : Finset (Fin b)} {col : V → Option C}

def away (col : V → Option C) (t : Option C) (U : Finset V) : Finset V :=
  U.filter (fun v => col v ≠ t)

def unpicked (r : ManyRuns G p n S H b) (X : Finset (Fin b)) : Finset V :=
  (univ \ X).image r.L

def otherClosed (r : ManyRuns G p n S H b) (X : Finset (Fin b))
    (col : V → Option C) (t : Option C) : Finset (Fin b) :=
  (r.shut X col).filter (fun i => col (r.L i) ≠ t)

def spare (col : V → Option C) (t : Option C) (D U : Finset V) : Finset V :=
  away col t U \ away col t D

theorem away_card (col : V → Option C) (t : Option C) (U : Finset V) :
    (away col t U).card + (sliceOf col U t).card = U.card := by
  have eq : away col t U = U \ sliceOf col U t := by
    ext x
    simp only [away,mem_filter,mem_sdiff,mem_sliceOf]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (sliceOf_sub ..)

theorem spare_card (hu : D ⊆ U) (col : V → Option C) (t : Option C) :
    (spare col t D U).card + (away col t D).card = (away col t U).card := by
  apply card_sdiff_add_card_eq_card
  exact filter_subset_filter _ hu

private theorem away_union (col : V → Option C) (t : Option C)
    (h : Disjoint D W) :
    (away col t (D ∪ W)).card = (away col t D).card + (away col t W).card := by
  unfold away
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]

omit [NeZero b] in
private theorem tip_split (f : Fin b → V) (hf : Function.Injective f)
    (hs : K ⊆ X) (col : V → Option C) (t : Option C) :
    (away col t ((X \ K).image f)).card + (K.filter (fun i => col (f i) ≠ t)).card =
      (away col t (X.image f)).card := by
  have he : X.image f = (X \ K).image f ∪ K.image f := by
    rw [← image_union,sdiff_union_of_subset hs]
  have hd : Disjoint ((X \ K).image f) (K.image f) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,hji⟩ := mem_image.mp hw
    exact (mem_sdiff.mp hi).2 (hf hji ▸ hj)
  have eq : away col t (K.image f) = (K.filter (fun i => col (f i) ≠ t)).image f := by
    ext v
    constructor
    · intro h
      obtain ⟨hi,he⟩ := mem_filter.mp h
      obtain ⟨i,hK,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hK,he⟩,rfl⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ hi,he⟩
  rw [he,away_union col t hd,eq,card_image_of_injective _ hf]

theorem outside_tips (h : ChooseTwo r M col X) (t : Option C) :
    (away col t (r.terminals X col)).card + 2 * (otherClosed r X col t).card +
      (sliceOf col (unpicked r X) t).card + (sliceOf col r.right t).card + 2 = 2*b := by
  let K := r.shut X col
  have hk : K ⊆ univ \ X := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,(ManyRuns.mem_shut.mp hi).1⟩
  have left := tip_split r.L r.left_inj hk col t
  have right := tip_split r.R r.right_inj (subset_univ K) col t
  have eq : K.filter (fun i => col (r.R i) ≠ t) = otherClosed r X col t := by
    apply filter_congr
    intro i hi
    rw [(ManyRuns.mem_shut.mp hi).2]
  rw [eq] at right
  have a : (univ \ K) \ X = (univ \ X) \ K := by
    ext v
    simp only [mem_sdiff]
    tauto
  have hd : Disjoint ((univ \ K).image r.R) (((univ \ X) \ K).image r.L) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,hji⟩ := mem_image.mp hw
    by_cases ij : j = i
    · subst j
      exact (mem_sdiff.mp hi).2 (ManyRuns.mem_shut.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).2,congrArg col hji⟩)
    exact (r.tips_ne ij).2.1 hji
  have hc : (unpicked r X).card + 2 = b := by
    have hx := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ,Fintype.card_fin,h.size] at hx
    rwa [unpicked,card_image_of_injective _ r.left_inj]
  have lcount := away_card col t (unpicked r X)
  have rcount := away_card col t r.right
  rw [r.right_card] at rcount
  change (away col t (((univ \ K).image r.R) ∪ (((univ \ K) \ X).image r.L))).card +
    2 * (otherClosed r X col t).card + (sliceOf col (unpicked r X) t).card +
    (sliceOf col r.right t).card + 2 = 2*b
  rw [a,away_union col t hd]
  change (away col t (((univ \ X) \ K).image r.L)).card + (otherClosed r X col t).card =
    (away col t (unpicked r X)).card at left
  change (away col t ((univ \ K).image r.R)).card + (otherClosed r X col t).card =
    (away col t r.right).card at right
  omega

end Wow199.ChooseTwo

end

/- PetalBalanceWeight -/
section
/- A color left out of the count has at most one unpicked start and
   two finishes. If a loss occurs in another color it has at most one
   finish. In the equality case the selection rule forces a bonus. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S U : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
    {t e : Option C} {i j : Fin b}

theorem unselected_ne (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∉ X) (hne : i ≠ j) : col (r.L i) ≠ col (r.L j) :=
  dz.left_ne r (fun hm => hi (h.all_core _ hm)) hne

theorem one_left (h : ChooseTwo r M col X) (dz : Petals G H M col) (t : Option C) :
    (sliceOf col (unpicked r X) t).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨hv,hv'⟩ := mem_sliceOf.mp hv
  obtain ⟨hw,hw'⟩ := mem_sliceOf.mp hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,_,rfl⟩ := mem_image.mp hw
  by_cases he : a = b
  · exact congrArg r.L he
  exact (h.unselected_ne dz (mem_sdiff.mp ha).2 he (hv'.trans hw'.symm)).elim

theorem right_unique (dz : Petals G H M col) (hi : r.R i ∉ M) (he : col (r.R i) = t) :
    (sliceOf col r.right t).card ≤ 1 := by
  have sub : sliceOf col r.right t ⊆ {r.R i} := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sliceOf.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_cases h : i = j
    · exact mem_singleton.mpr (congrArg r.R h.symm)
    exact (dz.right_ne r hi h (he.trans hv'.symm)).elim
  exact (card_le_card sub).trans (by simp)

theorem two_right (dz : Petals G H M col) (r : ManyRuns G p n S H b) (t : Option C) :
    (sliceOf col r.right t).card ≤ 2 := by
  by_cases hs : sliceOf col r.right t ⊆ M
  · exact (stable_le_independence hs (fun _ hv _ hw =>
      r.right_stable _ (mem_sliceOf.mp hv).1 _ (mem_sliceOf.mp hw).1)).trans dz.small
  obtain ⟨v,hv,hM⟩ := not_subset.mp hs
  obtain ⟨hv,hv'⟩ := mem_sliceOf.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact (right_unique dz hM hv').trans (by decide)

theorem loss_color (dz : Petals G H M col) (he : r.lossAt M X col e)
    (hj : r.R j ∈ M) : col (r.R j) = e := by
  obtain ⟨i,hi,hc,hm⟩ := he
  exact (dz.right_eq r hj hm).trans ((ManyRuns.mem_shut.mp hi).2.symm.trans hc)

theorem loss_right (dz : Petals G H M col) (he : r.lossAt M X col e) (hne : e ≠ t)
    {j : Fin b} (hj : col (r.R j) = t) : r.R j ∉ M :=
  fun hm => hne ((loss_color dz he hm).symm.trans hj)

theorem one_right (dz : Petals G H M col) (he : r.lossAt M X col e) (hne : e ≠ t) :
    (sliceOf col r.right t).card ≤ 1 := by
  by_cases h : (sliceOf col r.right t).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨hv,hc⟩ := mem_sliceOf.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact right_unique dz (loss_right dz he hne hc) hc
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  decide

theorem selected_gain (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (he : r.lossAt M X col e) (hi : i ∉ X) (hb : r.bonus M col i) :
    ∃ j ∈ X, r.gainAt M X col (col (r.L j)) ∧ col (r.L j) ≠ col (r.L i) := by
  by_cases hc : ∀ j ∈ X, r.L j ∈ M
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < X.card by rw [h.size]; decide)
    have hne : e ≠ col (r.L j) := by
      obtain ⟨a,ha,hc',_⟩ := he
      have ha' := (ManyRuns.mem_shut.mp ha).1
      rw [← hc']
      exact h.unselected_ne dz ha' (fun eq => ha' (eq.symm ▸ hj))
    exact ⟨j,hj,.inr ⟨hc,⟨j,hj,rfl⟩,e,hne,he⟩,
      (h.unselected_ne dz hi (fun eq => hi (eq.symm ▸ hj))).symm⟩
  obtain ⟨j,hj'⟩ := not_forall.mp hc
  obtain ⟨hj,hout⟩ := not_imp.mp hj'
  have gift := (h.phase.resolve_left hc).2.2 j hj hout i hi hb
  exact ⟨j,hj,.inl ⟨j,hj,rfl,gift⟩,
    (h.unselected_ne dz hi (fun eq => hi (eq.symm ▸ hj))).symm⟩

theorem outside_gain (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (he : r.lossAt M X col e) (hne : e ≠ t)
    (hl : (sliceOf col (unpicked r X) t).card = 1)
    (hr : (sliceOf col r.right t).card = 1)
    (hm : 2 ≤ (sliceOf col M t).card) :
    ∃ j ∈ X, r.gainAt M X col (col (r.L j)) ∧ col (r.L j) ≠ t := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sliceOf col (unpicked r X) t).card
    by rw [hl]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (sliceOf col r.right t).card
    by rw [hr]; decide)
  obtain ⟨hx,ex⟩ := mem_sliceOf.mp hx
  obtain ⟨hy,ey⟩ := mem_sliceOf.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  have hi' := (mem_sdiff.mp hi).2
  have hb : r.bonus M col i :=
    ⟨fun hM => hi' (h.all_core i hM),
      ⟨l,loss_right dz he hne ey,ey.trans ex.symm⟩,by rwa [ex]⟩
  rw [← ex]
  exact h.selected_gain dz he hi' hb

end Wow199.ChooseTwo

end

/- PetalBalancePay -/
section
/- Each shut run of a different color is paid for by a distinct spare
   fragment, except possibly for the one color with a core finish. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S U D : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
    {t e : Option C}

private theorem paid (hne : e ≠ t)
    (h : (sliceOf col D e).card + 1 ≤ (sliceOf col U e).card) :
    e ∈ (spare col t D U).image col := by
  by_contra hn
  have hs : sliceOf col U e ⊆ sliceOf col D e := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_sliceOf.mp hv
    have ha : v ∈ away col t U := mem_filter.mpr ⟨hv,by rwa [he]⟩
    have hb : v ∈ away col t D := by
      by_contra hnot
      exact hn (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨ha,hnot⟩,he⟩)
    exact mem_sliceOf.mpr ⟨(mem_filter.mp hb).1,he⟩
  have := card_le_card hs
  omega

def owed (r : ManyRuns G p n S H b) (X : Finset (Fin b))
    (col : V → Option C) (t : Option C) : Finset (Option C) :=
  (otherClosed r X col t).image (fun i => col (r.L i))

theorem owed_card (h : ChooseTwo r M col X) (dz : Petals G H M col) (t : Option C) :
    (owed r X col t).card = (otherClosed r X col t).card := by
  apply card_image_of_injOn
  intro i hi j _ he
  by_contra hne
  have hmem : i ∈ otherClosed r X col t := hi
  exact h.unselected_ne dz (ManyRuns.mem_shut.mp (mem_filter.mp hmem).1).1 hne he

theorem paid_or_loss (hp : Costs r M X col U) (he : e ∈ owed r X col t) :
    e ∈ (spare col t (r.terminals X col) U).image col ∨
      (e ≠ t ∧ r.lossAt M X col e) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  by_cases hl : r.lossAt M X col (col (r.L i))
  · exact .inr ⟨hne,hl⟩
  exact .inl (paid hne ((hp _).closed ⟨i,hi,rfl⟩ hl))

theorem fully_paid (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hp : Costs r M X col U) (hl : ¬ ∃ e, e ≠ t ∧ r.lossAt M X col e) :
    (otherClosed r X col t).card ≤ (spare col t (r.terminals X col) U).card := by
  rw [← h.owed_card dz]
  have hs : owed r X col t ⊆ (spare col t (r.terminals X col) U).image col :=
    fun e he => (paid_or_loss hp he).resolve_right (fun h' => hl ⟨e,h'⟩)
  exact (card_le_card hs).trans card_image_le

private theorem except_one (dz : Petals G H M col) (hp : Costs r M X col U)
    (he : r.lossAt M X col e) (t : Option C) :
    owed r X col t ⊆ insert e ((spare col t (r.terminals X col) U).image col) := by
  intro c hc
  rcases paid_or_loss hp hc with h | ⟨_,i,hi,hc',hm⟩
  · exact mem_insert_of_mem h
  apply mem_insert.mpr
  exact .inl (hc'.symm.trans (((ManyRuns.mem_shut.mp hi).2).trans (loss_color dz he hm)))

theorem one_unpaid (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hp : Costs r M X col U) (he : r.lossAt M X col e) (t : Option C) :
    (otherClosed r X col t).card ≤ (spare col t (r.terminals X col) U).card + 1 := by
  rw [← h.owed_card dz]
  exact ((card_le_card (except_one dz hp he t)).trans (card_insert_le ..)).trans
    (Nat.add_le_add_right card_image_le _)

theorem fully_paid_gain (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hp : Costs r M X col U) (he : r.lossAt M X col e) {j : Fin b}
    (hj : j ∈ X) (hg : r.gainAt M X col (col (r.L j))) (hne : col (r.L j) ≠ t) :
    (otherClosed r X col t).card ≤ (spare col t (r.terminals X col) U).card := by
  have hj' : col (r.L j) ∉ owed r X col t := by
    intro hm
    obtain ⟨i,hi,eq⟩ := mem_image.mp hm
    have hi' := (ManyRuns.mem_shut.mp (mem_filter.mp hi).1).1
    exact h.unselected_ne dz hi' (fun e => hi' (e.symm ▸ hj)) eq
  have hs : insert (col (r.L j)) (owed r X col t) ⊆
      insert e ((spare col t (r.terminals X col) U).image col) :=
    insert_subset (mem_insert_of_mem (paid hne ((hp _).gain hg))) (except_one dz hp he t)
  have hm := ((card_le_card hs).trans (card_insert_le ..)).trans
    (Nat.add_le_add_right card_image_le _)
  rw [card_insert_of_notMem hj',h.owed_card dz] at hm
  omega

end Wow199.ChooseTwo

end

/- PetalBalance -/
section
/- Two released entrances leave enough free ends outside every color,
   or else that color has no more ends than all the others combined. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S U : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}

theorem fair (h : ChooseTwo r M col X) (dz : Petals G H M col) (hb : 4 ≤ b)
    (hu : r.terminals X col ⊆ U) (hp : Costs r M X col U) :
    FairEnds col (r.terminals X col) U := by
  intro t
  have ht := h.outside_tips t
  have hL := h.one_left dz t
  have hU := away_card col t U
  have hD := away_card col t (r.terminals X col)
  have hS := spare_card hu col t
  by_cases loss : ∃ e, e ≠ t ∧ r.lossAt M X col e
  · obtain ⟨e,hne,he⟩ := loss
    have hR := one_right dz he hne
    have bound := h.one_unpaid dz hp he t
    by_cases le : 3 + 2*(sliceOf col U t).card + (r.terminals X col).card ≤
        2*U.card + (sliceOf col (r.terminals X col) t).card
    · exact .inl le
    right
    by_contra hn
    have hM := (hp t).core
    have full : 2 ≤ (sliceOf col M t).card := by omega
    obtain ⟨j,hj,hg,hjt⟩ := h.outside_gain dz he hne (by omega) (by omega) full
    have := h.fully_paid_gain dz hp he hj hg hjt
    omega
  have hR := two_right dz r t
  have := h.fully_paid dz hp loss
  left
  omega

end Wow199.ChooseTwo

end

/- PetalShut -/
section
/- A shut run begins in a private clique. Its start determines its colour
   uniquely among all starts. Retain a singleton as it is. Otherwise use
   the entire private clique and finish at the prescribed final vertex. -/

open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
  {i j : Fin b} {x : V} {c : Option C}

theorem ManyRuns.singleton_iff (r : ManyRuns G p n S H b) (i : Fin b) :
    r.L i = r.R i ↔ r.Q i = {r.L i} := by
  constructor
  · intro e
    obtain ⟨l,hp,he,hx,hy⟩ := r.run i
    cases l with
    | nil => exact (hp.1 rfl).elim
    | cons x l =>
      have ex : x = r.L i := Option.some.inj hx
      by_cases h : l = []
      · rw [← he,h,ex]
        simp
      rw [List.getLast?_cons_of_ne_nil h,← e,← ex] at hy
      exact ((List.nodup_cons.mp hp.2.1).1 (List.mem_of_mem_getLast? hy)).elim
  intro h
  have ht := (r.run i).last
  rw [h,mem_singleton] at ht
  exact ht.symm

theorem ManyRuns.terminal_index (hx : x ∈ r.terminals X col) :
    ∃ i, i ∉ r.shut X col ∧ (x = r.L i ∨ x = r.R i) := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨i,(mem_sdiff.mp hi).2,.inr rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_sdiff.mp (mem_sdiff.mp hi).1).2,.inl rfl⟩

namespace ChooseTwo

theorem shut_petal (h : ChooseTwo r M col X) (hi : i ∈ r.shut X col) :
    r.L i ∈ H \ M :=
  mem_sdiff.mpr ⟨r.left_sub (r.L_in _),fun hm => (ManyRuns.mem_shut.mp hi).1 (h.all_core i hm)⟩

theorem closed (h : ChooseTwo r M col X) (dz : Petals G H M col) :
    ∀ i ∈ r.shut X col, Six.Route G (r.fill M col i) (r.L i) (r.R i) := by
  intro i hi
  have he := (ManyRuns.mem_shut.mp hi).2
  by_cases eq : r.L i = r.R i
  · rw [ManyRuns.fill,ite_eq_left eq,eq]
    exact Six.Route.one G _
  let U := sliceOf col (H \ M) (col (r.L i))
  have hL : r.L i ∈ U := mem_sliceOf.mpr ⟨h.shut_petal hi,rfl⟩
  obtain ⟨s,hs⟩ := dz.core_in (h.shut_petal hi)
  have hc : K3.Clique G U := by unfold U; rw [hs]; exact dz.clique _
  have hc' : K3.Clique G (U.erase (r.R i)) :=
    fun _ hx _ hy => hc _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
  obtain ⟨z,hz⟩ := Arm.clique_rooted hc' (mem_erase.mpr ⟨eq,hL⟩)
  obtain ⟨hne,hm⟩ := mem_erase.mp hz.last
  obtain ⟨hpetal,hzcol⟩ := mem_sliceOf.mp hm
  have adj := dz.root_adj hpetal (r.right_sub (r.R_in i)) (hzcol.trans he) hne
  have same : insert (r.R i) (U.erase (r.R i)) = insert (r.R i) U := by
    by_cases hR : r.R i ∈ U
    · rw [insert_erase hR,insert_eq_of_mem hR]
    rw [erase_eq_of_notMem hR]
  rw [ManyRuns.fill,ite_eq_right eq,← same]
  exact hz.after (notMem_erase _ _) adj

theorem fill_info (h : ChooseTwo r M col X) (hi : i ∈ r.shut X col)
    (hx : x ∈ r.fill M col i) :
    x ∈ H ∧ col x = col (r.L i) ∧ (x ∈ M → x = r.R i) := by
  unfold ManyRuns.fill at hx
  split at hx
  · obtain rfl := mem_singleton.mp hx
    obtain ⟨hH,hn⟩ := mem_sdiff.mp (h.shut_petal hi)
    exact ⟨hH,rfl,fun h' => (hn h').elim⟩
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨r.right_sub (r.R_in _),(ManyRuns.mem_shut.mp hi).2.symm,fun _ => rfl⟩
  obtain ⟨hm,he⟩ := mem_sliceOf.mp hx
  obtain ⟨hH,hn⟩ := mem_sdiff.mp hm
  exact ⟨hH,he,fun h' => (hn h').elim⟩

theorem inside (h : ChooseTwo r M col X) (_dz : Petals G H M col) :
    ∀ i ∈ r.shut X col, r.fill M col i ⊆ H :=
  fun _ hi _ hx => (h.fill_info hi hx).1

theorem shut_unique (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∈ r.shut X col) (he : col (r.L i) = col (r.L j)) : i = j := by
  by_contra hne
  exact dz.left_ne r (mem_sdiff.mp (h.shut_petal hi)).2 hne he

theorem sep (h : ChooseTwo r M col X) (dz : Petals G H M col) :
    ∀ i ∈ r.shut X col, ∀ j ∈ r.shut X col, i ≠ j →
      Disjoint (r.fill M col i) (r.fill M col j) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hne (h.shut_unique dz hi
    ((h.fill_info hi hv).2.1.symm.trans (h.fill_info hj hw).2.1))

theorem not_taken (h : ChooseTwo r M col X) (_dz : Petals G H M col)
    (hc : ¬r.closedAt X col c) : ∀ x, col x = c → x ∉ r.taken M X col := by
  intro v he hv
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hv
  exact hc ⟨i,hi,(h.fill_info hi hm).2.1.symm.trans he⟩

theorem terminals_sub (h : ChooseTwo r M col X) (dz : Petals G H M col) :
    r.terminals X col ⊆ r.used \ r.taken M X col := by
  intro v hv
  obtain ⟨i,hi,tip⟩ := ManyRuns.terminal_index hv
  have hq : v ∈ r.Q i := by
    rcases tip with rfl | rfl
    · exact (r.run i).first
    exact (r.run i).last
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hq⟩,?_⟩
  intro ht
  obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp ht
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  obtain ⟨_,he,core⟩ := h.fill_info hj hv'
  by_cases hm : v ∈ M
  · exact Finset.disjoint_left.mp (r.disjoint ne) hq ((core hm).symm ▸ (r.run j).last)
  rcases tip with rfl | rfl
  · exact ne.symm (h.shut_unique dz hj he.symm)
  exact dz.right_ne r hm ne (he.trans (ManyRuns.mem_shut.mp hj).2)

end ChooseTwo
end Wow199

end

/- PetalShutRoom -/
section
/- A shut colour has no remaining terminal in its private clique.
   A required vertex can remain there only after retaining a singleton.
   The original visit to that vertex then supplies two distinct core
   vertices, both still free. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {M H S : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
  {i : Fin b} {x : V} {c : C}

private theorem closed_terminal (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∈ r.shut X col) (hx : x ∈ r.terminals X col)
    (he : col x = col (r.L i)) : x ∈ M ∧ r.R i ∈ M := by
  obtain ⟨j,hj,hx'⟩ := ManyRuns.terminal_index hx
  have hne : i ≠ j := fun e => hj (e ▸ hi)
  rcases hx' with rfl | rfl
  · exact (hne (h.shut_unique dz hi he.symm)).elim
  have ec := he.trans (ManyRuns.mem_shut.mp hi).2
  exact ⟨by by_contra hn; exact dz.right_ne r hn hne.symm ec,
    by by_contra hn; exact dz.right_ne r hn hne ec.symm⟩

private theorem closed_spare (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∈ r.shut X col) (he : col (r.L i) = some c) (hr : r.R i ∉ M) :
    sliceOf col M (some c) ⊆
      sliceOf col (M \ r.taken M X col) (some c) \ sliceOf col (r.terminals X col) (some c) := by
  intro x hx
  obtain ⟨hm,hc⟩ := mem_sliceOf.mp hx
  have eq := hc.trans he.symm
  have ht : x ∉ r.taken M X col := by
    intro ht
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp ht
    obtain ⟨_,he',hcore⟩ := h.fill_info hj hxj
    have hij := h.shut_unique dz hi (eq.symm.trans he')
    subst j
    exact hr (hcore hm ▸ hm)
  exact mem_sdiff.mpr ⟨mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,ht⟩,hc⟩,
    fun hd => hr (h.closed_terminal dz hi (mem_sliceOf.mp hd).1 eq).2⟩

private theorem reserve_petal (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∈ r.shut X col) (he : col (r.L i) = some c)
    (hb : r.reserveAt M X col (some c)) : r.R i ∉ M := by
  have no (j : Fin b) (hj : j ∈ X) (hc : col (r.L j) = some c) : False := by
    have eq := h.shut_unique dz hi (he.trans hc.symm)
    exact (ManyRuns.mem_shut.mp hi).1 (eq.symm ▸ hj)
  rcases hb with ⟨_,hn⟩ | ⟨j,hj,hc,_⟩ | ⟨_,⟨j,hj,hc⟩,_⟩
  · exact fun hr => hn ⟨i,hi,he,hr⟩
  · exact (no j hj hc).elim
  exact (no j hj hc).elim

private theorem closed_required (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hi : i ∈ r.shut X col) (he : col (r.L i) = some c)
    (hE : (sliceOf col ((r.used \ M) \ r.taken M X col) (some c)).Nonempty) :
    2 ≤ (sliceOf col (M \ r.taken M X col) (some c) \
      sliceOf col (r.terminals X col) (some c)).card := by
  obtain ⟨v,hv⟩ := hE
  obtain ⟨hmem,hc⟩ := mem_sliceOf.mp hv
  obtain ⟨hv',hnot⟩ := mem_sdiff.mp hmem
  obtain ⟨hused,hoff⟩ := mem_sdiff.mp hv'
  have hu : v ∈ sliceOf col (H \ M) (some c) :=
    mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨r.used_sub hused,hoff⟩,hc⟩
  have single : r.L i = r.R i := by
    by_contra hne
    apply hnot
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [ManyRuns.fill,ite_eq_right hne,he]
    exact mem_insert_of_mem hu
  have hl := (mem_sdiff.mp (h.shut_petal hi)).2
  have hr : r.R i ∉ M := by rwa [← single]
  obtain ⟨j,_,hvj⟩ := mem_biUnion.mp hused
  have ne : i ≠ j := by
    rintro rfl
    apply hnot
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [ManyRuns.fill,ite_eq_left single,← (r.singleton_iff i).mp single]
    exact hvj
  have hlj : r.L j ∉ sliceOf col (H \ M) (some c) := fun hm =>
    dz.left_ne r hl ne (he.trans (mem_sliceOf.mp hm).2.symm)
  have hrj : r.R j ∉ sliceOf col (H \ M) (some c) := fun hm =>
    dz.right_ne r hr ne ((ManyRuns.mem_shut.mp hi).2.symm.trans
      (he.trans (mem_sliceOf.mp hm).2.symm))
  obtain ⟨a,_,b,_,hne,ha,hb⟩ := r.petal_visit dz hvj hu hlj hrj
  have sub := h.closed_spare dz hi he hr
  exact one_lt_card.mpr ⟨a,sub ha,b,sub hb,hne⟩

theorem closed_room (h : ChooseTwo r M col X) (dz : Petals G H M col)
    {c : Option C} (hc : r.closedAt X col c) : HasRoom r M X col c := by
  obtain ⟨i,hi,eq⟩ := hc
  obtain ⟨s,he⟩ := dz.core_in (h.shut_petal hi)
  rw [← eq,he]
  let A := sliceOf col (M \ r.taken M X col) (some s)
  let B := sliceOf col ((H \ M) \ r.taken M X col) (some s)
  let D := sliceOf col (r.terminals X col) (some s)
  let E := sliceOf col ((r.used \ M) \ r.taken M X col) (some s)
  have within : D ⊆ A := by
    intro x hx
    obtain ⟨hd,hx'⟩ := mem_sliceOf.mp hx
    have hm := (h.closed_terminal dz hi hd (hx'.trans he.symm)).1
    exact mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨hm,(mem_sdiff.mp (h.terminals_sub dz hd)).2⟩,hx'⟩
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sliceOf.mp hb).1).1).2
      (mem_sdiff.mp (mem_sliceOf.mp ha).1).1
  have zero : (D ∩ B).card = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp (sep.mono_left within),card_empty]
  have need : E.Nonempty → 2 ≤ (A \ D).card := h.closed_required dz hi he
  change Room A B E D _
  refine ⟨sliceOf_mono (sdiff_subset_sdiff
    (sdiff_subset_sdiff r.used_sub (Subset.refl _)) (Subset.refl _)),
    within.trans subset_union_left,sep,by omega,by omega,by omega,?_,?_,?_⟩
  · intro _ hE
    have := need hE
    exact ⟨this.trans (card_le_card sdiff_subset),by omega⟩
  · intro reserve
    have sub := h.closed_spare dz hi he (h.reserve_petal dz hi he reserve)
    rw [zero]
    exact card_pos.mpr ((dz.core s).mono sub)
  exact fun _ _ hE => need hE

end Wow199.ChooseTwo

end

/- PetalRegular -/
section
/- An unselected entrance in a nonclosed color leaves the private
   clique through a free core vertex. A finishing tip in that clique
   leaves its whole core free. With both kinds of demand the two
   passages occur in different runs. -/

open SimpleGraph Finset
namespace Wow199.ChooseTwo
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {S H M : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
  {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
  {c : C} {a : Option C} {i j : Fin b} {x y : V}

/-- All retained core terminals are finishes, since every core start
    was selected. In each run there is at most one such terminal. -/
theorem core_finish (h : ChooseTwo r M col X) (hx : x ∈ M)
    (hd : x ∈ r.terminals X col) : ∃ j, x = r.R j := by
  rcases mem_union.mp hd with h' | h'
  · obtain ⟨j,_,e⟩ := mem_image.mp h'
    exact ⟨j,e.symm⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
  exact ((mem_sdiff.mp hj).2 (h.all_core j hx)).elim

private theorem core_here (h : ChooseTwo r M col X)
    (hx : x ∈ sliceOf col M a) (hq : x ∈ r.Q i)
    (hd : x ∈ sliceOf col (r.terminals X col) a) : x = r.R i := by
  obtain ⟨j,rfl⟩ := h.core_finish (mem_sliceOf.mp hx).1 (mem_sliceOf.mp hd).1
  by_cases he : j = i
  · exact congrArg r.R he
  exact (Finset.disjoint_left.mp (r.disjoint he) (r.run j).last hq).elim

private theorem finish_spare (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hr : r.R i ∈ sliceOf col (H \ M) a) :
    sliceOf col M a ⊆ sliceOf col M a \ sliceOf col (r.terminals X col) a := by
  intro x hx
  refine mem_sdiff.mpr ⟨hx,fun hd => ?_⟩
  obtain ⟨j,rfl⟩ := h.core_finish (mem_sliceOf.mp hx).1 (mem_sliceOf.mp hd).1
  have hn := (mem_sdiff.mp (mem_sliceOf.mp hr).1).2
  have hij : i ≠ j := fun e => hn (e.symm ▸ (mem_sliceOf.mp hx).1)
  exact dz.right_ne r hn hij ((mem_sliceOf.mp hr).2.trans (mem_sliceOf.mp hx).2.symm)

private theorem start_spare (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hc : ¬r.closedAt X col (some c)) (hi : i ∉ X)
    (hl : r.L i ∈ sliceOf col (H \ M) (some c)) :
    ∃ x ∈ r.Q i, x ∈ sliceOf col M (some c) \ sliceOf col (r.terminals X col) (some c) := by
  have he := (mem_sliceOf.mp hl).2
  have hne : col (r.R i) ≠ some c := fun e =>
    hc ⟨i,ManyRuns.mem_shut.mpr ⟨hi,he.trans e.symm⟩,he⟩
  obtain ⟨x,hx,ha⟩ := r.leaves_core dz hl (fun h => hne (mem_sliceOf.mp h).2)
  exact ⟨x,hx,mem_sdiff.mpr ⟨ha,fun hd =>
    hne (by rw [← h.core_here ha hx hd]; exact (mem_sliceOf.mp ha).2)⟩⟩

private theorem two_spare (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hc : ¬r.closedAt X col (some c)) (hi : i ∉ X)
    (hl : r.L i ∈ sliceOf col (H \ M) (some c))
    (hr : r.R j ∈ sliceOf col (H \ M) (some c)) :
    2 ≤ (sliceOf col M (some c) \ sliceOf col (r.terminals X col) (some c)).card := by
  have hli := (mem_sliceOf.mp hl).2
  have hrj := (mem_sliceOf.mp hr).2
  have hij : i ≠ j := by
    rintro rfl
    exact hc ⟨i,ManyRuns.mem_shut.mpr ⟨hi,hli.trans hrj.symm⟩,hli⟩
  have hn : r.L j ∉ sliceOf col (H \ M) (some c) := fun h' =>
    dz.left_ne r (mem_sdiff.mp (mem_sliceOf.mp hl).1).2 hij
      (hli.trans (mem_sliceOf.mp h').2.symm)
  obtain ⟨x,hx,ha⟩ := h.start_spare dz hc hi hl
  obtain ⟨y,hy,hb⟩ := r.enters_core dz hr hn
  exact one_lt_card.mpr ⟨x,ha,y,h.finish_spare dz hr hb,
    fun e => Finset.disjoint_left.mp (r.disjoint hij) hx (e.symm ▸ hy)⟩

private theorem regular_positive (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hc : ¬r.closedAt X col (some c)) :
    let A := sliceOf col M (some c)
    let B := sliceOf col (H \ M) (some c)
    let D := sliceOf col (r.terminals X col) (some c)
    (D ∩ B).card ≤ 2 ∧ (D ∩ B).card ≤ (A \ D).card := by
  let A := sliceOf col M (some c)
  let B := sliceOf col (H \ M) (some c)
  let D := sliceOf col (r.terminals X col) (some c)
  let L := B ∩ ((univ \ X).image r.L)
  let R := B ∩ r.right
  have sub : D ∩ B ⊆ L ∪ R := by
    intro x hx
    obtain ⟨hd,hb⟩ := mem_inter.mp hx
    rcases mem_union.mp (mem_sliceOf.mp hd).1 with h' | h'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      exact mem_union_right _ (mem_inter.mpr ⟨hb,r.R_in i⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact mem_union_left _ (mem_inter.mpr ⟨hb,mem_image_of_mem _
      (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)⟩)
  have hs : (D ∩ B).card ≤ L.card + R.card := (card_le_card sub).trans (card_union_le ..)
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
    exact by_contra fun hn =>
      r.left_stable _ (r.L_in i) _ (r.L_in j) (dz.clique c _ hx _ hy hn)
  have hR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact by_contra fun hn => r.right_stable _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
      (dz.clique c _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 hn)
  change (D ∩ B).card ≤ 2 ∧ (D ∩ B).card ≤ (A \ D).card
  refine ⟨by omega,hs.trans ?_⟩
  by_cases hl : L.Nonempty
  · obtain ⟨x,hx⟩ := hl
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    have hi' := (mem_sdiff.mp hi).2
    by_cases hr : R.Nonempty
    · obtain ⟨y,hy⟩ := hr
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
      exact le_trans (by omega : L.card + R.card ≤ 2) (h.two_spare dz hc hi' hx hy)
    obtain ⟨x,_,hm⟩ := h.start_spare dz hc hi' hx
    have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hr)
    exact le_trans (by omega : L.card + R.card ≤ 1) (card_pos.mpr ⟨x,hm⟩)
  have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hl)
  by_cases hr : R.Nonempty
  · obtain ⟨y,hy⟩ := hr
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
    exact le_trans (by omega : L.card + R.card ≤ 1)
      (card_pos.mpr ((dz.core c).mono (h.finish_spare dz hy)))
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hr)
  omega

private theorem regular_zero (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hc : ¬r.closedAt X col (some c))
    (hzero : (sliceOf col (r.terminals X col) (some c) ∩
      sliceOf col (H \ M) (some c)).card = 0)
    (he : (sliceOf col (r.used \ M) (some c)).Nonempty) :
    2 ≤ (sliceOf col M (some c)).card ∧
      1 ≤ (sliceOf col M (some c) \ sliceOf col (r.terminals X col) (some c)).card := by
  let A := sliceOf col M (some c)
  let B := sliceOf col (H \ M) (some c)
  let D := sliceOf col (r.terminals X col) (some c)
  have not_tip : ∀ v ∈ B, v ∉ r.terminals X col := by
    intro v hv ht
    have hm : v ∈ D ∩ B :=
      mem_inter.mpr ⟨mem_sliceOf.mpr ⟨ht,(mem_sliceOf.mp hv).2⟩,hv⟩
    rw [show D ∩ B = ∅ from card_eq_zero.mp hzero] at hm
    exact notMem_empty _ hm
  have no_finish : ∀ j, r.R j ∉ B := by
    intro j hj
    have hn : j ∉ r.shut X col := fun h' =>
      hc ⟨j,h',(ManyRuns.mem_shut.mp h').2.trans (mem_sliceOf.mp hj).2⟩
    exact not_tip _ hj (mem_union_left _ (mem_image_of_mem r.R
      (mem_sdiff.mpr ⟨mem_univ _,hn⟩)))
  obtain ⟨v,hv⟩ := he
  obtain ⟨hv',hcol⟩ := mem_sliceOf.mp hv
  obtain ⟨hused,hm⟩ := mem_sdiff.mp hv'
  have hvB : v ∈ B := mem_sliceOf.mpr ⟨mem_sdiff.mpr ⟨r.used_sub hused,hm⟩,hcol⟩
  obtain ⟨i,_,hvi⟩ := mem_biUnion.mp hused
  change 2 ≤ A.card ∧ 1 ≤ (A \ D).card
  by_cases hl : r.L i ∈ B
  · obtain ⟨hlm,hlc⟩ := mem_sliceOf.mp hl
    have hn := (mem_sdiff.mp hlm).2
    have hi : i ∈ X := by
      by_contra hi'
      have ho : i ∉ r.shut X col := fun ht => hc ⟨i,ht,hlc⟩
      exact not_tip _ hl (mem_union_right _ (mem_image_of_mem r.L
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ho⟩,hi'⟩)))
    have hsize : 2 ≤ A.card := by
      rcases (h.eligible i hi).resolve_left hn with ⟨j,hj,he'⟩ | hsize
      · exact (no_finish j (mem_sliceOf.mpr
          ⟨mem_sdiff.mpr ⟨r.right_sub (r.R_in j),hj⟩,he'.trans hlc⟩)).elim
      rwa [hlc] at hsize
    refine ⟨hsize,card_pos.mpr (sdiff_nonempty.mpr ?_)⟩
    intro hsub
    have sub : A ⊆ r.right ∩ M := by
      intro x hx
      have hxM := (mem_sliceOf.mp hx).1
      obtain ⟨j,rfl⟩ := h.core_finish hxM (mem_sliceOf.mp (hsub hx)).1
      exact mem_inter.mpr ⟨r.R_in j,hxM⟩
    have bound := (card_le_card sub).trans ((h.phase.resolve_left
      (fun h' => hn (h' i hi))).2.1)
    omega
  obtain ⟨x,hx,y,hy,hne,ha,hb⟩ := r.petal_visit dz hvi hvB hl (no_finish i)
  refine ⟨one_lt_card.mpr ⟨x,ha,y,hb,hne⟩,card_pos.mpr (sdiff_nonempty.mpr ?_)⟩
  intro hsub
  exact hne ((h.core_here ha hx (hsub ha)).trans (h.core_here hb hy (hsub hb)).symm)

theorem regular (h : ChooseTwo r M col X) (dz : Petals G H M col)
    {c : Option C} (hc : ¬r.closedAt X col c) :
    let A := sliceOf col M c
    let B := sliceOf col (H \ M) c
    let E := sliceOf col (r.used \ M) c
    let D := sliceOf col (r.terminals X col) c
    (D ∩ B).card ≤ 2 ∧
      ((D ∩ B).card = 2 → 2 ≤ (A \ D).card) ∧
      ((D ∩ B).card = 1 → 1 ≤ (A \ D).card) ∧
      ((D ∩ B).card = 0 → E.Nonempty → 2 ≤ A.card ∧ 1 ≤ (A \ D).card) := by
  cases c with
  | some c =>
    obtain ⟨hle,hbound⟩ := h.regular_positive dz hc
    exact ⟨hle,fun he => he ▸ hbound,fun he => he ▸ hbound,h.regular_zero dz hc⟩
  | none =>
    have absent : ∀ T ⊆ H, sliceOf col (T \ M) none = ∅ := by
      intro T ht
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv',he⟩ := mem_sliceOf.mp hv
      obtain ⟨hv,hm⟩ := mem_sdiff.mp hv'
      exact hm (dz.base v (ht hv) he)
    simp [absent H Subset.rfl,absent r.used r.used_sub]

end Wow199.ChooseTwo

end

/- PetalRoom -/
section
open SimpleGraph Finset
namespace Wow199.ChooseTwo

variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
    {H M S : Finset V} {p : ℕ → V} {n b : ℕ} [NeZero b]
    {r : ManyRuns G p n S H b} {X : Finset (Fin b)} {col : V → Option C}
    {c : Option C}

/-- A gain is earned in a class with two free core vertices. Since it
    already has a selected start, every remaining terminal is a finish.
    Such a finish must lie in the private clique. -/
theorem gain_facts (h : ChooseTwo r M col X) (dz : Petals G H M col)
    (hg : r.gainAt M X col c) :
    2 ≤ (sliceOf col M c).card ∧ (sliceOf col (r.terminals X col) c).card ≤ 1 ∧
      Disjoint (sliceOf col M c) (sliceOf col (r.terminals X col) c) := by
  have aux : (∃ i ∈ X, col (r.L i) = c) ∧ 2 ≤ (sliceOf col M c).card ∧
      (sliceOf col r.right c).card ≤ 1 ∧ ∀ j, col (r.R j) = c → r.R j ∉ M := by
    rcases hg with ⟨i,hi,ei,_,⟨j,hj,ej⟩,hb⟩ | ⟨hx,⟨i,hi,ei⟩,d,hd,he⟩
    · have ej' := ej.trans ei
      refine ⟨⟨i,hi,ei⟩,by rwa [← ei],right_unique dz hj ej',?_⟩
      intro l el
      by_cases e : j = l
      · rwa [← e]
      exact (dz.right_ne r hj e (ej'.trans el.symm)).elim
    refine ⟨⟨i,hi,ei⟩,?_,one_right dz he hd,fun _ hj => loss_right dz he hd hj⟩
    have sub : X.image r.L ⊆ sliceOf col M c := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_sliceOf.mpr ⟨hx j hj,(dz.left_eq r (hx j hj) (hx i hi)).trans ei⟩
    have := card_le_card sub
    rwa [card_image_of_injective _ r.left_inj,h.size] at this
  obtain ⟨⟨i,hi,ei⟩,ha,hb,hc⟩ := aux
  have sub : sliceOf col (r.terminals X col) c ⊆ sliceOf col r.right c := by
    intro v hv
    obtain ⟨hd,ev⟩ := mem_sliceOf.mp hv
    refine mem_sliceOf.mpr ⟨?_,ev⟩
    rcases mem_union.mp hd with hr | hl
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact r.R_in j
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have hj' := (mem_sdiff.mp hj).2
    exact (h.unselected_ne dz hj' (fun e => hj' (e.symm ▸ hi)) (ev.trans ei.symm)).elim
  refine ⟨ha,(card_le_card sub).trans hb,Finset.disjoint_left.mpr ?_⟩
  intro v hv hw
  obtain ⟨hr,ev⟩ := mem_sliceOf.mp (sub hw)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  exact hc j ev (mem_sliceOf.mp hv).1

theorem room (h : ChooseTwo r M col X) (dz : Petals G H M col) (c : Option C) :
    HasRoom r M X col c := by
  by_cases hc : r.closedAt X col c
  · exact h.closed_room dz hc
  have cancel (U : Finset V) : sliceOf col (U \ r.taken M X col) c = sliceOf col U c := by
    ext v
    simp only [mem_sliceOf,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hv => ⟨⟨hv.1,h.not_taken dz hc _ hv.2⟩,hv.2⟩⟩
  unfold HasRoom
  rw [cancel,cancel,cancel]
  let A := sliceOf col M c
  let B := sliceOf col (H \ M) c
  let D := sliceOf col (r.terminals X col) c
  have free (hx : r.reserveAt M X col c) : 2 ≤ (A \ D).card ∧ (D ∩ B).card ≤ 1 := by
    obtain ⟨ha,hd,hdis⟩ := h.gain_facts dz (hx.resolve_left fun q => hc q.1)
    have eq : A \ D = A := sdiff_eq_self_of_disjoint hdis
    rw [eq]
    exact ⟨ha,(card_le_card inter_subset_left).trans hd⟩
  obtain ⟨leaves,two,one,zero⟩ := h.regular dz hc
  refine ⟨sliceOf_mono (sdiff_subset_sdiff r.used_sub (Subset.refl _)),?_,?_,
    leaves,two,one,zero,?_,fun hx _ _ => (free hx).1⟩
  · intro v hv
    obtain ⟨hd,ev⟩ := mem_sliceOf.mp hv
    by_cases hm : v ∈ M
    · exact mem_union_left _ (mem_sliceOf.mpr ⟨hm,ev⟩)
    exact mem_union_right _ (mem_sliceOf.mpr
      ⟨mem_sdiff.mpr ⟨r.used_sub (mem_sdiff.mp (h.terminals_sub dz hd)).1,hm⟩,ev⟩)
  · exact Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_sliceOf.mp hb).1).2 (mem_sliceOf.mp ha).1
  intro hx
  exact (Nat.add_le_add_right (free hx).2 1).trans (free hx).1

end Wow199.ChooseTwo

end

/- RoomBundle -/
section
/- Each private clique uses at most two vertices of its own core.
   Leave all other core vertices as individual paths. -/

open SimpleGraph Finset
namespace Wow199.Room
open Six

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V} {col : V → C}
  {A B D E M J P R Y : Finset V} {bonus : Prop} {x a : V}

private theorem singleton_bundle (h : Route G P x a) (ha : a ∈ M)
    (he : col a = col x) : Bundle G M col P {x} {x} := by
  refine ⟨fun _ => P,Subset.rfl,?_,fun _ hv hn => (hn hv).elim,?_,by simp⟩
  · intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨a,ha,he,h⟩
  intro u hu v hv hne
  exact (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim

/-- A disjoint set of core vertices contributes one new path per vertex. -/
private theorem fill (h : Bundle G M col P Y Y) (hs : R ⊆ M) (hd : Disjoint P R)
    (hD : D ⊆ Y ∪ R) (hY : Y ⊆ D ∪ M) : Bundle G M col (P ∪ R) D (Y ∪ R) := by
  obtain ⟨f,hf⟩ := h
  let g := fun v => if v ∈ Y then f v else {v}
  have gy (v : V) (hv : v ∈ Y) : g v = f v := by simp [g,hv]
  have gr (v : V) (hv : v ∈ R) : g v = {v} := by
    have hn : v ∉ Y := fun h => Finset.disjoint_left.mp hd (hf.subset h) hv
    simp [g,hn]
  refine ⟨g,hD,?_,?_,?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hy | hr
    · rw [gy v hy]
      exact hf.parts _ hy
    rw [gr v hr]
    exact ⟨v,hs hr,rfl,Route.one G v⟩
  · intro v hv hn
    rcases mem_union.mp hv with hy | hr
    · exact (mem_union.mp (hY hy)).resolve_left hn
    exact hs hr
  · intro u hu v hv hne
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · rw [gy u hu,gy v hv]
      exact hf.sep u hu v hv hne
    · rw [gy u hu,gr v hv,disjoint_singleton_right]
      exact fun h => Finset.disjoint_left.mp hd (hf.within hu h) hv
    · rw [gr u hu,gy v hv,disjoint_singleton_left]
      exact fun h => Finset.disjoint_left.mp hd (hf.within hv h) hu
    rw [gr u hu,gr v hv]
    simp [hne]
  have h1 : Y.biUnion g = P := by
    rw [← hf.cover]
    ext v
    simp only [mem_biUnion]
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨u,hu,by rwa [← gy u hu]⟩
    rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,by rwa [gy u hu]⟩
  have h2 : R.biUnion g = R := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
      rw [gr u hu,mem_singleton] at hv
      exact hv.symm ▸ hu
    intro hv
    exact mem_biUnion.mpr ⟨v,hv,by rw [gr v hv]; simp⟩
  rw [union_biUnion,h1,h2]

private theorem count (room : Room A B E D bonus) :
    D.card + (A \ D).card = A.card + (D ∩ B).card := by
  have he : D \ A = D ∩ B := by
    ext v
    rw [mem_sdiff,mem_inter]
    constructor
    · exact fun h => ⟨h.1,(mem_union.mp (room.within h.1)).resolve_left h.2⟩
    exact fun h => ⟨h.1,fun ha => Finset.disjoint_left.mp room.separate ha h.2⟩
  have h1 := card_sdiff_add_card_inter D A
  have h2 := card_sdiff_add_card_inter A D
  rw [he,inter_comm D A] at h1
  omega

/-- J consists of the core vertices allocated to the clique routes. -/
private theorem complete (room : Room A B E D bonus) (hA : A ⊆ M) (hj : J ⊆ A)
    (h : Bundle G M col (J ∪ B) Y Y) (hb : D ∩ B ⊆ Y) (hd : D ∩ J ⊆ Y)
    (hy : Y ⊆ D ∪ A) (hlen : Y.card ≤ J.card)
    (hbonus : bonus → (D ∩ B).card + 1 + J.card ≤ (A \ D).card + Y.card) :
    ∃ U, Bundle G M col (A ∪ B) D U ∧ D.card ≤ U.card ∧ U.card ≤ A.card ∧
      (bonus → D.card + 1 ≤ U.card) := by
  have dis : Disjoint (J ∪ B) (A \ J) := disjoint_union_left.mpr
    ⟨disjoint_sdiff,room.separate.symm.mono_right sdiff_subset⟩
  have hD : D ⊆ Y ∪ (A \ J) := by
    intro v hv
    rcases mem_union.mp (room.within hv) with ha | hu
    · by_cases hJ : v ∈ J
      · exact mem_union_left _ (hd (mem_inter.mpr ⟨hv,hJ⟩))
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hJ⟩)
    exact mem_union_left _ (hb (mem_inter.mpr ⟨hv,hu⟩))
  have hY : Y ⊆ D ∪ M := hy.trans (union_subset_union Subset.rfl hA)
  have res := fill h (sdiff_subset.trans hA) dis hD hY
  have he : J ∪ B ∪ (A \ J) = A ∪ B := by
    rw [show J ∪ B ∪ (A \ J) = J ∪ (A \ J) ∪ B by ac_rfl,union_sdiff_of_subset hj]
  rw [he] at res
  have hu := card_union_of_disjoint (dis.mono_left h.support.2)
  have hjc := card_sdiff_add_card_eq_card hj
  refine ⟨_,res,card_le_card hD,by omega,?_⟩
  intro bonus'
  have := hbonus bonus'
  have := room.count
  omega

private theorem through_leaf (room : Room A B E D bonus) (hc : K3.Clique G B)
    (ha : K3.CompleteTo G A B) (hx : x ∈ B) (hA : a ∈ A) :
    Route G ({a} ∪ B) x a := by
  obtain ⟨b,hr⟩ := Arm.clique_rooted hc hx
  rw [union_comm]
  exact hr.join (Route.one G a)
    (disjoint_singleton_right.mpr (Finset.disjoint_left.mp room.separate hA))
    (ha _ hA _ hr.last).symm

private theorem one_leaf (room : Room A B E D bonus) (hA : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, col v = col w)
    (hc : K3.Clique G B) (ha : K3.CompleteTo G A B) (hn : (D ∩ B).card = 1) :
    ∃ U, Bundle G M col (A ∪ B) D U ∧ D.card ≤ U.card ∧ U.card ≤ A.card ∧
      (bonus → D.card + 1 ≤ U.card) := by
  obtain ⟨x,he⟩ := card_eq_one.mp hn
  obtain ⟨a,ha'⟩ := card_pos.mp (room.one hn)
  obtain ⟨haA,haD⟩ := mem_sdiff.mp ha'
  have hx : x ∈ D ∩ B := by rw [he]; simp
  obtain ⟨hxD,hxB⟩ := mem_inter.mp hx
  have hr := room.through_leaf hc ha hxB haA
  have h := singleton_bundle hr (hA haA)
    (hcol _ (mem_union_left _ haA) _ (mem_union_right _ hxB))
  refine room.complete hA (singleton_subset_iff.mpr haA) h he.subset ?_
    (singleton_subset_iff.mpr (mem_union_left _ hxD)) (by simp) ?_
  · intro v hv
    obtain ⟨hvD,hvA⟩ := mem_inter.mp hv
    exact (haD ((mem_singleton.mp hvA) ▸ hvD)).elim
  intro h'
  simpa only [card_singleton,Nat.add_le_add_iff_right] using
    Nat.add_le_add_right (room.spare h') 1

private theorem two_leaves (room : Room A B E D bonus) (hA : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, col v = col w)
    (hc : K3.Clique G B) (ha : K3.CompleteTo G A B) (hn : (D ∩ B).card = 2) :
    ∃ U, Bundle G M col (A ∪ B) D U ∧ D.card ≤ U.card ∧ U.card ≤ A.card ∧
      (bonus → D.card + 1 ≤ U.card) := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hn
  obtain ⟨a,ha',b,hb',hab⟩ := one_lt_card.mp (room.two hn)
  have hJ : ({a,b} : Finset V) ⊆ A \ D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha',hb'⟩
  have hs : ({a,b} : Finset V) ⊆ A := hJ.trans sdiff_subset
  have hcard : ({a,b} : Finset V).card = 2 := by simp [hab]
  have hx : x ∈ D ∩ B := by rw [he]; simp
  have hy : y ∈ D ∩ B := by rw [he]; simp
  have hlow : K3.independenceNumber G {a,b} ≤ 2 := by
    classical
    apply Finset.sup_le
    intro S hS
    exact (card_le_card (mem_powerset.mp (mem_filter.mp hS).1)).trans hcard.le
  have arm : Arm G {a,b} B :=
    ⟨hlow,hcard.ge,⟨x,(mem_inter.mp hx).2⟩,hc,fun u hu => ha u (hs hu)⟩
  obtain ⟨v,hv,w,hw,hp⟩ := arm.two_petals (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
  have hsub : {a,b} ∪ B ⊆ A ∪ B := union_subset_union hs Subset.rfl
  have h := hp.bundle (hA (hs hv)) (hA (hs hw))
    (col := col) (fun _ hu _ ht => hcol _ (hsub hu) _ (hsub ht))
  have hY : ({x,y} : Finset V) ⊆ D ∪ A := by
    rw [← he]
    exact inter_subset_left.trans subset_union_left
  refine room.complete hA hs h he.subset ?_ hY (by rw [← he,hn,hcard]) ?_
  · intro v hv
    obtain ⟨hvD,hvJ⟩ := mem_inter.mp hv
    exact ((mem_sdiff.mp (hJ hvJ)).2 hvD).elim
  intro h'
  have := room.spare h'
  rw [← he,hcard]
  omega

private theorem no_leaf (room : Room A B E D bonus) (hA : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, col v = col w)
    (hc : K3.Clique G B) (ha : K3.CompleteTo G A B) (hn : (D ∩ B).card = 0)
    (he : E.Nonempty) :
    ∃ U, Bundle G M col (A ∪ B) D U ∧ D.card ≤ U.card ∧ U.card ≤ A.card ∧
      (bonus → D.card + 1 ≤ U.card) := by
  obtain ⟨hs,hfree⟩ := room.zero hn he
  obtain ⟨a,ha'⟩ := card_pos.mp hfree
  obtain ⟨haA,haD⟩ := mem_sdiff.mp ha'
  obtain ⟨x,hx,hxa⟩ := exists_mem_ne hs a
  obtain ⟨v,hv⟩ := he.mono room.required
  have hv' := room.through_leaf hc ha hv haA
  have hd : Disjoint {x} ({a} ∪ B) := by
    rw [disjoint_singleton_left,mem_union,mem_singleton]
    exact not_or.mpr ⟨hxa,Finset.disjoint_left.mp room.separate hx⟩
  have hr := (Route.one G x).join hv' hd (ha x hx v hv)
  rw [← union_assoc,singleton_union] at hr
  have h := singleton_bundle hr (hA haA)
    (hcol _ (mem_union_left _ haA) _ (mem_union_left _ hx))
  have hJ : ({x,a} : Finset V) ⊆ A := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,haA⟩
  refine room.complete hA hJ h (by rw [card_eq_zero.mp hn]; exact empty_subset _) ?_
    (singleton_subset_iff.mpr (mem_union_right _ hx)) (by simp [hxa]) ?_
  · intro u hu
    obtain ⟨huD,hul⟩ := mem_inter.mp hu
    rcases mem_insert.mp hul with rfl | hu'
    · exact mem_singleton_self _
    exact (haD ((mem_singleton.mp hu') ▸ huD)).elim
  intro h'
  have := room.extra h' hn he
  rw [hn,show ({x,a} : Finset V).card = 2 by simp [hxa],card_singleton]
  omega

/-- All core vertices are used. If there is no demand in the clique
    and it contains no mandatory vertex, it may be left out altogether. -/
theorem bundle (room : Room A B E D bonus) (hA : A ⊆ M)
    (hcol : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, col v = col w)
    (hc : K3.Clique G B) (ha : K3.CompleteTo G A B) :
    ∃ W U, A ∪ E ⊆ W ∧ W ⊆ A ∪ B ∧ Bundle G M col W D U ∧
      D.card ≤ U.card ∧ U.card ≤ A.card ∧ (bonus → D.card + 1 ≤ U.card) := by
  have hsub : A ∪ E ⊆ A ∪ B := union_subset_union Subset.rfl room.required
  by_cases hzero : (D ∩ B).card = 0
  · rcases E.eq_empty_or_nonempty with he | he
    · have hd : D ⊆ A := by
        intro v hv
        apply (mem_union.mp (room.within hv)).resolve_right
        intro hb
        have hv' : v ∈ D ∩ B := mem_inter.mpr ⟨hv,hb⟩
        rw [card_eq_zero.mp hzero] at hv'
        exact notMem_empty _ hv'
      obtain ⟨f,hf⟩ := Arm.bundle_singletons (G := G) (col := col) hA
      refine ⟨A,A,by rw [he,union_empty],subset_union_left,
        ⟨f,hd,hf.parts,fun _ h _ => hA h,hf.sep,hf.cover⟩,card_le_card hd,le_rfl,?_⟩
      intro h'
      have := room.spare h'
      have := room.count
      omega
    obtain ⟨U,h⟩ := room.no_leaf hA hcol hc ha hzero he
    exact ⟨_,U,hsub,Subset.rfl,h⟩
  by_cases hone : (D ∩ B).card = 1
  · obtain ⟨U,h⟩ := room.one_leaf hA hcol hc ha hone
    exact ⟨_,U,hsub,Subset.rfl,h⟩
  have htwo : (D ∩ B).card = 2 := by have := room.leaves; omega
  obtain ⟨U,h⟩ := room.two_leaves hA hcol hc ha htwo
  exact ⟨_,U,hsub,Subset.rfl,h⟩

end Wow199.Room

end
