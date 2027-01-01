import PrescribedPaths.PricedArms
import PrescribedPaths.Zones
import PrescribedPaths.ArmBundle
import PrescribedPaths.ZoneTwo
import PrescribedPaths.ZoneFour

/- Reserve -/
section
/- When the removal of a singleton leaves a class with two free paths,
   the other classes can be given a spare path. The first two starts in
   the core force enough vertices for this operation. -/

open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {H S M D U : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j l : Fin 3}

namespace ThreeRuns

/-- A positive color having two distinct starts in its core has at least
    three core vertices. A visit to the private clique forced by those
    starts needs two core vertices of a single run. -/
theorem third_core (r : ThreeRuns G p n S H) (dz : Zones G H M col)
    (hne : i ≠ l) {c : C} (hi : r.L i ∈ sliceOf col M (some c))
    (hl : r.L l ∈ sliceOf col M (some c))
    (hR : ∀ t, r.R t ∉ sliceOf col (H \ M) (some c)) :
    3 ≤ (sliceOf col M (some c)).card := by
  let A := sliceOf col M (some c)
  let U := sliceOf col (H \ M) (some c)
  have he := dz.arms c
  obtain ⟨v,hv⟩ := he.petal
  have hvH := (mem_sdiff.mp (mem_sliceOf.mp hv).1).1
  have used := r.shared_left hvH hne (he.cross _ hi _ hv).symm (he.cross _ hl _ hv).symm
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp used
  have miss : ∀ t, r.L t ∉ U := by
    intro t h
    have e := he.cross _ hi _ h
    exact r.gate.independent _ (r.starts i) _ (r.starts t) e
  obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := r.petal_visit dz ht hv (miss t) (hR t)
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ A, v ∉ r.Q t := by
    by_cases ht : t = i
    · subst t
      exact ⟨r.L l,hl,fun h => Finset.disjoint_left.mp (r.disjoint hne) h (r.run l).first⟩
    exact ⟨r.L i,hi,fun h => Finset.disjoint_left.mp (r.disjoint ht) h (r.run i).first⟩
  have hs : ({v,a,b} : Finset V) ⊆ A :=
    insert_subset hv (insert_subset ha' (singleton_subset_iff.mpr hb'))
  have ho : v ∉ ({a,b} : Finset V) := fun h => hv' (insert_subset ha (singleton_subset_iff.mpr hb) h)
  have hle := card_le_card hs
  rw [card_insert_of_notMem ho,card_pair hab] at hle
  exact hle

end ThreeRuns
namespace TwoChoice

theorem no_shared_color (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hj : r.L j ∉ M) : ∀ x ∈ ({r.L i,r.R i} : Finset V), col (r.L j) ≠ col x := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact r.petal_left_ne dz hj h.1.symm
  rw [mem_singleton.mp hx, h.2.2.1]
  exact r.petal_right_ne dz (h.2.2.1 ▸ hj) h.1.symm

private theorem other_index (h : i ≠ j) : ∃ v : Fin 3, i ≠ v ∧ j ≠ v :=
  (by decide : ∀ a b : Fin 3, a ≠ b → ∃ v, a ≠ v ∧ b ≠ v) i j h

theorem reserve_size (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hj : r.L j ∉ M) (hl : r.L i ∈ M) (hr : r.R i ∈ M)
    (huniq : ∀ t, r.L t = r.R t → t = j) :
    let a := col (r.L i)
    let D := ({r.L i,r.R i} : Finset V)
    2 ≤ (sliceOf col M a).card ∧
    (a ≠ none → 3 ≤ (sliceOf col M a).card) ∧
    (a = col (r.R i) → 2 ≤ (sliceOf col M a \ D).card) := by
  dsimp only
  obtain ⟨t,hit,hjt⟩ := other_index h.1
  have ht : r.L t ≠ r.R t := fun e => hjt (huniq _ e).symm
  have others := h.2.2.2.2.2 hl hr
  obtain ⟨htl,htr⟩ := others t ht
  have hleft : col (r.L t) = col (r.L i) := by
    by_contra hne
    exact r.gate.independent _ (r.starts t) _ (r.starts i) (dz.cross _ htl _ hl hne)
  have hright : col (r.R t) = col (r.R i) := by
    by_contra hne
    exact r.gate.reverse.independent _ (r.finishes t) _ (r.finishes i)
      (dz.cross _ htr _ hr hne)
  obtain ⟨hll,hlr,hrl,hrr⟩ := r.tips_ne hit
  refine ⟨one_lt_card.mpr ⟨_,in_own col hl,_,mem_sliceOf.mpr ⟨htl,hleft⟩,hll⟩,?_,?_⟩
  · intro hn
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hc]
    apply r.third_core dz hit (mem_sliceOf.mpr ⟨hl,hc⟩)
      (mem_sliceOf.mpr ⟨htl,hleft.trans hc⟩)
    intro l hm
    obtain ⟨hx,he⟩ := mem_sliceOf.mp hm
    have heq := huniq l (by by_contra hne; exact (mem_sdiff.mp hx).2 (others l hne).2)
    subst l
    have hn' := h.no_shared_color dz hj (r.L i) (mem_insert_self _ _)
    exact hn' ((congrArg col h.2.2.1).trans (he.trans hc.symm))
  intro he
  exact one_lt_card.mpr ⟨r.L t,mem_sdiff.mpr ⟨mem_sliceOf.mpr ⟨htl,hleft⟩,by
    simp [hll.symm,hrl.symm]⟩, r.R t,mem_sdiff.mpr ⟨mem_sliceOf.mpr
      ⟨htr,hright.trans he.symm⟩,by simp [hlr.symm,hrr.symm]⟩,ht⟩

end TwoChoice

/-- A core color with capacity to spare can supply one more fragment
    than its terminal count. -/
theorem Zones.additional (dz : Zones G H M col) {a : Option C}
    (hD : D ⊆ sliceOf col M a) (hd : 1 ≤ D.card) (hd' : D.card ≤ 2)
    (h1 : 2 ≤ (sliceOf col M a).card)
    (h2 : a ≠ none → 3 ≤ (sliceOf col M a).card)
    (h3 : D.card = 2 → 2 ≤ (sliceOf col M a \ D).card) :
    ∃ U, Bundle G M col (sliceOf col H a) D U ∧ U.card = D.card + 1 := by
  rcases a with _ | c
  · rw [dz.core_at_none]
    have ha := Arm.alpha_subset dz.small (sliceOf_sub col M none)
    rcases lt_or_eq_of_le hd' with hd1 | hd2
    · obtain ⟨x,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
      rw [card_singleton]
      exact Arm.bundle_core_spare ha (sliceOf_sub ..) (same_slice _ _ _)
        (singleton_subset_iff.mp hD) h1
    have hsub := card_sdiff_add_card_eq_card hD
    have := h3 hd2
    rw [hd2]
    exact Arm.bundle_core_two_spare ha (sliceOf_sub ..) (same_slice _ _ _) hD hd2 (by omega)
  have hc : ∀ v ∈ sliceOf col M (some c) ∪ sliceOf col (H \ M) (some c),
      ∀ w ∈ sliceOf col M (some c) ∪ sliceOf col (H \ M) (some c), col v = col w := by
    rw [← dz.whole]
    exact same_slice _ _ _
  have hs := h2 (by simp)
  rw [dz.whole]
  rcases lt_or_eq_of_le hd' with hd1 | hd2
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
    rw [card_singleton]
    exact (dz.arms c).bundle_spare (sliceOf_sub ..) hc (singleton_subset_iff.mp hD) hs
  rw [hd2]
  exact (dz.arms c).bundle_two_spare (sliceOf_sub ..) hc (hD.trans subset_union_left)
    hd2 hs (h3 hd2)

theorem TwoChoice.reserve (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hj : r.L j ∉ M) (hl : r.L i ∈ M) (hr : r.R i ∈ M)
    (huniq : ∀ t, r.L t = r.R t → t = j) :
    let a := col (r.L i)
    let D := ({r.L i,r.R i} : Finset V)
    ∃ U, Bundle G M col (sliceOf col (H \ {r.L j}) a) (sliceOf col D a) U ∧
      U.card = (sliceOf col D a).card + 1 := by
  dsimp only
  let a := col (r.L i)
  let D := ({r.L i,r.R i} : Finset V)
  have hx := h.no_shared_color dz hj _ (mem_insert_self _ _)
  have hz : sliceOf col {r.L j} a = ∅ := by
    ext v
    simp only [mem_sliceOf,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,he⟩
    exact hx he
  rw [sliceOf_diff,hz,sdiff_empty]
  obtain ⟨h1,h2,h3⟩ := h.reserve_size dz hj hl hr huniq
  have hsmall := card_le_card (sliceOf_sub col D a)
  have hcard : D.card = 2 := card_pair h.2.1
  have hpos : 1 ≤ (sliceOf col D a).card :=
    card_pos.mpr ⟨_,in_own col (mem_insert_self (r.L i) {r.R i})⟩
  have hsub : D ⊆ M := insert_subset hl (singleton_subset_iff.mpr hr)
  apply dz.additional (sliceOf_mono hsub) hpos (hsmall.trans hcard.le) h1 h2
  intro eq
  have e : sliceOf col D a = D := eq_of_subset_of_card_le (sliceOf_sub ..) (by omega)
  have hy : r.R i ∈ sliceOf col D a := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  change 2 ≤ (sliceOf col M a \ sliceOf col D a).card
  rw [e]
  exact h3 (mem_sliceOf.mp hy).2.symm

end Wow199

end

/- Reprice -/
section
open SimpleGraph Finset
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {H S M D U T Z : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j : Fin 3}

def Inventory (G : SimpleGraph V) (col : V → Option C) (H M T Z D : Finset V)
    (f : Option C → ℕ) : Prop :=
  ∀ c, ∃ A B, sliceOf col (T \ Z) c ⊆ A ∧ A ⊆ sliceOf col (H \ Z) c ∧
    Bundle G M col A (sliceOf col D c) B ∧ B.card = f c

namespace Inventory
variable {f : Option C → ℕ}

theorem realize [Fintype C] (h : Inventory G col H M T Z D f) :
    ∃ U, Supply G col H M T Z D U ∧ ∀ c, (sliceOf col U c).card = f c := by
  obtain ⟨W,U,h1,h2,hb,he⟩ := Bundle.assemble (fun c t => t = f c) h
  exact ⟨U,⟨W,h1,h2,hb⟩,he⟩

theorem change (h : Inventory G col H M T Z D f) (hT : T ⊆ H)
    (a : Option C) (hnew : ∃ K, Bundle G M col (sliceOf col (H \ Z) a)
      (sliceOf col D a) K ∧ K.card = (sliceOf col D a).card + 1) :
    Inventory G col H M T Z D
      (fun c => if c = a then (sliceOf col D a).card + 1 else f c) := by
  intro c
  dsimp only
  by_cases he : c = a
  · subst c
    obtain ⟨K,hK,he⟩ := hnew
    exact ⟨_,K,sliceOf_mono (sdiff_subset_sdiff hT (Subset.rfl)),Subset.rfl,hK,
      by rw [ite_eq_left rfl,he]⟩
  rw [ite_eq_right he]
  exact h c

end Inventory

theorem TwoChoice.has_balance (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hs : Supply G col H M r.used {r.L j} {r.L i,r.R i} U)
    (hb : Balanced col {r.L i,r.R i} U) : False := by
  obtain ⟨W,hT,hW,hb'⟩ := hs
  apply h.impossible hb' dz.cross hW hT
  intro c
  have he := hb c
  rw [card_pair h.2.1] at he
  exact he

/-- When the only class with any extra fragments supplies exactly two,
    add a single free fragment at a terminal of a different color. -/
theorem TwoChoice.rebalance [Fintype C] (h : TwoChoice r M col i j) (dz : Zones G H M col)
    (hj : r.L j ∉ M) (hl : r.L i ∈ M) (hr : r.R i ∈ M)
    (huniq : ∀ t, r.L t = r.R t → t = j)
    (f : Option C → ℕ)
    (hinv : Inventory G col H M r.used {r.L j} {r.L i,r.R i} f)
    (hs : f (col (r.L j)) = 2)
    (he : ∀ c, c ≠ col (r.L j) → f c = (sliceOf col {r.L i,r.R i} c).card) :
    False := by
  let a := col (r.L i)
  let z := col (r.L j)
  let D := ({r.L i,r.R i} : Finset V)
  have hn : z ≠ a := h.no_shared_color dz hj _ (mem_insert_self _ _)
  have hd : D.card = 2 := card_pair h.2.1
  have hz : (sliceOf col D z).card = 0 := by
    apply card_eq_zero.mpr
    ext v
    simp only [mem_sliceOf,notMem_empty,iff_false]
    exact fun hv => h.no_shared_color dz hj _ hv.1 hv.2.symm
  obtain ⟨U,hu,hc⟩ := (hinv.change r.used_sub a (h.reserve dz hj hl hr huniq)).realize
  have hz' : (sliceOf col U z).card = 2 := (hc z).trans
    ((ite_eq_right hn).trans hs)
  have ha : (sliceOf col U a).card = (sliceOf col D a).card + 1 :=
    (hc a).trans (ite_eq_left rfl)
  have hu5 : 5 ≤ U.card := by
    have := slice_gain (col := col) (D := D) hu.roots hn
    omega
  apply h.has_balance dz hu
  intro t
  have hsmall := (card_le_card (sliceOf_sub col D t)).trans hd.le
  change 2 * (sliceOf col U t).card + D.card / 2 ≤ U.card + (sliceOf col D t).card
  by_cases htz : t = z
  · subst t
    omega
  by_cases hta : t = a
  · subst t
    omega
  have hrest : (sliceOf col U t).card = (sliceOf col D t).card :=
    (hc t).trans ((ite_eq_right hta).trans (he t htz))
  omega

end Wow199

end

/- NoThreeRuns -/
section
/- Three visits can always be replaced by two when the component
   has the structure forced by the strict three-run estimate. -/

open SimpleGraph Finset Wow190
namespace Wow199
variable {V C : Type} [DecidableEq V] [DecidableEq C] {G : SimpleGraph V}
  {H S M D U T Z : Finset V} {col : V → Option C} {p : ℕ → V} {n : ℕ}
  {r : ThreeRuns G p n S H} {i j : Fin 3}

theorem Zones.inventory (d : Zones G H M col) (ht : T ⊆ H) (hz : Z.card ≤ 1)
    (hd : D ⊆ T \ Z) (hmax : ∀ c, (sliceOf col D c).card ≤ 2)
    (hav : Available col H M T Z D)
    (havoid : ∀ z ∈ Z, z ∉ M → ∀ x ∈ D, col z ≠ col x) :
    ∃ f, Inventory G col H M T Z D f ∧ ∀ c, Price col H M Z D c (f c) := by
  choose A B h1 h2 hb hprice using d.supply_at ht hz hd hmax hav havoid
  exact ⟨fun c => (B c).card,fun c => ⟨A c,B c,h1 c,h2 c,hb c,rfl⟩,hprice⟩

private theorem pair_slice_one {a b : V} (hne : col a ≠ col b) (t : Option C) :
    (sliceOf col {a,b} t).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxt⟩ := mem_sliceOf.mp hx
  obtain ⟨hy,hyt⟩ := mem_sliceOf.mp hy
  rw [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact (hne (hxt.trans hyt.symm)).elim
  · exact (hne (hyt.trans hxt.symm)).elim
  rfl

theorem FourChoice.max_two (q : FourChoice r M col i j) (t : Option C) :
    (sliceOf col {r.L i,r.R i,r.L j,r.R j} t).card ≤ 2 := by
  have he : ({r.L i,r.R i,r.L j,r.R j} : Finset V) =
      {r.L i,r.L j} ∪ {r.R i,r.R j} := by
    ext v
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  rw [he,sliceOf_union]
  exact (card_union_le ..).trans
    (Nat.add_le_add (pair_slice_one q.2.2.2.1 t) (pair_slice_one q.2.2.2.2.1 t))

theorem ThreeRuns.tips_used (r : ThreeRuns G p n S H) (i : Fin 3) :
    r.L i ∈ r.used ∧ r.R i ∈ r.used :=
  ⟨mem_biUnion.mpr ⟨i,mem_univ _,(r.run i).first⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,(r.run i).last⟩⟩

variable [Fintype C] [Nontrivial C]

theorem FourChoice.exclude (q : FourChoice r M col i j) (d : Zones G H M col) : False := by
  have hd : ({r.L i,r.R i,r.L j,r.R j} : Finset V) ⊆ r.used \ ∅ := by
    rw [sdiff_empty]
    exact insert_subset (r.tips_used i).1 (insert_subset (r.tips_used i).2
      (insert_subset (r.tips_used j).1 (singleton_subset_iff.mpr (r.tips_used j).2)))
  obtain ⟨U,hu,hp⟩ := d.supply r.used_sub (by simp) hd q.max_two q.2.2.2.2.2 (by simp)
  exact q.contradiction d hu hp

theorem TwoChoice.exclude (q : TwoChoice r M col i j) (d : Zones G H M col)
    (hh : (∃ l, l ≠ j ∧ r.L l = r.R l) ∨ r.L j ∉ M) : False := by
  let D := ({r.L i,r.R i} : Finset V)
  have hd : D ⊆ r.used \ {r.L j} := by
    obtain ⟨h1,_,h2,_⟩ := r.tips_ne q.1
    exact insert_subset (mem_sdiff.mpr ⟨(r.tips_used i).1,mt mem_singleton.mp h1⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(r.tips_used i).2,mt mem_singleton.mp h2⟩))
  have hmax : ∀ c, (sliceOf col D c).card ≤ 2 :=
    fun c => (card_le_card (sliceOf_sub col D c)).trans (card_pair q.2.1).le
  obtain ⟨f,hf,hcost⟩ := d.inventory r.used_sub (by simp) hd hmax q.2.2.2.1
    (by intro z hz; rw [mem_singleton.mp hz]; exact q.no_shared_color d)
  obtain ⟨U,hs,he⟩ := hf.realize
  have hp : Prices col H M {r.L j} D U := by
    intro c
    rw [he]
    exact hcost c
  obtain ⟨hj,h2,hEq⟩ := q.balance d hh hs hp (q.has_balance d hs)
  obtain ⟨hl,hr,huniq⟩ := q.exceptional d hp hj hEq
  exact q.rebalance d hj hl hr huniq f hf ((he _).symm.trans h2)
    (fun c hc => (he c).symm.trans (hEq c hc))

theorem ThreeRuns.no_zones (r : ThreeRuns G p n S H) (d : Zones G H M col) : False := by
  by_cases hc : (∀ i, r.L i = r.R i → r.L i ∈ M) ∧
      (∀ i j, r.L i = r.R i → r.L j = r.R j → i = j)
  · obtain ⟨i,j,q⟩ := r.four_choice d hc.1 hc.2
    exact q.exclude d
  have sel : ∃ l, r.L l = r.R l := by
    by_contra! h
    exact hc ⟨fun i he => (h i he).elim,fun i _ he _ => (h i he).elim⟩
  obtain ⟨i,j,q⟩ := r.two_of_single d (r.nonsingle d) sel
  apply q.exclude d
  by_contra! hm
  have all : ∀ l, r.L l = r.R l → l = j := fun l e =>
    by by_contra h; exact hm.1 l h e
  exact hc ⟨fun l e => (all l e).symm ▸ hm.2,fun a b ea eb =>
    (all a ea).trans (all b eb).symm⟩

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u : V} {n k : ℕ} {R S Y I H T : Finset V}

theorem Configuration.four_or_more (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k)
    (hT : Narrow G k S Y I T) : 4 ≤ (I ∩ T).card := by
  classical
  have hb := hT.multiple
  by_contra! h
  have he : (I ∩ T).card = 3 := by omega
  obtain ⟨_,_,_,_,_,_,_,M,c,_,_,hm,_,hsize⟩ := d.three_structure hp hn hs hT he
  have : Nontrivial ↥(pieces G (T \ M)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; exact hm)
  obtain ⟨col,hz⟩ := c.to_zones hm hsize
  have hg := d.gate hp hn hT.part
  obtain ⟨r⟩ := hg.three_runs ((d.openers_card T).trans he)
  exact r.no_zones hz

theorem Configuration.four_piece (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 3 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) :
    ∃ T, Narrow G k S Y I T ∧ 4 ≤ (I ∩ T).card := by
  obtain ⟨T,hT⟩ := d.toSides.narrow hk hs ht d.wide
  exact ⟨T,hT,d.four_or_more hp hn hs hT⟩

end

end Wow199

end
