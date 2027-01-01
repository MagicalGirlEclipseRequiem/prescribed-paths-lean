import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Logic.Equiv.Basic

/- ColorOrder -/
section
open Finset
namespace Wow199

variable {I C : Type} [DecidableEq I] [DecidableEq C]

private theorem color_insert (col : I → C) (c : C) {W : Finset I} {x : I} (hx : x ∉ W) :
    ((insert x W).filter fun i => col i = c).card =
      (W.filter fun i => col i = c).card + (if col x = c then 1 else 0) := by
  have hn : x ∉ W.filter (fun i => col i = c) := fun h => hx (mem_filter.mp h).1
  by_cases h : col x = c <;> simp [filter_insert, h, hn]

/-- An interior color with no slack must be used next. There is at most one,
    because two such colors would both have to equal the final color. -/
private theorem color_next (col : I → C) (W : Finset I) (x y : I) (hn : W.Nonempty)
    (h : ∀ c : C, 2 * (W.filter fun i => col i = c).card +
      (if col x = c then 1 else 0) + (if col y = c then 1 else 0) ≤ W.card + 1) :
    ∃ z ∈ W, col x ≠ col z ∧ ∀ c : C,
      2 * (W.filter fun i => col i = c).card + (if col y = c then 1 else 0) ≤
        W.card + (if col z = c then 1 else 0) := by
  let F := fun c : C => W.filter fun i => col i = c
  let d := fun c : C => 2 * (F c).card + (if col y = c then 1 else 0)
  have hp := card_pos.mpr hn
  have hb (c : C) : d c + (if col x = c then 1 else 0) ≤ W.card + 1 := by
    have := h c
    dsimp [d, F]
    omega
  by_cases ht : ∃ c, W.card < d c
  · obtain ⟨a,ha⟩ := ht
    have hxa : col x ≠ a := by
      intro he
      have := hb a
      rw [ite_eq_left he] at this
      omega
    have hfa : 0 < (F a).card := by
      dsimp [d] at ha
      split at ha <;> omega
    obtain ⟨z,hz⟩ := card_pos.mp hfa
    obtain ⟨hzW,hza⟩ := mem_filter.mp hz
    refine ⟨z,hzW,by rw [hza]; exact hxa,?_⟩
    intro c
    change d c ≤ W.card + (if col z = c then 1 else 0)
    rw [hza]
    by_cases he : a = c
    · rw [ite_eq_left he]
      have := hb c
      omega
    rw [ite_eq_right he]
    have hd : Disjoint (F a) (F c) := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu hv
      exact he ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
    have hsum : (F a).card + (F c).card ≤ W.card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    dsimp [d] at ha ⊢
    by_cases hya : col y = a
    · have hyc : col y ≠ c := fun h' => he (hya.symm.trans h')
      rw [ite_eq_left hya] at ha
      rw [ite_eq_right hyc]
      omega
    rw [ite_eq_right hya] at ha
    split <;> omega
  have hex : ∃ z ∈ W, col x ≠ col z := by
    by_contra hm
    have hfull : (W.filter fun i => col i = col x) = W := by
      refine Subset.antisymm (filter_subset _ _) ?_
      exact fun i hi => mem_filter.mpr ⟨hi,by_contra fun he => hm ⟨i,hi,Ne.symm he⟩⟩
    have := h (col x)
    rw [hfull, ite_eq_left rfl] at this
    omega
  obtain ⟨z,hz,hxz⟩ := hex
  refine ⟨z,hz,hxz,?_⟩
  intro c
  have hd : d c ≤ W.card := le_of_not_gt (fun hc => ht ⟨c,hc⟩)
  exact hd.trans (Nat.le_add_right _ _)

private theorem color_order_inner (col : I → C) (W : Finset I) (x y : I)
    (hx : x ∉ W) (hy : y ∉ W) (hxy : x ≠ y)
    (h : ∀ c : C, 2 * (W.filter fun i => col i = c).card +
      (if col x = c then 1 else 0) + (if col y = c then 1 else 0) ≤ W.card + 1) :
    ∃ l : List I, l.Nodup ∧ l.toFinset = insert x (insert y W) ∧
      l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun i j => col i ≠ col j) := by
  induction W using Finset.strongInductionOn generalizing x y with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · obtain ⟨z,hz,hxz,hs⟩ := color_next col W x y hn h
      have hzy : z ≠ y := fun e => hy (e ▸ hz)
      have hy' : y ∉ W.erase z := fun h' => hy (mem_erase.mp h').2
      obtain ⟨l,hl,hlW,hlz,hly,hr⟩ := ih (W.erase z) (erase_ssubset hz) z y
        (notMem_erase _ _) hy' hzy (by
          intro c
          have hf := color_insert col c (notMem_erase z W)
          rw [insert_erase hz] at hf
          have := hs c
          have := card_erase_add_one hz
          omega)
      rw [insert_comm z y,insert_erase hz] at hlW
      have hxl : x ∉ l := by
        rw [← List.mem_toFinset,hlW]
        simp [hxy,hx]
      refine ⟨x :: l,List.nodup_cons.mpr ⟨hxl,hl⟩,by rw [List.toFinset_cons,hlW],
        rfl,?_,hr.cons ?_⟩
      · cases l with
        | nil => simp at hlz
        | cons a t => exact hly
      rw [hlz]
      simpa using hxz
    have he := not_nonempty_iff_eq_empty.mp hn
    subst W
    have hne : col x ≠ col y := by
      intro heq
      have := h (col y)
      simp [heq] at this
    exact ⟨[x,y], by simp [hxy], by simp, rfl, rfl, by simp [List.isChain_cons,hne]⟩

/-- Arrange distinct items with prescribed first and last items and unequal
    colors at consecutive positions, subject to the color multiplicity bounds. -/
theorem color_order {U : Finset I} {x y : I} (col : I → C)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (h : ∀ c : C, 2 * (U.filter fun i => col i = c).card + 1 ≤ U.card +
      (if col x = c then 1 else 0) + (if col y = c then 1 else 0)) :
    ∃ l : List I, l.Nodup ∧ l.toFinset = U ∧ l.head? = some x ∧
      l.getLast? = some y ∧ l.IsChain (fun i j => col i ≠ col j) := by
  let W := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hW : insert x (insert y W) = U := by
    dsimp [W]
    rw [insert_erase hy',insert_erase hx]
  have hxW : x ∉ W := fun h' => notMem_erase x U (mem_erase.mp h').2
  have hyW : y ∉ W := notMem_erase _ _
  have hxi : x ∉ insert y W := by simp [hxy,hxW]
  rw [← hW]
  refine color_order_inner col W x y hxW hyW hxy ?_
  intro c
  have hc := h c
  rw [← hW, color_insert col c hxi, color_insert col c hyW,
    card_insert_of_notMem hxi,card_insert_of_notMem hyW] at hc
  omega

end Wow199

end

/- ColorPairStep -/
section
open Finset
namespace Wow199.ColorStep

variable {I C : Type} [DecidableEq I] [DecidableEq C] {W T : Finset I}
  {x z : I} {a b : C}

/-- Internal items have two available ends and terminals have one. -/
def freq (col : I → C) (W : Finset I) (a : C) :=
  (W.filter fun i => col i = a).card

def mass (col : I → C) (W T : Finset I) (a : C) :=
  2 * freq col W a + freq col T a

theorem freq_insert (col : I → C) (a : C) (hx : x ∉ W) :
    freq col (insert x W) a = freq col W a + (if col x = a then 1 else 0) := by
  have hn : x ∉ W.filter (fun i => col i = a) := fun h => hx (mem_filter.mp h).1
  by_cases h : col x = a <;> simp [freq, filter_insert, h, hn]

private theorem freq_erase (col : I → C) (a : C) (hx : x ∈ W) :
    freq col W a = freq col (W.erase x) a + (if col x = a then 1 else 0) := by
  have h := freq_insert col a (notMem_erase x W)
  rwa [insert_erase hx] at h

private theorem freq_sum (col : I → C) (W : Finset I) (hab : a ≠ b) :
    freq col W a + freq col W b ≤ W.card ∧
      ∀ i ∈ W, col i ≠ a → col i ≠ b → freq col W a + freq col W b < W.card := by
  let A := W.filter fun i => col i = a
  let B := W.filter fun i => col i = b
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact hab ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have he : freq col W a + freq col W b = (A ∪ B).card :=
    (card_union_of_disjoint hd).symm
  have hs : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [he]
  refine ⟨card_le_card hs,?_⟩
  intro i hi hia hib
  refine card_lt_card ⟨hs,fun h => ?_⟩
  rcases mem_union.mp (h hi) with h' | h'
  · exact hia (mem_filter.mp h').2
  exact hib (mem_filter.mp h').2

omit [DecidableEq I] in
private theorem mixed (col : I → C) (hn : W.Nonempty) (hT : T.card = 4)
    (h : ∀ a : C, mass col W T a ≤ W.card + 2) :
    ∃ x ∈ T, ∃ z ∈ W, col x ≠ col z := by
  by_contra hm
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨z,hz⟩ := hn
  have hsame : ∀ i ∈ T, ∀ j ∈ W, col i = col j :=
    fun i hi j hj => by_contra fun he => hm ⟨i,hi,j,hj,he⟩
  have hw : freq col W (col x) = W.card :=
    card_filter_eq_iff.mpr fun j hj => (hsame x hx j hj).symm
  have ht : freq col T (col x) = T.card :=
    card_filter_eq_iff.mpr fun i hi => (hsame i hi z hz).trans (hsame x hx z hz).symm
  have hb := h (col x)
  rw [mass,hw,ht] at hb
  omega

/-- Select a mixed pair consuming every color at equality.
    A tight color and a third occupied color rule out another tight color. -/
private theorem select_pair (col : I → C) (hn : W.Nonempty) (hT : T.card = 4)
    (h : ∀ a : C, mass col W T a ≤ W.card + 2) :
    ∃ x ∈ T, ∃ z ∈ W, col x ≠ col z ∧
      ∀ b : C, col x ≠ b → col z ≠ b → mass col W T b < W.card + 2 := by
  obtain ⟨i,hi,j,hj,hij⟩ := mixed col hn hT h
  by_cases hl : ∃ a, mass col W T a = W.card + 2
  · obtain ⟨a,ha⟩ := hl
    obtain ⟨x,hx,z,hz,hxz,huse⟩ :
        ∃ x ∈ T, ∃ z ∈ W, col x ≠ col z ∧ (col x = a ∨ col z = a) := by
      by_cases hm : col i = a ∨ col j = a
      · exact ⟨i,hi,j,hj,hij,hm⟩
      obtain ⟨hia,hja⟩ := not_or.mp hm
      by_cases ht : 0 < freq col T a
      · obtain ⟨u,hu⟩ := card_pos.mp ht
        obtain ⟨huT,hua⟩ := mem_filter.mp hu
        exact ⟨u,huT,j,hj,fun e => hja (e.symm.trans hua),.inl hua⟩
      have hw : 0 < freq col W a := by
        unfold mass at ha
        omega
      obtain ⟨u,hu⟩ := card_pos.mp hw
      obtain ⟨huW,hua⟩ := mem_filter.mp hu
      exact ⟨i,hi,u,huW,fun e => hia (e.trans hua),.inr hua⟩
    refine ⟨x,hx,z,hz,hxz,?_⟩
    intro b hxb hzb
    have hab : a ≠ b := by
      rcases huse with he | he
      · exact fun e => hxb (he.trans e)
      exact fun e => hzb (he.trans e)
    obtain ⟨hw,hw'⟩ := freq_sum col W hab
    obtain ⟨ht,ht'⟩ := freq_sum col T hab
    unfold mass at ha ⊢
    rcases huse with he | he
    · have := hw' z hz (fun hza => hxz (he.trans hza.symm)) hzb
      omega
    have := ht' x hx (fun hxa => hxz (hxa.trans he.symm)) hxb
    omega
  refine ⟨i,hi,j,hj,hij,?_⟩
  exact fun b _ _ => lt_of_le_of_ne (h b) (fun he => hl ⟨b,he⟩)

/-- Consume one terminal and promote one interior item to replace it. -/
theorem exchange (col : I → C) (hn : W.Nonempty) (hT : T.card = 4)
    (hd : Disjoint W T) (h : ∀ a : C, mass col W T a ≤ W.card + 2) :
    ∃ x ∈ T, ∃ z ∈ W, col x ≠ col z ∧ ∀ a : C,
      mass col (W.erase z) (insert z (T.erase x)) a ≤ (W.erase z).card + 2 := by
  obtain ⟨x,hx,z,hz,hxz,hrest⟩ := select_pair col hn hT h
  have hnz : z ∉ T.erase x :=
    fun hi => Finset.disjoint_left.mp hd hz (mem_erase.mp hi).2
  refine ⟨x,hx,z,hz,hxz,?_⟩
  intro a
  have he : mass col W T a = mass col (W.erase z) (insert z (T.erase x)) a +
      (if col x = a then 1 else 0) + (if col z = a then 1 else 0) := by
    unfold mass
    rw [freq_erase col a hz,freq_erase col a hx,freq_insert col a hnz]
    omega
  have := card_erase_add_one hz
  have := h a
  by_cases hx' : col x = a
  · rw [ite_eq_left hx'] at he
    omega
  by_cases hz' : col z = a
  · rw [ite_eq_left hz'] at he
    omega
  have := hrest a hx' hz'
  omega

end Wow199.ColorStep

end

/- ColorPairLinks -/
section
open Finset
namespace Wow199

variable {I C : Type} [DecidableEq I] [DecidableEq C]
  {A U : Finset I} {a b c d x z : I} {col : I → C}

/-- An ordering covering one set, with prescribed ends and consecutive
    items of distinct colors. -/
def ColorLink (col : I → C) (A : Finset I) (x y : I) : Prop :=
  ∃ l : List I, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧
    l.getLast? = some y ∧ l.IsChain (fun i j => col i ≠ col j)

/-- A partition into two orderings with prescribed endpoint pairs. -/
def ColorPair (col : I → C) (U : Finset I) (a b c d : I) : Prop :=
  ∃ A B : Finset I, Disjoint A B ∧ A ∪ B = U ∧
    ColorLink col A a b ∧ ColorLink col B c d

omit [DecidableEq C] in
theorem ColorLink.symm (h : ColorLink col A a b) : ColorLink col A b a := by
  obtain ⟨l,hl,hf,ha,hb,hr⟩ := h
  refine ⟨l.reverse,by simpa using hl,?_,by simpa using hb,by simpa using ha,?_⟩
  · rw [← hf]
    ext i
    simp
  rw [List.isChain_reverse]
  exact hr.imp fun _ _ he => Ne.symm he

omit [DecidableEq C] in
theorem ColorLink.prepend (h : ColorLink col A a b) (hx : x ∉ A) (hne : col x ≠ col a) :
    ColorLink col (insert x A) x b := by
  obtain ⟨l,hl,hf,ha,hb,hr⟩ := h
  have hn : x ∉ l := by rw [← List.mem_toFinset,hf]; exact hx
  refine ⟨x :: l,List.nodup_cons.mpr ⟨hn,hl⟩,by rw [List.toFinset_cons,hf],rfl,?_,hr.cons ?_⟩
  · cases l with
    | nil => simp at ha
    | cons _ _ => exact hb
  rw [ha]
  simpa using hne

omit [DecidableEq C] in
theorem ColorLink.append (h : ColorLink col A a b) (hx : x ∉ A) (hne : col x ≠ col b) :
    ColorLink col (insert x A) a x :=
  (h.symm.prepend hx hne).symm

omit [DecidableEq C] in
private theorem color_direct (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hu : col a ≠ col b) (hv : col c ≠ col d) :
    ColorPair col {a,b,c,d} a b c d := by
  refine ⟨{a,b},{c,d},by simp [hac.symm,had.symm,hbc.symm,hbd.symm],
    by ext i; simp only [mem_union,mem_insert,mem_singleton,or_assoc],?_,?_⟩
  · exact ⟨[a,b],by simp [hab],by simp,rfl,rfl,by simp [List.isChain_cons,hu]⟩
  exact ⟨[c,d],by simp [hcd],by simp,rfl,rfl,by simp [List.isChain_cons,hv]⟩

namespace ColorStep

theorem base (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ u : C, freq col {a,b,c,d} u ≤ 2) :
    ColorPair col {a,b,c,d} a b c d ∨ ColorPair col {a,b,c,d} a c b d := by
  have hcap (u : C) : (if col d = u then 1 else 0) + (if col c = u then 1 else 0) +
      (if col b = u then 1 else 0) + (if col a = u then 1 else 0) ≤ 2 := by
    have ha : a ∉ ({b,c,d} : Finset I) := by simp [hab,hac,had]
    have hb : b ∉ ({c,d} : Finset I) := by simp [hbc,hbd]
    have hc : c ∉ ({d} : Finset I) := by simp [hcd]
    have hf : freq col {d} u = (if col d = u then 1 else 0) := by
      simpa only [freq,insert_empty_eq,filter_empty,card_empty,Nat.zero_add] using
        freq_insert col u (notMem_empty d)
    have := h u
    rwa [freq_insert col u ha, freq_insert col u hb, freq_insert col u hc, hf] at this
  by_cases hok : col a ≠ col b ∧ col c ≠ col d
  · exact .inl (color_direct hab hac had hbc hbd hcd hok.1 hok.2)
  have huu : col a ≠ col c := by
    intro he
    have h' := hcap (col c)
    rw [ite_eq_left he,ite_eq_left rfl] at h'
    have hb : col b ≠ col c := by intro e; rw [ite_eq_left e] at h'; omega
    have hd : col d ≠ col c := by intro e; rw [ite_eq_left e] at h'; omega
    exact hok ⟨he ▸ hb.symm,hd.symm⟩
  have hvv : col b ≠ col d := by
    intro he
    have h' := hcap (col d)
    rw [ite_eq_left he,ite_eq_left rfl] at h'
    have ha : col a ≠ col d := by intro e; rw [ite_eq_left e] at h'; omega
    have hc : col c ≠ col d := by intro e; rw [ite_eq_left e] at h'; omega
    exact hok ⟨fun e => ha (e.trans he),hc⟩
  right
  rw [show ({a,b,c,d} : Finset I) = {a,c,b,d} by rw [insert_comm b c]]
  exact color_direct hac hab had hbc.symm hcd hbd huu hvv

omit [DecidableEq C] in
theorem restore (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hx : x ∈ ({a,b,c,d} : Finset I)) (hz : z ∉ ({a,b,c,d} : Finset I))
    (hne : col x ≠ col z) (hxU : x ∉ U)
    (h : ColorPair col U (Equiv.swap x z a) (Equiv.swap x z b)
      (Equiv.swap x z c) (Equiv.swap x z d)) :
    ColorPair col (insert x U) a b c d := by
  obtain ⟨A,B,hdis,rfl,hA,hB⟩ := h
  obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hxU)
  have hleft : Disjoint (insert x A) B := disjoint_insert_left.mpr ⟨hb,hdis⟩
  have hright : Disjoint A (insert x B) := disjoint_insert_right.mpr ⟨ha,hdis⟩
  simp only [mem_insert,mem_singleton] at hx hz
  obtain ⟨hza,hzb,hzc,hzd⟩ : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
    simpa only [not_or] using hz
  rcases hx with rfl | rfl | rfl | rfl
  · simp only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hab.symm hzb.symm,
      Equiv.swap_apply_of_ne_of_ne hac.symm hzc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hzd.symm] at hA hB
    exact ⟨_,_,hleft,insert_union ..,hA.prepend ha hne,hB⟩
  · simp only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hab hza.symm,
      Equiv.swap_apply_of_ne_of_ne hbc.symm hzc.symm,
      Equiv.swap_apply_of_ne_of_ne hbd.symm hzd.symm] at hA hB
    exact ⟨_,_,hleft,insert_union ..,hA.append ha hne,hB⟩
  · simp only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hac hza.symm,
      Equiv.swap_apply_of_ne_of_ne hbc hzb.symm,
      Equiv.swap_apply_of_ne_of_ne hcd.symm hzd.symm] at hA hB
    exact ⟨_,_,hright,by rw [union_insert],hA,hB.prepend hb hne⟩
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne had hza.symm,
    Equiv.swap_apply_of_ne_of_ne hbd hzb.symm,
    Equiv.swap_apply_of_ne_of_ne hcd hzc.symm] at hA hB
  exact ⟨_,_,hright,by rw [union_insert],hA,hB.append hb hne⟩

end ColorStep
end Wow199

end

/- ColorPair -/
section
open Finset
namespace Wow199

variable {I C : Type} [DecidableEq I] [DecidableEq C]
  {U T : Finset I} {a b c d x z : I}

namespace ColorStep

omit [DecidableEq C] in
private theorem swap_terminals (hx : x ∈ T) (hz : z ∉ T) :
    T.image (Equiv.swap x z) = insert z (T.erase x) := by
  have he : (T.erase x).image (Equiv.swap x z) = T.erase x := by
    calc
      _ = (T.erase x).image id := by
        apply image_congr
        intro i hi
        exact Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1
          (fun e => hz (e ▸ (mem_erase.mp hi).2))
      _ = _ := image_id
  calc
    _ = (insert x (T.erase x)).image (Equiv.swap x z) := by rw [insert_erase hx]
    _ = _ := by rw [image_insert,Equiv.swap_apply_left,he]

omit [DecidableEq C] in
theorem four (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset I).card = 4 := by
  simp [hab,hac,had,hbc,hbd,hcd]

/-- Promote one interior item, solve the smaller problem, and restore
    the consumed terminal at the appropriate end of the resulting pair. -/
theorem inner (col : I → C) (W : Finset I) (a b c d : I)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hd : Disjoint W ({a,b,c,d} : Finset I))
    (h : ∀ t : C, mass col W {a,b,c,d} t ≤ W.card + 2) :
    ColorPair col (W ∪ {a,b,c,d}) a b c d ∨ ColorPair col (W ∪ {a,b,c,d}) a c b d := by
  induction W using Finset.strongInductionOn generalizing a b c d with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · let T : Finset I := {a,b,c,d}
      have hT : T.card = 4 := four hab hac had hbc hbd hcd
      obtain ⟨x,hx,z,hz,hxz,hcap⟩ := exchange col hn hT hd h
      have hzT : z ∉ T := Finset.disjoint_left.mp hd hz
      have hxW : x ∉ W := Finset.disjoint_left.mp hd.symm hx
      let f := Equiv.swap x z
      have he : ({f a,f b,f c,f d} : Finset I) = insert z (T.erase x) := by
        have := swap_terminals hx hzT
        simpa only [T,image_insert,image_singleton,f] using this
      have hd' : Disjoint (W.erase z) ({f a,f b,f c,f d} : Finset I) := by
        rw [he]
        exact disjoint_insert_right.mpr ⟨notMem_erase _ _,
          hd.mono (erase_subset _ _) (erase_subset _ _)⟩
      have hrec := ih (W.erase z) (erase_ssubset hz) (f a) (f b) (f c) (f d)
        (f.injective.ne hab) (f.injective.ne hac) (f.injective.ne had)
        (f.injective.ne hbc) (f.injective.ne hbd) (f.injective.ne hcd)
        hd' (by rw [he]; exact hcap)
      have heq : W.erase z ∪ ({f a,f b,f c,f d} : Finset I) = W ∪ T.erase x := by
        rw [he,union_insert,← insert_union,insert_erase hz]
      rw [heq] at hrec
      have hxU : x ∉ W ∪ T.erase x := by simp [hxW]
      have hfull : W ∪ ({a,b,c,d} : Finset I) = insert x (W ∪ T.erase x) := by
        rw [← union_insert,insert_erase hx]
      rw [hfull]
      rcases hrec with hrec | hrec
      · exact .inl (restore hab hac had hbc hbd hcd hx hzT hxz hxU hrec)
      have hperm : ({a,c,b,d} : Finset I) = T := by
        unfold T
        rw [insert_comm c b]
      exact .inr (restore hac hab had hbc.symm hcd hbd
        (by rw [hperm]; exact hx) (by rw [hperm]; exact hzT) hxz hxU hrec)
    have hnil := not_nonempty_iff_eq_empty.mp hn
    subst W
    rw [empty_union]
    apply base hab hac had hbc hbd hcd
    intro t
    simpa [mass,freq] using h t

end ColorStep

open ColorStep

/-- Partition into two color-alternating paths with four prescribed terminals.
    Of the three possible pairings, the pairing of a with d is excluded. -/
theorem color_pair_order (col : I → C) {U : Finset I} {a b c d : I}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ t : C, 2 * (U.filter fun i => col i = t).card ≤ U.card - 2 +
      (({a,b,c,d} : Finset I).filter fun i => col i = t).card) :
    ColorPair col U a b c d ∨ ColorPair col U a c b d := by
  let T : Finset I := {a,b,c,d}
  let W := U \ T
  have hT : T.card = 4 := four hab hac had hbc hbd hcd
  have hs : T ⊆ U := by
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    exact hd
  have hU : W ∪ T = U := sdiff_union_of_subset hs
  have hdis : Disjoint W T := sdiff_disjoint
  rw [← hU]
  refine inner col W a b c d hab hac had hbc hbd hcd hdis ?_
  intro t
  have ht := h t
  have hdis' : Disjoint (W.filter fun i => col i = t) (T.filter fun i => col i = t) :=
    hdis.mono (filter_subset _ _) (filter_subset _ _)
  rw [← hU,filter_union,card_union_of_disjoint hdis',card_union_of_disjoint hdis,hT] at ht
  change 2 * freq col W t + freq col T t ≤ W.card + 2
  unfold freq
  change 2 * (_ + _) ≤ W.card + 4 - 2 + (T.filter fun i => col i = t).card at ht
  omega

end Wow199

end
