import PrescribedPaths.CodedHead
import PrescribedPaths.CodedGap
import PrescribedPaths.CodedClass
import PrescribedPaths.CodedBudget

/- Refine each active run by the components of its attainable endpoints.
   A nonclique component supplies two units at every gap it meets.
   A gap containing the currently first root is kept in reserve. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

section
variable {I C B : Type} [DecidableEq I] [DecidableEq B] [DecidableEq C]
  {c : I} {k a : ℕ} {J : Finset B} {j : B} {U : Finset C} {z : C}

theorem charge_rows (rows : B → Finset C) (parent : C → I)
    (wide : C → Prop) [DecidablePred wide] (hj : j ∈ J)
    (base : z ∈ rows j) (bz : parent z = c)
    (good : ∀ y ∈ U, parent y = c)
    (pay : ∀ y ∈ U, k ≤ a + ((J.erase j).filter (fun b => y ∈ rows b)).card) :
    (U.card + (U.filter wide).card) * (k - a) + (if wide z then 2 else 1) ≤
      ∑ b ∈ J, (((rows b).filter fun y => parent y = c).card +
        ((rows b).filter fun y => parent y = c ∧ wide y).card) := by
  let P (b : B) := ((rows b).filter fun y => parent y = c).card +
    ((rows b).filter fun y => parent y = c ∧ wide y).card
  have low (D : Finset C) (sub : D ⊆ U) (h : C → Prop) [DecidablePred h]
      (hit : ∀ y ∈ D, h y) :
      D.card * (k-a) ≤ ∑ b ∈ J.erase j, ((rows b).filter h).card := by
    have one (y : C) (hy : y ∈ D) :
        k-a ≤ ∑ b ∈ J.erase j, if y ∈ rows b then 1 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact Nat.sub_le_iff_le_add'.mpr (pay y (sub hy))
    rw [← Nat.nsmul_eq_mul,← sum_const]
    refine (sum_le_sum one).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro b _
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).2,hit _ (mem_filter.mp hy).1⟩
  have sz : (U.card + (U.filter wide).card) * (k-a) ≤ ∑ b ∈ J.erase j, P b := by
    unfold P
    rw [Nat.add_mul,sum_add_distrib]
    exact Nat.add_le_add (low U Subset.rfl _ good)
      (low _ (filter_subset wide U) _ (fun y h =>
        ⟨good y (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  have extra : (if wide z then 2 else 1) ≤ P j := by
    unfold P
    have u : 0 < ((rows j).filter fun y => parent y = c).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨base,bz⟩⟩
    split
    · next h =>
        have v : 0 < ((rows j).filter fun y => parent y = c ∧ wide y).card :=
          card_pos.mpr ⟨z,mem_filter.mpr ⟨base,bz,h⟩⟩
        omega
    omega
  change _ ≤ ∑ b ∈ J, P b
  rw [← sum_erase_add _ _ hj]
  exact Nat.add_le_add sz extra

theorem charge_arithmetic {d b : ℕ} (hk : 4 ≤ k) (ha : 1 ≤ a) (small : a ≤ 3)
    (one : 1 ≤ d) (two : 2 ≤ a → 2 ≤ d)
    (three : 3 ≤ a → 3 ≤ d ∨ 2 ≤ b) (hb : 1 ≤ b) :
    k ≤ d * (k-a) + b := by
  by_cases h : a = 1
  · have := Nat.mul_le_mul_right (k-a) one
    omega
  have := Nat.mul_le_mul_right (k-a) (two (by omega))
  by_cases g : a = 2
  · omega
  rcases three (by omega) with m | m
  · have := Nat.mul_le_mul_right (k-a) m
    omega
  omega

end

namespace Idle
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
  {F : SimpleGraph V} [DecidableRel F.Adj]
  {p q : ℕ → V} {n t k : ℕ} {w : V} {T : Finset V}
  {b : ℕ × ℕ} {g : V → C} {color : C}

/-- In a fixed ordering each component of the local orbit pays in gaps
    strictly beyond the gap containing the first root. -/
theorem color_payment (d : Idle F w p n T) (h : Reach F p n q)
    (pos : 0 < t) (ht : t ≤ n) (hs : q t ∈ T) (off : ∀ i, i < t → q i ∉ T)
    (early : ∀ a z, GapView p q n (ends F p n) b a z → a ≤ t)
    (agree : ∀ x ∈ ends F p n, ∀ y ∈ ends F p n, F.Adj x y → g x = g y)
    (used : ∃ x ∈ moving F q t, g x = color)
    (cut : ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) (runTag p n T (q 0)) x) →
        k ≤ (fringe F J).card) :
    k ≤ K3.independenceNumber F (moving F q t) +
      (((rootGaps p n (ends F p n) T).erase b).filter
         (fun i => color ∈ marks F p (ends F p n) g i)).card := by
  classical
  have same := fun x (hx : x ∈ moving F q t) => d.local_tag h pos ht off hx
  obtain ⟨r,l,v,tag⟩ := ShortHead.choose_color
    (ShortHead.line_part (h.line d.path.toLine) ht) pos
    (fun x hx y hy => agree x (same _ hx).1 y (same _ hy).1) used
  have lb := cut v.D ⟨_,v.first_D⟩ (fun _ hv => same _ (v.sub_D hv))
  let U := fringe F v.D \ v.M
  have le : (fringe F v.D).card ≤ v.M.card + U.card := by
    have sub : fringe F v.D ⊆ v.M ∪ U := by
      intro y hy
      by_cases hy' : y ∈ v.M
      · exact mem_union_left _ hy'
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hy'⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  apply lb.trans
  apply le.trans
  apply Nat.add_le_add v.independent
  choose! first last view using fun i (hi : i ∈ gaps p n (ends F p n)) =>
    (mem_gaps.mp hi).orientation h
  apply card_le_card_of_surjOn (fun i => q (first i))
  intro y hy
  obtain ⟨hf,hm⟩ := mem_sdiff.mp hy
  obtain ⟨ny,x,hx,e⟩ := mem_fringe.mp hf
  have out : ¬On q t y := fun h => hm (v.mem_M.mpr ⟨ny,h,_,hx,e.symm⟩)
  obtain ⟨_,_,_,_,hS,_⟩ := d.later_root h ht hs (v.sub_D hx) e out
  have hx' := same _ (v.sub_D hx)
  obtain ⟨i,hi,port⟩ := at_port d.path.toSealed hx'.1 e (fun he => d.end_out he hS)
  have loc := d.later_front h ht hs (v.sub_D hx) e out (view i hi) port
  have diff : i ≠ b := by
    rintro rfl
    exact loc.2.not_ge (early _ _ (view _ hi))
  have sp := mem_gaps.mp hi
  have mark : i ∈ rootGaps p n (ends F p n) T := by
    apply mem_rootGaps.mpr
    refine ⟨sp,?_⟩
    rcases mem_portals.mp port with eq | eq
    · exact ⟨_,le_rfl,sp.ord,eq ▸ hS⟩
    exact ⟨_,sp.ord,le_rfl,eq ▸ hS⟩
  refine ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨diff,mark⟩,
    mem_marks.mpr ⟨x,⟨hx'.1,tag _ hx⟩,?_⟩⟩,loc.1⟩
  rcases mem_portals.mp port with eq | eq
  · exact .inl (eq ▸ e)
  exact .inr (eq ▸ e)

end Idle
end Wow199.Alpha

namespace Wow199.Alpha

section
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {F : SimpleGraph V} {E A : Finset V} {f : V → Finset ℕ} {g : V → C}
  {c : Finset ℕ} {x : V}

/-- An independent set selects distinct components except where a
    nonclique component is allowed to pay twice. If a stable triple
    costs just two units, its entire tag is one rich component. -/
theorem charge_colors
    (wide : C → Prop) [DecidablePred wide]
    (bound : ∀ B : Finset V, (∀ v ∈ B, Part E f c v) → Stable F B → B.card ≤ 3)
    (agree : ∀ v ∈ E, ∀ y ∈ E, F.Adj v y → g v = g y)
    (plain : ∀ z, ¬wide z → ∀ v, Part E f c v → ∀ y, Part E f c y →
        g v = z → g y = z → v ≠ y → F.Adj v y)
    (hx : Part E f c x) (hA : ∀ v ∈ A, Part E f c v)
    (ha : Stable F A) (pos : 1 ≤ A.card) :
    let U := A.image g
    let d := U.card + (U.filter wide).card
    1 ≤ d ∧ (2 ≤ A.card → 2 ≤ d) ∧
      (3 ≤ A.card → 3 ≤ d ∨ 2 ≤ (if wide (g x) then 2 else 1)) := by
  let U := A.image g
  have size : 0 < U.card := card_pos.mpr ((card_pos.mp pos).image _)
  have no : (U.filter wide).card = 0 → U.card = A.card := by
    intro h
    apply card_image_of_injOn
    intro v hv y hy eq
    by_contra ne
    have small : ¬wide (g y) := by
      intro w
      exact (card_pos.mpr (show (U.filter wide).Nonempty from
        ⟨_,mem_filter.mpr ⟨mem_image_of_mem g hy,w⟩⟩)).ne' h
    exact ha v hv y hy (plain _ small _ (hA _ hv) _ (hA _ hy) eq rfl ne)
  change 1 ≤ U.card + (U.filter wide).card ∧
    (2 ≤ A.card → 2 ≤ U.card + (U.filter wide).card) ∧
    (3 ≤ A.card → 3 ≤ U.card + (U.filter wide).card ∨ _)
  refine ⟨by omega,by omega,?_⟩
  intro high
  refine or_iff_not_imp_left.mpr fun small => ?_
  have seen : g x ∈ U := by
    by_contra miss
    have far : Apart F A {x} := by
      refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
      · intro v hv eq
        rw [mem_singleton.mp eq] at hv
        exact miss (mem_image_of_mem _ hv)
      intro v hv y hy edge
      rw [mem_singleton.mp hy] at edge
      exact miss (mem_image.mpr ⟨v,hv,agree v (hA _ hv).1 x hx.1 edge⟩)
    have sta : Stable F {x} := fun _ h _ l e =>
      e.ne ((mem_singleton.mp h).trans (mem_singleton.mp l).symm)
    have upper := bound (A ∪ {x}) (by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact hA v h
      rwa [mem_singleton.mp h]) (far.join_stable ha sta)
    rw [card_union_of_disjoint far.1,card_singleton] at upper
    omega
  have sz : U.card ≤ 1 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (U.filter wide).card by omega)
  have hxw := (mem_filter.mp hz).2
  have eq : z = g x := card_le_one.mp sz z (mem_filter.mp hz).1 _ seen
  rw [eq] at hxw
  simp [hxw]
end

namespace Idle

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
  {F : SimpleGraph V} [DecidableRel F.Adj] {p : ℕ → V} {n k : ℕ}
  {w : V} {T : Finset V} {g : V → C} {c : Finset ℕ}

theorem four_of_cheap (d : Idle F w p n T) (hk : 4 ≤ k)
    (parent : C → Finset ℕ) (wide : C → Prop) [DecidablePred wide]
    (par : ∀ v ∈ ends F p n, parent (g v) = runTag p n T v)
    (agree : ∀ x ∈ ends F p n, ∀ y ∈ ends F p n, F.Adj x y → g x = g y)
    (plain : ∀ z, ¬wide z → ∀ x, Part (ends F p n) (runTag p n T) c x →
      ∀ y, Part (ends F p n) (runTag p n T) c y → g x = z → g y = z → x ≠ y → F.Adj x y)
    (cut : ∀ J : Finset V, J.Nonempty →
      (∀ x ∈ J, Part (ends F p n) (runTag p n T) c x) → k ≤ (fringe F J).card)
    (mem : c ∈ labels (ends F p n) (runTag p n T))
    (low : (∑ b ∈ rootGaps p n (ends F p n) T,
      (((marks F p (ends F p n) g b).filter fun z => parent z = c).card +
       ((marks F p (ends F p n) g b).filter fun z => parent z = c ∧ wide z).card)) < k) :
    ∃ A : Finset V, (∀ v ∈ A, Part (ends F p n) (runTag p n T) c v) ∧
      Stable F A ∧ 4 ≤ A.card := by
  classical
  by_contra! bad
  have bound (B : Finset V) (sub : ∀ v ∈ B, Part (ends F p n) (runTag p n T) c v)
      (st : Stable F B) : B.card ≤ 3 := Nat.le_of_lt_succ (bad _ sub st)
  obtain ⟨a,ha,rfl⟩ := mem_labels.mp mem
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp ha
  obtain ⟨t,pos,tn,hs,off⟩ := d.first_root hq
  obtain ⟨b,hb,hit,view⟩ := d.first_gap hq pos tn hs off
  obtain ⟨v,hv,atv⟩ := mem_marks.mp hit
  obtain ⟨A,sub,stable,eq⟩ := maximum_stable F (moving F q t)
  have cls := fun x (hx : x ∈ A) => d.local_tag hq pos tn off (sub hx)
  have card : 1 ≤ A.card := eq.symm ▸ Road.move_one F q t
  obtain ⟨one,two,three⟩ := charge_colors wide bound agree plain hv cls stable card
  have arith := charge_arithmetic hk card (bound _ cls stable) one two three
    (show 1 ≤ if wide (g v) then 2 else 1 by split <;> omega)
  let rows := marks F p (ends F p n) g
  have paid : ∀ z ∈ A.image g, k ≤ A.card +
      (((rootGaps p n (ends F p n) T).erase b).filter (fun i => z ∈ rows i)).card := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [eq]
    exact d.color_payment hq pos tn hs off view agree ⟨x,sub hx,rfl⟩ cut
  have init : g v ∈ rows b := mem_marks.mpr ⟨v,⟨hv.1,rfl⟩,atv⟩
  have good : ∀ z ∈ A.image g, parent z = runTag p n T (q 0) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (par _ (cls _ hx).1).trans (cls _ hx).2
  exact low.not_ge (arith.trans (charge_rows rows parent wide hb init
    ((par _ hv.1).trans hv.2) good paid))

end Idle
end Wow199.Alpha
