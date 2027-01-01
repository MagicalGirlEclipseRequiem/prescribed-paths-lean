import PrescribedPaths.AllTargets

open Finset
namespace Wow199.Alpha

/-- Count each entry once for its parent, and a second time if it is wide.
    A positive contribution at e leaves too little for all other parents
    in X to receive k, even when there are exactly |X| - 1 rows. -/
theorem cheap_tag {I C B : Type} [DecidableEq I] [DecidableEq C] [DecidableEq B]
    {k : ℕ} {X : Finset I} {J : Finset B} {e : I}
    (rows : B → Finset C) (parent : C → I) (wide : C → Prop) [DecidablePred wide]
    (few : J.card < X.card) (he : e ∈ X)
    (cost : ∀ b ∈ J, (rows b).card + ((rows b).filter wide).card ≤ k)
    (pos : ∃ b ∈ J, ∃ z ∈ rows b, parent z = e) :
    ∃ c ∈ X, c ≠ e ∧
      (∑ b ∈ J, (((rows b).filter fun z => parent z = c).card +
        ((rows b).filter fun z => parent z = c ∧ wide z).card)) < k := by
  let pay (c : I) (b : B) : ℕ :=
    ((rows b).filter fun z => parent z = c).card +
    ((rows b).filter fun z => parent z = c ∧ wide z).card
  have fibers (T : Finset C) :
      (∑ c ∈ X, (T.filter fun z => parent z = c).card) ≤ T.card := by
    rw [sum_card_fiberwise_eq_card_filter T X parent]
    exact card_filter_le _ _
  have row (b : B) (hb : b ∈ J) : (∑ c ∈ X, pay c b) ≤ k := by
    unfold pay
    rw [sum_add_distrib]
    refine (Nat.add_le_add (fibers (rows b)) ?_).trans (cost b hb)
    simpa only [filter_filter,and_comm] using fibers ((rows b).filter wide)
  have upper : (∑ c ∈ X, ∑ b ∈ J, pay c b) ≤ J.card * k := by
    rw [sum_comm,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum row
  have used : 0 < ∑ b ∈ J, pay e b := by
    obtain ⟨b,hb,z,hz,eq⟩ := pos
    have hit : 0 < ((rows b).filter fun v => parent v = e).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,eq⟩⟩
    apply lt_of_lt_of_le _ (single_le_sum (f := pay e) (fun _ _ => Nat.zero_le _) hb)
    unfold pay
    exact hit.trans_le (Nat.le_add_right ..)
  change ∃ c ∈ X, c ≠ e ∧ (∑ b ∈ J, pay c b) < k
  by_contra high
  have lower : (X.erase e).card * k ≤ ∑ c ∈ X.erase e, ∑ b ∈ J, pay c b := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro c hc
    obtain ⟨ne,inc⟩ := mem_erase.mp hc
    exact le_of_not_gt fun lt => high ⟨c,inc,ne,lt⟩
  have size := card_erase_add_one he
  have bound : J.card * k ≤ (X.erase e).card * k := Nat.mul_le_mul_right k (by omega)
  rw [← sum_erase_add _ _ he] at upper
  omega

end Wow199.Alpha
