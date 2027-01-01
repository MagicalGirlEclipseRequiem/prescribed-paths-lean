import PrescribedPaths.Sheet

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S R Y I B E : Finset V}
    {x y : V} {k b : ℕ}

private theorem allocate {A : Type} [Fintype A] (m : ℕ)
    (f g : A → ℕ) (ht : ∑ i, f i = m) (bound : m ≤ ∑ i, g i) :
    ∃ u : A → A → ℕ, (∀ j, ∑ i, u i j = f j) ∧ (∀ i, ∑ j, u i j ≤ g i) := by
  classical
  induction m generalizing f g with
  | zero =>
    refine ⟨fun _ _ => 0,fun j => ?_,by simp⟩
    have h := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [ht] at h
    exact (by simp [Nat.eq_zero_of_le_zero h])
  | succ m ih =>
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (f := f)
      (show ∑ i, f i ≠ 0 from ht.trans_ne (Nat.succ_ne_zero _))
    obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero (f := g)
      (show ∑ i, g i ≠ 0 from by omega)
    let f' (i : A) := f i - if i = a then 1 else 0
    let g' (i : A) := g i - if i = c then 1 else 0
    have h1 (i) : f i = f' i + if i = a then 1 else 0 := by
      unfold f'
      split <;> subst_vars <;> omega
    have h2 (i) : g i = g' i + if i = c then 1 else 0 := by
      unfold g'
      split <;> subst_vars <;> omega
    have e := sum_congr (s₁ := univ) rfl (fun i _ => h1 i)
    have e' := sum_congr (s₁ := univ) rfl (fun i _ => h2 i)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at e e'
    change (∑ i, f i) = (∑ i, f' i) + 1 at e
    change (∑ i, g i) = (∑ i, g' i) + 1 at e'
    rw [e] at ht
    rw [e'] at bound
    obtain ⟨u,hu,hv⟩ := ih f' g' (Nat.add_right_cancel ht) (Nat.le_of_succ_le_succ bound)
    refine ⟨fun i j => u i j + if i = c then if j = a then 1 else 0 else 0,?_,?_⟩
    · intro j
      rw [sum_add_distrib,hu j,sum_ite_eq',ite_eq_left (mem_univ _)]
      exact (h1 j).symm
    intro i
    rw [sum_add_distrib,h2 i]
    apply Nat.add_le_add (hv i)
    by_cases h : i = c <;> simp [h]

open Budget

namespace Account
variable (l : Ledger G H S b)

noncomputable def visits (i j : Fin b) :=
  ((Icc 1 (l.m i)).filter fun a => j ∈ tags G l.C (l.f i a)).card

def active : Finset (Fin b) := univ.filter fun i => 0 < l.m i

theorem distribute (hq : Quota G k S H) :
    ∃ v : Fin b → Fin b → ℕ,
      (∀ i j, visits l i j ≤ v i j) ∧
      (∀ i, (∑ j, v i j) ≤ (l.D i).card + ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a)) ∧
      ∀ j, k ≤ (piecesAt G (l.C j) S).card + ∑ i ∈ active l, v i j := by
  obtain ⟨u,hu,hv⟩ := allocate _ (fun j => (l.discarded j).card)
    (fun i => (l.D i).card) rfl l.account
  let v (i j : Fin b) := u i j + visits l i j
  have hle (i) : (∑ j, v i j) ≤ (l.D i).card +
      ∑ a ∈ Icc 1 (l.m i), demand G l.C (l.f i a) := by
    unfold v visits
    rw [sum_add_distrib,l.column_sum]
    exact Nat.add_le_add (hv i) le_rfl
  refine ⟨v,fun i j => Nat.le_add_left _ _,hle,?_⟩
  intro j
  have eq : ∑ i ∈ active l, v i j = ∑ i, v i j := by
    apply sum_subset (filter_subset ..)
    intro i hi ho
    have hm : l.m i = 0 := Nat.eq_zero_of_not_pos (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    have hd : l.D i = ∅ := by
      have := (l.strips i).slots
      rwa [hm,range_zero,subset_empty] at this
    have := (single_le_sum (f := v i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hle i)
    simpa [hm,hd] using this
  rw [eq]
  unfold v visits
  rw [sum_add_distrib,hu j,← Nat.add_assoc]
  exact l.boundary hq j

end Account
end Wow199.Bank
