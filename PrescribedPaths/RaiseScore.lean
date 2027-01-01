import PrescribedPaths.BankScore

/- Removing a set of real rows and their optional companions can lower
   a column total and its largest k entries by at most the same amount.
   The extra q columns pay for k*q units of the removed load. -/

open SimpleGraph Finset
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S E U : Finset V}
  {k b q a : ℕ}

noncomputable def reduced (b q : ℕ) (t : Ticket G k (S ∪ U) (H \ U) (b+q)) : Sheet V :=
  { t.form with
    more := t.E \ U
    credit := b
    f := fun j r => if r.2 = true ∧ r.1 ∈ U then 0 else t.form.f j r }

private theorem trim_top {α : Type} [DecidableEq α] {A B : Finset α}
    (f g : α → ℕ) (hd : Disjoint A B) (hw : k ≤ A.card)
    (he : ∀ x ∈ A, f x = g x) :
    topLoad (A ∪ B) k f ≤ topLoad A k g + ∑ x ∈ B, f x := by
  have hcard : k ≤ (A ∪ B).card := hw.trans (card_le_card subset_union_left)
  obtain ⟨T,hT,hTk,htop⟩ := top_exists f hcard
  have hle : (T ∩ A).card ≤ k := (card_le_card inter_subset_left).trans hTk.le
  obtain ⟨D,hD,hsub,hk⟩ := exists_subsuperset_card_eq
    (show T ∩ A ⊆ A from inter_subset_right) hle hw
  have hcover : T ⊆ D ∪ B := by
    intro x hx
    rcases mem_union.mp (hT hx) with ha | hb
    · exact mem_union_left _ (hD (mem_inter.mpr ⟨hx,ha⟩))
    exact mem_union_right _ hb
  have eq : (∑ x ∈ D, f x) = ∑ x ∈ D, g x := sum_congr rfl (fun x hx => he _ (hsub hx))
  rw [← htop]
  refine (sum_le_sum_of_subset hcover).trans ?_
  rw [sum_union (hd.mono_left hsub),eq]
  exact Nat.add_le_add_right (top_ge g hsub hk) _

private theorem removed_load {T : Finset V} {n : ℕ} (t : Ticket G k (S ∪ U) T n) :
    t.form.total U U ≤ ∑ x ∈ U, capacity G x T := by
  have hd : Disjoint (U ×ˢ ({false} : Finset Bool)) (U ×ˢ ({true} : Finset Bool)) := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact Bool.false_ne_true ((mem_singleton.mp (mem_product.mp hr).2).symm.trans
      (mem_singleton.mp (mem_product.mp hr').2))
  have eq : t.form.total U U = ∑ x ∈ U, (t.form.wt (x,false) + t.form.wt (x,true)) := by
    unfold Sheet.total Sheet.wt
    rw [sum_comm,rows,sum_union hd,sum_product,sum_product]
    simp only [sum_singleton,sum_add_distrib]
  rw [eq]
  apply sum_le_sum
  intro x hx
  obtain ⟨A,hA,ht,hsize,_⟩ := t.tree x (mem_union_right S hx)
  have hr : t.form.wt (x,false) = Budget.demand G t.C x := by
    change (∑ j : Fin n, if j ∈ Budget.tags G t.C x then 1 else 0) = _
    rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _),sum_const,
      Nat.nsmul_eq_mul,Nat.mul_one]
    rfl
  rw [hr]
  exact hsize.trans (capacity_ge hA ht)

private theorem trim_bounds (t : Ticket G k (S ∪ U) (H \ U) (b+q))
    (hs : Disjoint S H) (hu : U ⊆ H) (he : E ⊆ S) (hw : k ≤ S.card) :
    t.form.total (S ∪ U) (E ∪ U) =
        (reduced b q t).total S E + t.form.total U U ∧
      t.form.top k (S ∪ U) (E ∪ U) ≤
        (reduced b q t).top k S E + t.form.total U U := by
  have split : rows (S ∪ U) (E ∪ U) = rows S E ∪ rows U U := by
    ext r
    simp only [rows,mem_union,mem_product]
    tauto
  have inS {r : V × Bool} (hr : r ∈ rows S E) : r.1 ∈ S :=
    (mem_union.mp hr).elim (fun h => (mem_product.mp h).1) (fun h => he (mem_product.mp h).1)
  have out {r : V × Bool} (hr : r ∈ rows S E) : r.1 ∉ U :=
    fun h => Finset.disjoint_left.mp hs (inS hr) (hu h)
  have hd : Disjoint (rows S E) (rows U U) := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    rcases mem_union.mp hr' with h | h <;> exact out hr (mem_product.mp h).1
  have width : k ≤ (rows S E).card := by
    have sub : S ×ˢ ({false} : Finset Bool) ⊆ rows S E := subset_union_left
    exact hw.trans (by simpa using card_le_card sub)
  have agree (j : Fin (b+q)) (r) (hr : r ∈ rows S E) :
      t.form.f j r = (reduced b q t).f j r := by
    simp only [reduced,ite_eq_right (show ¬ (r.2 = true ∧ r.1 ∈ U) from fun h => out hr h.2)]
  constructor
  · dsimp only [Sheet.total,reduced,Ticket.form]
    rw [split,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [sum_union hd]
    exact congrArg (· + _) (sum_congr rfl (agree j))
  dsimp only [Sheet.top,Sheet.total,reduced,Ticket.form]
  rw [split,← sum_add_distrib]
  exact sum_le_sum fun j _ => trim_top _ _ hd width (agree j)

private theorem pay_loss {L T A B : ℕ} (hk : 4 ≤ k)
    (lower : (2*k-1)*k*(b+q) + k*(b+q) ≤ 2*(k-1)*L + 2*T)
    (hl : L ≤ A+(k*q+a)) (ht : T ≤ B+(k*q+a)) :
    (2*k-1)*k*b + k*b ≤ 2*(k-1)*A + 2*B + 2*k*a := by
  have h2 : 1 ≤ 2*k := by omega
  have h1 : 1 ≤ k := by omega
  apply Nat.le_of_add_le_add_right (b := 2*k*(k*q))
  calc
    _ = (2*k-1)*k*b + k*b + ((2*k-1)+1)*(k*q) := by rw [Nat.sub_add_cancel h2]
    _ = (2*k-1)*k*(b+q) + k*(b+q) := by ring
    _ ≤ 2*(k-1)*L + 2*T := lower
    _ ≤ 2*(k-1)*(A+(k*q+a)) + 2*(B+(k*q+a)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ ht)
    _ = 2*(k-1)*A + 2*B + 2*((k-1)+1)*(k*q+a) := by ring
    _ = _ := by rw [Nat.sub_add_cancel h1]; ring

theorem reduced_bounds (t : Ticket G k (S ∪ U) (H \ U) (b+q))
    (hs : Disjoint S H) (hu : U ⊆ H) (hsize : (t.E \ U).card ≤ b)
    (hk : 4 ≤ k) (hw : k ≤ S.card) {a : ℕ}
    (loss : (∑ x ∈ U, capacity G x (H \ U)) ≤ k*q+a) :
    (reduced b q t).more.card ≤ (reduced b q t).credit ∧
    ∀ E, (reduced b q t).more ⊆ E → E ⊆ S →
      (2*k-1)*k*b + k*b ≤ 2*(k-1)*(reduced b q t).total S E +
        2*(reduced b q t).top k S E + 2*k*a := by
  refine ⟨hsize,?_⟩
  intro E hE he
  have sub : t.E ⊆ E ∪ U := by
    intro x hx
    by_cases hm : x ∈ U
    · exact mem_union_right _ hm
    exact mem_union_left _ (hE (mem_sdiff.mpr ⟨hx,hm⟩))
  have width : k ≤ (S ∪ U).card := hw.trans (card_le_card subset_union_left)
  have lower := (t.scored (by omega) width).score (E ∪ U) sub
    (union_subset_union he (Subset.rfl : U ⊆ U))
  obtain ⟨total,top⟩ := trim_bounds t hs hu he hw
  have removed := (removed_load t).trans loss
  exact pay_loss hk lower (total.le.trans (Nat.add_le_add_left removed _))
    (top.trans (Nat.add_le_add_left removed _))

theorem reduced_score (t : Ticket G k (S ∪ U) (H \ U) (b+q))
    (hs : Disjoint S H) (hu : U ⊆ H) (hsize : (t.E \ U).card ≤ b)
    (hk : 4 ≤ k) (hw : k ≤ S.card) {a : ℕ}
    (loss : (∑ x ∈ U, capacity G x (H \ U)) ≤ k*q+a) :
    ∀ E, (reduced b q t).more ⊆ E → E ⊆ S →
      (2*k-1)*k*b + k*b ≤ 2*(k-1)*(reduced b q t).total S E +
        2*(reduced b q t).top k S E + 2*k*a :=
  (reduced_bounds t hs hu hsize hk hw loss).2

end Wow199.Bank
