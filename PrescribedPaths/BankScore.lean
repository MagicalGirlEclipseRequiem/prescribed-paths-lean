import PrescribedPaths.Sheet

/- In a column of nonnegative integers with total at least k, either k
   positive entries can be chosen, or all positive entries fit in k rows.
   An ordinary column only gains zero entries in the enlarged matrix. -/

open SimpleGraph Finset WowRadius84
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S E : Finset V} {k b : ℕ}

private theorem sum_flags (S E : Finset V) (f : V × Bool → ℕ) :
    (∑ r ∈ rows S E, f r) = (∑ x ∈ S, f (x,false)) + ∑ x ∈ E, f (x,true) := by
  have hd : Disjoint (S ×ˢ ({false} : Finset Bool)) (E ×ˢ ({true} : Finset Bool)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,c⟩ hx hy
    have hf : c = false := mem_singleton.mp (mem_product.mp hx).2
    have ht : c = true := mem_singleton.mp (mem_product.mp hy).2
    exact Bool.false_ne_true (hf.symm.trans ht)
  rw [rows,sum_union hd,sum_product,sum_product]
  simp

private theorem integer_top {α : Type} {A : Finset α} (f : α → ℕ)
    (hw : k ≤ A.card) (hs : k ≤ ∑ x ∈ A, f x) : k ≤ topLoad A k f := by
  classical
  let U := A.filter fun x => 0 < f x
  have sub : U ⊆ A := filter_subset _ _
  rcases le_total k U.card with h | h
  · obtain ⟨D,hD,hk⟩ := exists_subset_card_eq h
    have lower : (∑ _x ∈ D, 1 : ℕ) ≤ ∑ x ∈ D, f x :=
      sum_le_sum (fun x hx => (mem_filter.mp (hD hx)).2)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,hk] at lower
    exact lower.trans (top_ge f (hD.trans sub) hk)
  obtain ⟨D,hUD,hD,hk⟩ := exists_subsuperset_card_eq sub h hw
  have eq : (∑ x ∈ D, f x) = ∑ x ∈ A, f x := by
    apply sum_subset hD
    intro x hx hn
    exact Nat.eq_zero_of_not_pos (fun hpos => hn (hUD (mem_filter.mpr ⟨hx,hpos⟩)))
  exact hs.trans (eq ▸ top_ge f hD hk)

namespace Ticket

private theorem column (t : Ticket G k S H b) (hE : t.E ⊆ E) (j : Fin b) :
    k ≤ ∑ r ∈ rows S E, t.form.f j r := by
  rw [sum_flags]
  have real : (∑ x ∈ S, t.form.f j (x,false)) = (piecesAt G (t.C j) S).card := by
    change (∑ x ∈ S, if j ∈ Budget.tags G t.C x then 1 else 0 : ℕ) = _
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    congr 1
    ext x
    rw [mem_filter,Budget.mem_tags,mem_piecesAt]
  rw [real]
  exact (t.quota j).trans (Nat.add_le_add_left
    (sum_le_sum_of_subset (f := fun x => t.z x j) hE) _)

theorem scored (t : Ticket G k S H b) (hk : 1 ≤ k) (hw : k ≤ S.card) :
    Scored S k b t.form := by
  refine ⟨t.size,?_⟩
  intro E hE _
  have width : k ≤ (rows S E).card := by
    have sub : S ×ˢ ({false} : Finset Bool) ⊆ rows S E := subset_union_left
    exact hw.trans (by simpa using card_le_card sub)
  have total : b*k ≤ t.form.total S E := by
    have lower := sum_le_sum (s := univ) (fun j _ => t.column hE j)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lower
    exact lower
  have top : b*k ≤ t.form.top k S E := by
    have lower := sum_le_sum (s := univ)
      (fun j _ => integer_top (t.form.f j) width (t.column hE j))
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lower
    exact lower
  have score : (2*k-1)*k*b + k*b = 2*(k-1)*(b*k) + 2*(b*k) := by
    rw [show 2*k-1 = 2*(k-1)+1 by omega]
    ring
  exact score.trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ total) (Nat.mul_le_mul_left _ top))

end Ticket

noncomputable def ordinary (G : SimpleGraph V) (H : Finset V) : Sheet V where
  n := 1
  f := fun _ r => if r.2 then 0 else capacity G r.1 H
  more := ∅
  credit := 0

private theorem single_sum (t : ℕ) : (∑ _i : Fin 1, t) = t := by
  rw [sum_const,card_univ,Fintype.card_fin,one_smul]

theorem ordinary_sound [Fintype V] (G : SimpleGraph V) (S H : Finset V) :
    Sound G S H (ordinary G H) := by
  have ext (x y : V) : Extendible G H x y (Nat.dist (capacity G x H) (capacity G y H)) :=
    fun _ hB hx hy hd hc => row_distance_extension hB hx hy hd hc
  refine ⟨empty_subset _,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro x _
    change (∑ _i : Fin 1, capacity G x H) + (∑ _i : Fin 1, 0 : ℕ) ≤ capacity G x H
    rw [single_sum,single_sum,add_zero]
  · intro x _ y _ _
    change Extendible G H x y (∑ _i : Fin 1, Nat.dist (capacity G x H) (capacity G y H))
    rw [single_sum]
    exact ext x y
  intro x _ y _ _
  change Extendible G H x y ((∑ _i : Fin 1, Nat.dist (capacity G x H) (capacity G y H)) +
    (∑ _i : Fin 1, Nat.dist 0 (capacity G y H)) - capacity G y H)
  rw [single_sum,single_sum,Nat.dist_zero_left,Nat.add_sub_cancel]
  exact ext x y

private theorem ordinary_total (G : SimpleGraph V) (S E H : Finset V) :
    (ordinary G H).total S E = loadAt G S H := by
  change (∑ _i : Fin 1, ∑ r ∈ rows S E, if r.2 then 0 else capacity G r.1 H) = _
  rw [single_sum,sum_flags]
  simp [loadAt]

private theorem ordinary_top (G : SimpleGraph V) (E H : Finset V)
    (hw : k ≤ S.card) : peakLoad G k S H ≤ (ordinary G H).top k S E := by
  obtain ⟨A,hA,hk,he⟩ := top_exists (fun x => capacity G x H) hw
  have sub : A ×ˢ ({false} : Finset Bool) ⊆ rows S E := by
    intro r hr
    obtain ⟨hx,hf⟩ := mem_product.mp hr
    exact mem_union_left _ (mem_product.mpr ⟨hA hx,hf⟩)
  have size : (A ×ˢ ({false} : Finset Bool)).card = k := by simp [hk]
  have bound := top_ge (fun r : V × Bool => if r.2 then 0 else capacity G r.1 H) sub size
  rw [sum_product] at bound
  change peakLoad G k S H ≤
    ∑ _i : Fin 1, topLoad (rows S E) k (fun r => if r.2 then 0 else capacity G r.1 H)
  rw [single_sum,peakLoad,← he]
  simpa using bound

theorem ordinary_scored (hw : k ≤ S.card)
    (h : (2*k-1)*k*b ≤ 2*(k-1)*loadAt G S H + 2*peakLoad G k S H) :
    Scored S k b (ordinary G H) := by
  refine ⟨le_rfl,?_⟩
  intro E _ _
  rw [ordinary_total,show (ordinary G H).credit = 0 from rfl,mul_zero,add_zero]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ordinary_top G E H hw)) _)

end Wow199.Bank
