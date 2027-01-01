import PrescribedPaths.Sheet

/- A private representative can be charged twice. It extends the tree
   containing both roots and, independently, any tree rooted at the
   second root inside the set certified by the first root. -/

open SimpleGraph Finset WowRadius84
namespace Wow199.Bank.Ticket

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S B A L : Finset V}
  {k b : ℕ} {x y : V}

private theorem representatives (t : Ticket G k S H b)
    (J : Finset (Fin b)) (P : V → Prop)
    (pick : ∀ j ∈ J, ∃ v ∈ t.C j, P v) :
    ∃ L ⊆ H, L.card = J.card ∧ Stable G L ∧ ∀ v ∈ L, P v := by
  choose f hf hp using fun j : ↥J => pick j.val j.property
  have hinj : Function.Injective f := by
    intro i j he
    by_contra h
    have hne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    exact Finset.disjoint_left.mp (t.classes.2.2 _ _ hne).1 (hf i) (he.symm ▸ hf j)
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact t.classes.1 _ (hf i)
  · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  · intro v hv w hw e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    have hne : i.val ≠ j.val := fun h => e.ne (congrArg f (Subtype.ext h))
    exact (t.classes.2.2 _ _ hne).2 _ (hf i) _ (hf j) e
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact hp i

private theorem row_sum (t : Ticket G k S H b) (x : V) :
    t.form.wt (x,false) = Budget.demand G t.C x := by
  change (∑ j : Fin b, if j ∈ Budget.tags G t.C x then 1 else 0) = _
  rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _),sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  rfl

private theorem changed_rows (t : Ticket G k S H b) (x y : V) :
    t.form.gap (x,false) (y,false) =
      (univ.filter fun j => ¬(j ∈ Budget.tags G t.C x ↔ j ∈ Budget.tags G t.C y)).card := by
  let X := Budget.tags G t.C x
  let Y := Budget.tags G t.C y
  change (∑ j : Fin b, Nat.dist (if j ∈ X then 1 else 0) (if j ∈ Y then 1 else 0)) = _
  calc
    _ = ∑ j : Fin b, if ¬(j ∈ X ↔ j ∈ Y) then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hx : j ∈ X <;> by_cases hy : j ∈ Y <;> simp [hx,hy,Nat.dist]
    _ = _ := by rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

/-- Each differing real entry supplies a leaf adjacent to just one root. -/
private theorem single_gap (t : Ticket G k S H b) (x y : V) :
    Extendible G H x y (t.form.gap (x,false) (y,false)) := by
  intro B hB hx hy hd honly
  rw [changed_rows]
  let J := univ.filter fun j => ¬(j ∈ Budget.tags G t.C x ↔ j ∈ Budget.tags G t.C y)
  let P := fun v => ∃! z, z ∈ B ∧ G.Adj v z
  have get {a c : V} (ha : a ∈ B)
      (h : ∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = a ∨ z = c)
      (j : Fin b) (h₁ : j ∈ Budget.tags G t.C a) (h₂ : j ∉ Budget.tags G t.C c) :
      ∃ v ∈ t.C j, P v := by
    obtain ⟨v,hv,e⟩ := Budget.mem_tags.mp h₁
    refine ⟨v,hv,a,⟨ha,e.symm⟩,?_⟩
    rintro z ⟨hz,ez⟩
    exact (h _ (t.classes.1 _ hv) _ hz ez).resolve_right
      (fun he => h₂ (Budget.mem_tags.mpr ⟨v,hv,he ▸ ez.symm⟩))
  have pick : ∀ j ∈ J, ∃ v ∈ t.C j, P v := by
    intro j hj
    have hn := (mem_filter.mp hj).2
    by_cases h : j ∈ Budget.tags G t.C x
    · exact get hx honly j h (fun h' => hn (iff_of_true h h'))
    exact get hy (fun v hv z hz e => (honly v hv z hz e).symm) j
      (by_contra fun h' => hn (iff_of_false h h')) h
  obtain ⟨L,hl,he,hstab,hp⟩ := t.representatives J P pick
  exact ⟨L,hl,add_leaves hB L (hd.symm.mono_right hl) hstab hp,he.ge⟩

private noncomputable def exclusive (t : Ticket G k S H b) (x y : V) :=
  univ.filter fun j => j ∈ Budget.tags G t.C y ∧ j ∉ Budget.tags G t.C x ∧ t.z x j = 0

/-- In a column hit by y, two units beyond the charge at x are needed
    only if both entries at x vanish. -/
private theorem pair_cost (t : Ticket G k S H b) (x y : V) :
    t.form.gap (x,false) (y,false) + t.form.gap (x,true) (y,false) ≤
      Budget.demand G t.C x + (∑ j, t.z x j) + 2*(t.exclusive x y).card := by
  let X := Budget.tags G t.C x
  let Y := Budget.tags G t.C y
  have hs : (∑ j : Fin b, if j ∈ Y ∧ j ∉ X ∧ t.z x j = 0 then 2 else 0) =
      2*(t.exclusive x y).card := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    rfl
  rw [← hs, ← row_sum]
  change (∑ j : Fin b, Nat.dist (if j ∈ X then 1 else 0) (if j ∈ Y then 1 else 0)) +
    (∑ j : Fin b, Nat.dist (t.z x j) (if j ∈ Y then 1 else 0)) ≤
    (∑ j : Fin b, if j ∈ X then 1 else 0) + _ + _
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hx : j ∈ X <;> by_cases hy : j ∈ Y <;> by_cases hz : t.z x j = 0 <;>
    simp [hx,hy,hz,Nat.dist] <;> omega

private theorem private_leaves (t : Ticket G k S H b) (x y : V)
    (hA : ∀ j, ¬Hits G x (t.C j) → t.z x j = 0 → Apart G (t.C j) A) :
    ∃ L ⊆ H, L.card = (t.exclusive x y).card ∧ Stable G L ∧ Apart G L A ∧
      ∀ v ∈ L, G.Adj v y ∧ ¬G.Adj v x := by
  let P := fun v => v ∉ A ∧ (∀ z ∈ A, ¬G.Adj v z) ∧ G.Adj v y ∧ ¬G.Adj v x
  have pick : ∀ j ∈ t.exclusive x y, ∃ v ∈ t.C j, P v := by
    intro j hj
    obtain ⟨hy,hx,hz⟩ := (mem_filter.mp hj).2
    have hn := mt Budget.mem_tags.mpr hx
    have h := hA j hn hz
    obtain ⟨v,hv,e⟩ := Budget.mem_tags.mp hy
    exact ⟨v,hv,Finset.disjoint_left.mp h.1 hv,h.2 v hv,e.symm,
      fun e' => hn ⟨v,hv,e'.symm⟩⟩
  obtain ⟨L,hl,he,hstab,hp⟩ := t.representatives _ P pick
  exact ⟨L,hl,he,hstab,⟨Finset.disjoint_left.mpr (fun _ hv => (hp _ hv).1),
    fun _ hv => (hp _ hv).2.1⟩,fun _ hv => (hp _ hv).2.2⟩

private theorem add_private (hB : Sprout G B) (hy : y ∈ B)
    (hd : Disjoint B L) (hi : Stable G L) (he : ∀ v ∈ L, G.Adj v y)
    (hu : ∀ v ∈ L, ∀ z ∈ B, G.Adj v z → z = y) : Sprout G (B ∪ L) := by
  apply add_leaves hB L hd hi
  intro v hv
  exact ⟨y,⟨hy,he v hv⟩,fun z hz => hu v hv z hz.1 hz.2⟩

private theorem private_capacity (hyH : y ∉ H) (ha : A ⊆ H) (hl : L ⊆ H) (hi : Stable G L)
    (hap : Apart G L A) (he : ∀ v ∈ L, G.Adj v y) :
    capacity G y A + L.card ≤ capacity G y H := by
  obtain ⟨U,hu,hU,heq⟩ := capacity_witness G y A
  have hd := hap.1.symm.mono_left hu
  have hy : y ∉ L := fun h => hyH (hl h)
  have hnew := add_private hU (mem_insert_self ..)
    (disjoint_insert_left.mpr ⟨hy,hd⟩) hi he (fun v hv z hz e =>
      (mem_insert.mp hz).resolve_right (fun h => hap.2 v hv z (hu h) e))
  rw [insert_union] at hnew
  rw [← heq,← card_union_of_disjoint hd]
  exact capacity_ge (union_subset (hu.trans ha) hl) hnew

variable [Fintype V]

private theorem paired_gap (t : Ticket G k S H b) (hxS : x ∈ S) (hyH : y ∉ H) :
    Extendible G H x y
      (t.form.gap (x,false) (y,false) + t.form.gap (x,true) (y,false) - capacity G y H) := by
  intro B hB hx hy hd hc
  obtain ⟨A,ha,hA,hsize,hmiss⟩ := t.tree x hxS
  obtain ⟨L,hl,heq,hstab,hap,he⟩ := t.private_leaves x y hmiss
  obtain ⟨T,ht,hT,hdis⟩ := row_distance_extension hB hx hy
    (hd.mono_left ha) (fun v hv => hc v (ha hv))
  have hsep := hap.1.symm.mono_left ht
  have hly : ∀ v ∈ L, G.Adj v y := fun v hv => (he v hv).1
  have hnew := add_private hT (mem_union_left _ hy)
    (disjoint_union_left.mpr ⟨hd.symm.mono_right hl,hsep⟩) hstab hly (by
      intro v hv z hz e
      rcases mem_union.mp hz with hz | hz
      · exact (hc v (hl hv) z hz e).resolve_left (fun h => (he v hv).2 (h ▸ e))
      exact (hap.2 v hv z (ht hz) e).elim)
  rw [union_assoc] at hnew
  refine ⟨T ∪ L,union_subset (ht.trans ha) hl,hnew,?_⟩
  rw [card_union_of_disjoint hsep]
  have := private_capacity hyH ha hl hstab hap hly
  have := capacity_ge (Subset.rfl : A ⊆ A) hA
  have := t.pair_cost x y
  unfold Nat.dist at hdis
  omega

theorem sound (t : Ticket G k S H b) (hs : Disjoint S H) : Sound G S H t.form := by
  refine ⟨t.sub,fun x hx i => t.zero x hx i,?_,
    fun x _ y _ _ => t.single_gap x y,
    fun _ hx _ hy _ => t.paired_gap hx (Finset.disjoint_left.mp hs hy)⟩
  intro x hx
  obtain ⟨A,ha,hA,hsize,_⟩ := t.tree x hx
  rw [row_sum]
  exact hsize.trans (capacity_ge ha hA)

end Wow199.Bank.Ticket
