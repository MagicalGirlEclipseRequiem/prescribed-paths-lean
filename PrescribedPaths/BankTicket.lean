import PrescribedPaths.BankBranch
import PrescribedPaths.BankAssign
import PrescribedPaths.BankProject

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S R Y I B E : Finset V}
    {x y : V} {k b : ℕ}

open Budget

/-- Assign the unused edge slots to the discarded points. Only the
    numbers of slots and points are needed; the tree already avoids
    every class absent from the original interval. -/
theorem ticket_of_ledger_with (l : Ledger G H S b) (hq : Quota G k S H) (hs : Disjoint S H) :
    ∃ t : Ticket G k S H b, t.E ⊆ univ.image (fun i => l.f i 0) := by
  classical
  obtain ⟨v,hv,hle,hq'⟩ := Account.distribute l hq
  let e := fun i => l.f i 0
  let A := Account.active l
  let E := A.image e
  let z (x : V) (j : Fin b) := ∑ i ∈ A, if e i = x then v i j else 0
  have zero : ∀ x ∉ E, ∀ j, z x j = 0 := by
    intro x hx j
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (fun he => hx (mem_image.mpr ⟨i,hi,he⟩))
  have at_e (i : Fin b) (hi : i ∈ A) (j : Fin b) : z (e i) j = v i j := by
    have eq : ∀ c, e c = e i ↔ c = i := fun _ => l.inj.eq_iff
    simp [z,eq,hi]
  refine ⟨⟨l.C,z,E,l.classes,?_,?_,zero,?_,?_⟩,image_subset_image (subset_univ A)⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact l.real i (mem_filter.mp hi).2
  · exact card_image_le.trans (by simpa using card_le_univ A)
  · intro j
    rw [show E = A.image e from rfl,sum_image (show Function.Injective e from l.inj).injOn,
      sum_congr (s₁ := A) rfl (fun i hi => at_e i hi j)]
    exact hq' j
  intro x hx
  by_cases he : x ∈ E
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨U,hu,hspr,hsize,hmiss⟩ := (l.strips i).branch l.classes
    refine ⟨U,hu,hspr,?_,?_⟩
    · simp_rw [at_e i hi]
      rw [Nat.add_assoc] at hsize
      exact (Nat.add_le_add_left (hle i) _).trans hsize
    intro j hn hz
    rw [at_e i hi] at hz
    apply hmiss
    intro a ha hit
    by_cases h : a = 0
    · subst a
      exact hn hit
    have pos : 0 < Account.visits l i j :=
      card_pos.mpr ⟨a,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h,ha⟩,mem_tags.mpr hit⟩⟩
    exact hz.not_gt (pos.trans_le (hv i j))
  obtain ⟨U,hu,ht,hd,hmiss⟩ := l.classes.plain (Finset.disjoint_left.mp hs hx)
  exact ⟨U,hu,ht,by simpa only [zero x he,sum_const_zero,Nat.add_zero] using hd,
    fun j hn _ => hmiss j hn⟩

theorem ticket_of_ledger (l : Ledger G H S b) (hq : Quota G k S H) (hs : Disjoint S H) :
    Nonempty (Ticket G k S H b) := by
  obtain ⟨t,_⟩ := ticket_of_ledger_with l hq hs
  exact ⟨t⟩

theorem ticket_of_tight [Fintype V] {p : ℕ → V} {n : ℕ} {w u : V} {T : Finset V}
    (d : Configuration G p n k u R S Y I H) (hp : Long G w p n) (hn : 0 < n)
    (hs : CutBound G k) (t : Piece G Y T) (hb : 2 ≤ (I ∩ T).card)
    (h : ¬Surplus G I T) : Nonempty (Ticket G k S T (I ∩ T).card) := by
  obtain ⟨r⟩ := d.ordered_of_tight hp hn t hb
    (fun J hJ hi => le_of_not_gt fun hl => h ⟨J,hJ,hi,hl⟩)
  obtain ⟨l⟩ := r.ledger
  have dis : Disjoint (S.image some) (T.image some) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    exact Finset.disjoint_left.mp d.left (t.sub hy) (Option.some.inj e ▸ hx)
  obtain ⟨tick⟩ := ticket_of_ledger l (lift_quota d.toSides t hs) dis
  exact project_ticket tick

end Wow199.Bank
