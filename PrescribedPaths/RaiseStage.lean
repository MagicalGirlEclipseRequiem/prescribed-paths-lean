import PrescribedPaths.RaiseLoom
import PrescribedPaths.RaiseMatrix
import PrescribedPaths.RaiseSound

/- Choose the component once. Any further change of separator on it
   must either leave a new independent-set surplus or incur at least
   two units of excess over the cost of its extra columns. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {w u x : V} {n k : ℕ} {H R S Y I T U : Finset V}

theorem inside_capacity (hu : U ⊆ T) (hx : x ∈ U) :
    ∃ A ⊆ T, Sprout G A ∧ A.card = capacity G x (T \ U) + 1 := by
  obtain ⟨A,ha,hA,he⟩ := capacity_witness G x (T \ U)
  have out : x ∉ A := fun h => (mem_sdiff.mp (ha h)).2 hx
  exact ⟨insert x A,insert_subset (hu hx) (ha.trans sdiff_subset),hA,
    by rw [card_insert_of_notMem out,he]⟩

theorem inside_cost (hu : U ⊆ T) (h : ¬LargeTree G k T) :
    (∑ x ∈ U, capacity G x (T \ U)) ≤ k*U.card := by
  have per : ∀ x ∈ U, capacity G x (T \ U) ≤ k := by
    intro x hx
    obtain ⟨A,ha,hA,he⟩ := inside_capacity (G := G) hu hx
    by_contra! big
    exact h ⟨A,ha,hA,by omega⟩
  simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] using sum_le_sum per

structure Firm (G : SimpleGraph V) (k : ℕ) (S Y I T : Finset V) : Prop
    extends Joint G k S Y I T where
  noRescue : ¬Bank.Rescue G k S I T

variable [Fintype V]

theorem Configuration.firm (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) : ∃ T, Firm G k S Y I T := by
  obtain ⟨T,t,bad,no⟩ := Bank.select_short d.toSides hk hs ht d.wide
    (fun _ => d.tall hp hn hk hs)
  have z := d.tall hp hn hk hs t
  refine ⟨T,⟨z,?_,bad⟩,no⟩
  by_contra hn'
  obtain ⟨tick⟩ := Bank.ticket_of_tight d hp hn hs t.part (by have := z.four; omega) hn'
  have hd : Disjoint S T := d.left.symm.mono_right t.part.sub
  exact bad ⟨tick.form,tick.sound hd,tick.scored (by omega) d.wide,
    show 0 < (I ∩ T).card from by have := z.four; omega⟩

theorem Firm.discard (t : Firm G k S Y I T) (hk : 4 ≤ k) (hw : k ≤ S.card)
    (hd : Disjoint S T) (hu : U ⊆ T)
    (a : Bank.Ticket G k (S ∪ U) (T \ U) ((I ∩ T).card + U.card))
    (he : (a.E \ U).card ≤ (I ∩ T).card) :
    k*U.card + 2 ≤ ∑ x ∈ U, capacity G x (T \ U) := by
  have sound := Bank.reduced_sound a hd hu
  by_contra! small
  by_cases h : LargeTree G k T
  · obtain ⟨hsize,lower⟩ := Bank.reduced_bounds (a := 1) a hd hu he hk hw (by omega)
    apply t.noRescue
    refine ⟨h,_,sound,le_rfl,hsize,?_⟩
    intro E hE hs
    simpa only [Nat.mul_one] using! lower E hE hs
  obtain ⟨hsize,lower⟩ := Bank.reduced_bounds (a := 0) a hd hu he hk hw
    (by simpa only [Nat.add_zero] using inside_cost hu h)
  apply t.rigid
  refine ⟨_,sound,⟨hsize,?_⟩,show 0 < (I ∩ T).card from by have := t.four; omega⟩
  intro E hE hs
  simpa only [Nat.mul_zero,Nat.add_zero] using! lower E hE hs

theorem Firm.remaining_in {F : SimpleGraph (Option V)}
    (frame : Frame (K3.plus G) F ((T \ U).image some))
    (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (hu : U ⊆ T) (on : ∀ z ∈ U, On p n z)
    (gate : Gate F (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((T \ U).image some))
    (loss : (∑ x ∈ U, capacity G x (T \ U)) ≤ k*U.card + 1) :
    ∃ J ⊆ T \ U, Stable G J ∧ (I ∩ T).card + U.card < J.card := by
  by_contra! fail
  have hb := t.four
  obtain ⟨a,ha⟩ := d.raised_ticket_in frame hp hn hs t.part (by omega) hu on gate fail
  have hd : Disjoint S T := d.left.symm.mono_right t.part.sub
  have := t.discard hk d.wide hd hu a ha
  omega

theorem Firm.remaining (t : Firm G k S Y I T) (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hk : 4 ≤ k) (hs : CutBound G k)
    (hu : U ⊆ T) (on : ∀ z ∈ U, On p n z)
    (gate : Gate (K3.plus G) (rise p) (n+1)
      (insert none ((S ∪ U).image some)) ((T \ U).image some))
    (loss : (∑ x ∈ U, capacity G x (T \ U)) ≤ k*U.card + 1) :
    ∃ J ⊆ T \ U, Stable G J ∧ (I ∩ T).card + U.card < J.card :=
  t.remaining_in (Frame.refl ..) d hp hn hk hs hu on gate loss

end Wow199
