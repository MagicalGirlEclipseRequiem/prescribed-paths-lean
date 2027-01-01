import PrescribedPaths.RaiseHeavy
import PrescribedPaths.RaiseTotal

/- Allow one exceptional component. Its credited sheet can fall short
   by twice k. A full tree in the component supplies the extra slack
   needed in the summed inequalities, and excludes a second exception. -/

open SimpleGraph Finset
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {T H S R Y I : Finset V}
    {k b : ℕ} {p : Finset V → Sheet V}

structure Short (S : Finset V) (k b : ℕ) (a : Sheet V) : Prop where
  credit : b ≤ a.credit
  limit : a.more.card ≤ a.credit
  score : ∀ E, a.more ⊆ E → E ⊆ S →
    (2*k-1)*k*b + k*a.credit ≤ 2*(k-1)*a.total S E + 2*a.top k S E + 2*k

def Rescue (G : SimpleGraph V) (k : ℕ) (S I T : Finset V) : Prop :=
  LargeTree G k T ∧ ∃ a, Sound G S T a ∧ Short S k (I ∩ T).card a

variable [Fintype V]

theorem no_short_family (d : Sides G R S Y I) (hk : 4 ≤ k) (hw : k ≤ S.card)
    (ht : TreeBound G k) (t : Tall G k S Y I T) (hL : LargeTree G k T)
    (ha : ∀ J ∈ pieces G Y, Sound G S J (p J))
    (hex : Short S k (I ∩ T).card (p T))
    (hs : ∀ J ∈ pieces G Y, J ≠ T → Scored S k (I ∩ J).card (p J)) : False := by
  let F := pieces G Y
  let E := F.biUnion (fun J => (p J).more)
  have hm : T ∈ F := mem_pieces.mpr t.part
  have he : E ⊆ S := by
    intro x hx
    obtain ⟨J,hJ,hx⟩ := mem_biUnion.mp hx
    exact (ha _ hJ).more hx
  have hE : E.card ≤ ∑ J ∈ F, (p J).credit := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro J hJ
    by_cases h : J = T
    · subst J
      exact hex.limit
    exact (hs J hJ h).limit
  have extra : ∀ J ∈ F, (p J).more ⊆ E :=
    fun J hJ v hv => mem_biUnion.mpr ⟨J,hJ,hv⟩
  have hsum : (I ∩ T).card ≤ ∑ J ∈ F, (p J).credit :=
    hex.credit.trans (single_le_sum (f := fun J => (p J).credit)
      (fun _ _ => Nat.zero_le _) hm)
  have load : (∑ J ∈ F, (p J).total S E) ≤ ∑ J ∈ F, loadAt G S J :=
    sum_le_sum fun _ h => (ha _ h).total_bound he
  have room := (hL.slack d hk ht t.toNarrow).imp
    (fun h => (Nat.add_le_add_right load 2).trans h)
    (fun h => h.trans_le (Nat.mul_le_mul_left 2 hsum))
  have score : ∀ J ∈ F,
      (2*k-1)*k*(I ∩ J).card + k*(p J).credit ≤
        2*(k-1)*(p J).total S E + 2*(p J).top k S E + if J = T then 2*k else 0 := by
    intro J hJ
    by_cases h : J = T
    · subst J
      rw [ite_eq_left rfl]
      exact hex.score E (extra _ hm) he
    rw [ite_eq_right h,add_zero]
    exact (hs J hJ h).score E (extra _ hJ) he
  have hscore := sum_le_sum score
  have count : (∑ J ∈ F, (I ∩ J).card) = S.card + 1 :=
    (count_pieces d.inner).trans d.size
  simp only [sum_add_distrib, ← mul_sum, count, sum_ite_eq', ite_eq_left hm] at hscore
  exact no_loss_scores (p := p) hk hw he hE (t.four.trans hsum) room hscore
    (load.trans (d.total ht)) (sound_spread d (by omega) hw ht ha he extra)

/-- Either there is a component already immune to the relaxed score,
    or the old selection would be its unique possible exception.
    In the latter case all other components can be scored without loss. -/
theorem select_short (d : Sides G R S Y I) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (hw : k ≤ S.card)
    (tall : ∀ T, Narrow G k S Y I T → Tall G k S Y I T) :
    ∃ T, Narrow G k S Y I T ∧ Rigid G k S I T ∧ ¬Rescue G k S I T := by
  classical
  by_contra fail
  have need : ∀ J, Narrow G k S Y I J → Rigid G k S I J → Rescue G k S I J :=
    fun J h r => by_contra fun no => fail ⟨J,h,r,no⟩
  obtain ⟨T,t,r⟩ := select d (by omega) hs ht hw
  obtain ⟨big,a,ha,hshort⟩ := need T t r
  have step : ∀ J : Finset V, ∃ p : Sheet V,
      J ∈ pieces G Y → Sound G S J p ∧
        (J = T → Short S k (I ∩ T).card p) ∧
        (J ≠ T → Scored S k (I ∩ J).card p) := by
    intro J
    by_cases eq : J = T
    · subst J
      exact ⟨a,fun _ => ⟨ha,fun _ => hshort,fun h => (h rfl).elim⟩⟩
    by_cases h : Narrow G k S Y I J
    · have nr : ¬Rigid G k S I J := fun rig =>
        eq ((need J h rig).1.unique big d hk hs ht h.part t.part)
      unfold Rigid at nr
      obtain ⟨p,hp,sc,_⟩ := not_not.mp nr
      exact ⟨p,fun _ => ⟨hp,fun e => (eq e).elim,fun _ => sc⟩⟩
    refine ⟨ordinary G J,fun hJ => ⟨ordinary_sound ..,fun e => (eq e).elim,
      fun _ => ordinary_scored hw ?_⟩⟩
    exact le_of_not_gt fun bad => h (strict_piece d (by omega) hs (mem_pieces.mp hJ) bad)
  choose p good using step
  exact no_short_family (p := p) d hk hw ht (tall T t) big
    (fun _ h => (good _ h).1) ((good T (mem_pieces.mpr t.part)).2.1 rfl)
    (fun _ h => (good _ h).2.2)

end Wow199.Bank
