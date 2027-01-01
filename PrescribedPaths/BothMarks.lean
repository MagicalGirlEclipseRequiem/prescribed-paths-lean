import PrescribedPaths.RightCut
import PrescribedPaths.RightLast
import PrescribedPaths.RightGap
import PrescribedPaths.CrossWitness

/- Required points between cuts promoted at opposite ends.  The earlier
   right chord is chosen over all prefixes still containing the required
   points. This permits deletion of an unmarked terminal subpath. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Road
namespace Wow199.MarkedOrder
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {n m r s t y i j a b : ℕ} {p : ℕ → V} {R S M T : Finset V}

theorem truncate (d : MarkedOrder G p n R S M)
    (mn : m ≤ n) (cover : ∀ v ∈ S ∪ M, On p m v) :
    MarkedOrder G p m R S M :=
  ⟨ShortHead.line_part d.line mn,cover,fun v h ⟨i,hi,e⟩ =>
     d.avoid v h ⟨i,hi.trans mn,e⟩,d.forbid⟩

/-- In an initial segment covering the marked set, the first possible target for the right chord
    cannot be moved farther to the left by a free terminal cut. -/
theorem opposite_core (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (non : p t ∉ S) (sr : p r ∈ S)
    (edge : G.Adj (p 0) (p t))
    (ry : r < y) (ys : y < s) (sn : s ≤ n)
    (ynot : p y ∉ insert (p t) S) (ss : p s ∈ insert (p t) S)
    (back : G.Adj (p n) (p y))
    (miny : ∀ a b, r < a → a < s → p a ∉ insert (p t) S → G.Adj (p b) (p a) →
      b ≤ n → t ≤ b → s ≤ b → (∀ v ∈ S ∪ M, On p b v) → y ≤ a) :
    ∃ J ⊆ M, Stable G J ∧ S.card+3 ≤ J.card := by
  have yn := ys.le.trans sn
  let T := insert (p y) (insert (p t) S)
  have all : ∀ v ∈ T, On p n v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨_,yn,rfl⟩
    rcases mem_insert.mp h with rfl | h
    · exact ⟨_,tn,rfl⟩
    exact d.pass _ (mem_union_left _ h)
  have fst : ∀ i, i ≤ n → p i ∈ T → ∃ a, a < i ∧ p a ∈ S ∪ M := by
    intro i hi h
    rcases mem_insert.mp h with eq | old
    · rw [d.line.inj hi yn eq]
      exact ⟨r,ry,mem_union_left _ sr⟩
    exact d.earlier rt tn sr hi old
  have aft : ∀ i, i ≤ n → p i ∈ T → ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ M := by
    intro i hi h
    rcases mem_insert.mp h with eq | old
    · rw [d.line.inj hi yn eq]
      obtain ⟨a,sa,an,h⟩ := d.later rt tn sr edge sn ss
      exact ⟨a,ys.trans sa,an,h⟩
    exact d.later rt tn sr edge hi old
  have cnt := count_clean_slots d.line all fst
    (fun _ _ ij le hi hj => d.between_both rt tn sr edge ry ys sn ss back ij le hi hj)
    aft ((subset_insert (p t) S).trans (subset_insert _ _)) (insert_nonempty ..)
  have away : ∀ {a b i j : ℕ}, a < i → i < b → b < j → j ≤ n+1 →
      p i ∈ T → (j ≤ n → p j ∈ T) → p a ∉ T →
      (∀ z, a < z → z < i → p z ∉ S ∪ M) →
      (∀ z, b < z → z < j → p z ∉ S ∪ M) → ¬G.Adj (p a) (p b) := by
    intro a b i j ai ib bj jn hi hj out free tail
    have ineq : i ≤ n := by omega
    by_cases ey : i = y
    · subst i
      by_cases le : j ≤ n
      · have last := (mem_insert.mp (hj le)).resolve_left
          (line_ne d.line le yn (ib.trans bj).ne.symm)
        exact d.right_first rt tn sr edge ry back ai ib bj le last free tail
      intro e
      have ra : r < a := by
        rcases lt_trichotomy r a with h | eq | h
        · exact h
        · exact (out (mem_insert_of_mem (mem_insert_of_mem (eq ▸ sr)))).elim
        exact (free _ h ry (mem_union_left _ sr)).elim
      have keep : ∀ v ∈ S ∪ M, On p b v := by
        intro v h
        obtain ⟨i,hn,rfl⟩ := d.pass _ h
        exact ⟨_,le_of_not_gt (fun z => tail i z (by omega) h),rfl⟩
      have root (z : ℕ) (hz : z ≤ n) (ht : p z ∈ insert (p t) S) : z ≤ b := by
        obtain ⟨l,lt,ln,m⟩ := d.later rt tn sr edge hz ht
        exact lt.le.trans (le_of_not_gt fun g => tail l g (by omega) m)
      exact ai.not_ge (miny a b ra (ai.trans ys) (fun h => out (mem_insert_of_mem h))
        e.symm (by omega) (root t tn (mem_insert_self ..)) (root s sn ss) keep)
    have old := (mem_insert.mp hi).resolve_left (line_ne d.line ineq yn ey)
    by_cases jy : j = y
    · subst j
      exact d.right_second rt tn sr edge ys sn ss back ai ib bj old free tail
    exact d.last_pair rt tn sr edge ai ib bj jn old
      (fun h => (mem_insert.mp (hj h)).resolve_left (line_ne d.line h yn jy)) free tail
  obtain ⟨A,sub,st,sz⟩ := cnt away
  unfold T at sz
  rw [card_insert_of_notMem ynot,card_insert_of_notMem non] at sz
  exact ⟨A,sub.trans sdiff_subset,st,sz⟩

theorem opposite (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (non : p t ∉ S) (sr : p r ∈ S)
    (edge : G.Adj (p 0) (p t))
    (ry : r < y) (ys : y < s) (sn : s ≤ n)
    (ynot : p y ∉ insert (p t) S) (ss : p s ∈ insert (p t) S)
    (back : G.Adj (p n) (p y)) :
    ∃ J ⊆ M, Stable G J ∧ S.card+3 ≤ J.card := by
  classical
  let P := fun a => ∃ b, r < a ∧ a < s ∧ p a ∉ insert (p t) S ∧ G.Adj (p b) (p a) ∧
    b ≤ n ∧ t ≤ b ∧ s ≤ b ∧ ∀ v ∈ S ∪ M, On p b v
  have ne : ∃ a, P a := ⟨y,n,ry,ys,ynot,back,le_rfl,tn,sn,d.pass⟩
  obtain ⟨l,rl,ls,out,ed,ln,tl,sl,cover⟩ := Nat.find_spec ne
  refine (d.truncate ln cover).opposite_core rt tl non sr edge rl ls sl out ss ed ?_
  intro a b ra as' na ba bl tb sb pass
  exact Nat.find_min' ne ⟨b,ra,as',na,ba,bl.trans ln,tb,sb,pass⟩

end Wow199.MarkedOrder
