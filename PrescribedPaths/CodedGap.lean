import PrescribedPaths.AllTargets

/- A reachable ordering can reverse a gap, but cannot attach another
   gap directly to it. This locates a marked gap by its first root. -/
open SimpleGraph Finset Wow190
namespace Wow199
open Alpha

variable {V : Type} [Fintype V] {F : SimpleGraph V} {p q : ℕ → V}
    {n a z t : ℕ} {b : ℕ × ℕ} {w : V} {T : Finset V}

/-- A predicate constant along consecutive non-endpoints remains so
    after any sequence of turns. Each new joining edge uses an endpoint. -/
theorem Reach.end_band (h : Reach F p n q) {P : V → Prop}
    (orig : Band p n (ends F p n) P) : Band q n (ends F p n) P := by
  induction h with
  | base => exact orig
  | flip _ ih => exact ih.flip
  | @rotate r hr i _ _ ih =>
    intro j hj
    simp only [turn]
    split_ifs
    · rw [show i-1-j = i-1-(j+1)+1 by omega]
      exact fun x y => (ih _ (by omega) y x).symm
    · rw [show i-1-j = 0 by omega]
      exact fun x _ => (x hr.first).elim
    · omega
    exact ih j hj

variable [DecidableEq V]

/-- A gap viewed in another reachable order is still preceded by a
    reachable endpoint. Otherwise the preceding vertex would already
    belong to the same original gap. -/
theorem GapView.prev_end (view : GapView p q n (ends F p n) b a z)
    (g : Gap p n (ends F p n) b) (h : Reach F p n q) (hp : MaxLine F w p n) :
    q (a-1) ∈ ends F p n := by
  have band : Band p n (ends F p n) (fun v => v ∈ block p b.1 b.2) := by
    intro i hi left right
    change p i ∈ block p b.1 b.2 ↔ p (i+1) ∈ block p b.1 b.2
    rw [hp.block_iff g.lt.le hi.le,hp.block_iff g.lt.le hi]
    have lo : i ≠ b.1-1 := fun eq => left (eq.symm ▸ g.prev)
    have up : i+1 ≠ b.2+1 := fun eq => right (eq.symm ▸ g.next)
    omega
  have pos : 0 < a := Nat.pos_of_ne_zero (by
    rintro rfl
    exact view.off _ le_rfl view.ord h.first)
  have an := view.ord.trans view.le
  have head : q a ∈ block p b.1 b.2 := by
    rcases view.endpoints with e | e
    · rw [e.1]
      exact block_mem le_rfl g.ord
    rw [e.1]
    exact block_mem g.ord le_rfl
  by_contra no
  have link := h.end_band band (a-1) (by omega) no
  rw [show a-1+1 = a by omega] at link
  obtain ⟨i,hi,eq⟩ := mem_image.mp ((link (view.off _ le_rfl view.ord)).mpr head)
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  obtain ⟨j,aj,jz,he⟩ := view.covers lo up
  have same := (h.line hp.toLine).inj (jz.trans view.le) (by omega) (he.trans eq)
  omega

namespace Alpha.Idle
variable [DecidableRel F.Adj]

/-- Choose the original gap containing the first root of q. Its leading
    contact has the initial tag of q, and every view begins by time t. -/
theorem first_gap (d : Idle F w p n T) (h : Reach F p n q)
    (pos : 0 < t) (ht : t ≤ n) (hs : q t ∈ T) (off : ∀ i, i < t → q i ∉ T) :
    ∃ b ∈ rootGaps p n (ends F p n) T,
      runTag p n T (q 0) ∈ marks F p (ends F p n) (runTag p n T) b ∧
      ∀ a z, GapView p q n (ends F p n) b a z → a ≤ t := by
  have home : Reach F p n p := .base
  have line := h.line d.path.toLine
  obtain ⟨i,hi,he⟩ := d.onPath _ hs
  have root : p i ∈ T := he.symm ▸ hs
  obtain ⟨b,hb,lo,up⟩ := index_gap home.first home.last hi (fun e => d.end_out e root)
  have g := mem_gaps.mp hb
  have early (a z : ℕ) (view : GapView p q n (ends F p n) b a z) : a ≤ t := by
    obtain ⟨j,aj,jz,eq⟩ := view.covers lo up
    exact aj.trans (line.inj (jz.trans view.le) ht (eq.trans he)).le
  refine ⟨b,mem_rootGaps.mpr ⟨g,i,lo,up,root⟩,?_,early⟩
  obtain ⟨a,z,view⟩ := g.orientation h
  have prev := view.prev_end g h d.path
  have ap : 0 < a := Nat.pos_of_ne_zero (by
    rintro rfl
    exact view.off _ le_rfl view.ord h.first)
  have low : a-1 < t :=
    lt_of_le_of_lt (Nat.sub_le_sub_right (early a z view) 1) (Nat.sub_lt pos (by omega))
  have edge := line.adj (a-1) (low.trans_le ht)
  rw [show a-1+1 = a by omega] at edge
  refine mem_marks.mpr ⟨_,⟨prev,d.own_tag h ht off low⟩,?_⟩
  rcases view.endpoints with e | e
  · exact .inl (by rw [← e.1]; exact edge)
  exact .inr (by rw [← e.1]; exact edge)

end Alpha.Idle
end Wow199
