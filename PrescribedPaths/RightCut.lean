import PrescribedPaths.AllTargets

/- A cut reached from the right endpoint can precede an ordinary cut
   or the cut reached from the left endpoint. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Road
namespace Wow199.MarkedOrder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n r t i j a b : ℕ} {R S M : Finset V}

/-- If the later cut is the left chord target, return to the start
    and open the resulting circuit at the old separator r. -/
theorem right_first (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (edge : G.Adj (p 0) (p t))
    (ri : r < i) (back : G.Adj (p n) (p i))
    (ai : a < i) (ib : i < b) (bj : b < j) (jn : j ≤ n)
    (sj : p j ∈ insert (p t) S)
    (free : ∀ z, a < z → z < i → p z ∉ S ∪ M)
    (free' : ∀ z, b < z → z < j → p z ∉ S ∪ M) : ¬G.Adj (p a) (p b) := by
  intro e
  have bn := bj.le.trans jn
  have an := ai.le.trans (ib.le.trans bn)
  let B := block p j n ∪ block p i b
  have mid : Six.Route G B (p j) (p b) :=
    (block_route d.line jn le_rfl).join (block_route d.line ib.le bn)
      (dis d.line bj bn le_rfl).symm back
  have onB : ∀ v ∈ B, On p n v := fun _ h =>
    (mem_union.mp h).elim (block_on le_rfl) (block_on bn)
  have apart {u v : ℕ} (va : v ≤ a) : Disjoint B (block p u v) :=
    disjoint_union_left.mpr
      ⟨(dis d.line (by omega : v < j) (va.trans an) le_rfl).symm,
        (dis d.line (va.trans_lt ai) (va.trans an) bn).symm⟩
  have path : Six.Route G (B ∪ block p 0 a) (p j) (p 0) :=
    mid.join (block_route d.line (Nat.zero_le _) an).back (apart le_rfl) e.symm
  have sub : ∀ v ∈ B ∪ block p 0 a, On p n v := fun v h =>
    (mem_union.mp h).elim (onB v) (block_on an)
  have cover : S ∪ M ⊆ B ∪ block p 0 a := by
    intro v hv
    obtain ⟨z,zn,rfl⟩ := d.pass v hv
    rcases le_or_gt z a with za | az
    · exact mem_union_right _ (block_mem (Nat.zero_le _) za)
    apply mem_union_left
    rcases le_or_gt j z with jz | zj
    · exact mem_union_left _ (block_mem jz zn)
    exact mem_union_right _ (block_mem (le_of_not_gt (fun h => free z az h hv))
      (le_of_not_gt (fun h => free' z h zj hv)))
  rcases mem_insert.mp sj with hj | hj
  · by_cases zero : r = 0
    · subst r
      exact d.window path.back sr sub cover
    have ra : r ≤ a := le_of_not_gt fun h => free r h ri (mem_union_left _ sr)
    have rj : r < j := by rw [d.line.inj jn tn hj]; exact rt
    have rn := rj.le.trans jn
    have low : r-1 < r := by omega
    have start := block_route d.line (Nat.zero_le (r-1)) (low.le.trans rn)
    have core := (block_route d.line ra an).join mid.back (apart le_rfl).symm e
    have link : G.Adj (p j) (p 0) := by rw [hj]; exact edge.symm
    have both := core.join start (disjoint_union_left.mpr
      ⟨(dis d.line low (low.le.trans rn) an).symm,apart (low.le.trans ra)⟩) link
    refine d.window both sr ?_ ?_
    · intro v hv
      rcases mem_union.mp hv with h | h
      · exact (mem_union.mp h).elim (block_on an) (onB v)
      exact block_on (low.le.trans rn) h
    intro v hv
    rcases mem_union.mp (cover hv) with h | h
    · exact mem_union_left _ (mem_union_right _ h)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rcases le_or_gt r z with rz | zr
    · exact mem_union_left _ (mem_union_left _ (block_mem rz (mem_Icc.mp hz).2))
    exact mem_union_right _ (block_mem (Nat.zero_le _) (by omega))
  exact d.window path hj sub cover

end Wow199.MarkedOrder
