import PrescribedPaths.AllTargets

/- The right endpoint can promote a second cut j. Open the suffix
   through its later root s, keeping every index from j through n. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Road
namespace Wow199.MarkedOrder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
  {n r t j s a i b : ℕ} {R S M : Finset V}

/-- The last required points before an earlier cut and the new right
    cut cannot be adjacent. The suffix starts at s, which may itself
    be the point promoted from the left. -/
theorem right_second (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (edge : G.Adj (p 0) (p t))
    (js : j < s) (sn : s ≤ n) (ss : p s ∈ insert (p t) S)
    (back : G.Adj (p n) (p j))
    (ai : a < i) (ib : i < b) (bj : b < j) (si : p i ∈ insert (p t) S)
    (free : ∀ z, a < z → z < i → p z ∉ S ∪ M)
    (free' : ∀ z, b < z → z < j → p z ∉ S ∪ M) : ¬G.Adj (p a) (p b) := by
  intro e
  have glue {u v w : ℕ} (pos : 0 < v) (lo : u ≤ v) (up : v ≤ w) :
      block p u (v-1) ∪ block p v w = block p u w := by
    ext z
    constructor
    · intro h
      rcases mem_union.mp h with h | h <;> obtain ⟨l,hl,rfl⟩ := mem_image.mp h <;>
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hl <;> exact block_mem (by omega) (by omega)
    intro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hl
    rcases lt_or_ge l v with he | he
    · exact mem_union_left _ (block_mem h₁ (by omega))
    exact mem_union_right _ (block_mem he h₂)
  have tail : Six.Route G (block p j n) (p s) (p (s-1)) := by
    have endPart := block_route d.line sn le_rfl
    have startPart := block_route d.line (show j ≤ s-1 by omega) (show s-1 ≤ n by omega)
    have rotated := endPart.join startPart
      (dis d.line (by omega : s-1 < s) (by omega) le_rfl).symm back
    rwa [union_comm,glue (by omega : 0 < s) js.le sn] at rotated
  have bn : b ≤ n := by omega
  have an : a ≤ n := by omega
  have ineq : i ≤ n := by omega
  have first := block_route d.line (Nat.zero_le a) an
  have mid := block_route d.line ib.le bn
  let A := block p i b ∪ block p 0 a
  have path : Six.Route G A (p i) (p 0) :=
    mid.join first.back (dis d.line ai an bn).symm e.symm
  have disj : Disjoint A (block p j n) :=
    disjoint_union_left.mpr ⟨dis d.line bj bn le_rfl,dis d.line (by omega) an le_rfl⟩
  have sub : ∀ v ∈ A ∪ block p j n, On p n v := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_union.mp h).elim (block_on bn) (block_on an)
    exact block_on le_rfl h
  have pass : S ∪ M ⊆ A ∪ block p j n := by
    intro v h
    obtain ⟨l,hl,rfl⟩ := d.pass v h
    rcases lt_or_ge l j with lj | lj
    · refine mem_union_left _ ?_
      rcases le_or_gt l a with h₀ | h₀
      · exact mem_union_right _ (block_mem (Nat.zero_le _) h₀)
      exact mem_union_left _ (block_mem (le_of_not_gt (fun z => free _ h₀ z h))
        (le_of_not_gt (fun z => free' _ z lj h)))
    exact mem_union_right _ (block_mem lj hl)
  rcases mem_insert.mp ss with same | old
  · have eq := d.line.inj sn tn same
    subst s
    have real := (mem_insert.mp si).resolve_left (line_ne d.line ineq tn (by omega))
    exact d.window (path.join tail disj edge) real sub pass
  have finish {x y : V} (left : Six.Route G A x y) (xs : x ∈ S) : False := by
    have cap := (through left).after (u := none) (by simp) (by trivial)
    have both := cap.join (through tail.back)
      (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr disj⟩)
      (by trivial)
    rw [insert_union,← image_union] at both
    refine d.forbid _ (insert_subset_insert none (image_subset_image pass)) ?_
      _ (mem_insert_of_mem (mem_image_of_mem _ xs)) _
      (mem_insert_of_mem (mem_image_of_mem _ old)) both
    refine disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr ?_⟩
    exact Finset.disjoint_left.mpr fun v hv hr => d.avoid _ hr (sub v hv)
  rcases mem_insert.mp si with h | h
  · have eq := d.line.inj ineq tn h
    subst i
    have ra : r ≤ a := le_of_not_gt fun g => free r g rt (mem_union_left _ sr)
    by_cases pos : r = 0
    · subst r
      exact finish path.back sr
    have pre := block_route d.line ra an
    have start := block_route d.line (Nat.zero_le (r-1)) (by omega)
    have core := pre.join mid.back (dis d.line ai an bn) e
    have both := core.join start (disjoint_union_left.mpr
      ⟨(dis d.line (by omega : r-1 < r) (by omega) an).symm,
        (dis d.line (by omega : r-1 < t) (by omega) bn).symm⟩) edge.symm
    have all : block p r a ∪ block p t b ∪ block p 0 (r-1) = A := by
      unfold A
      rw [union_comm (block p r a),union_assoc,union_comm (block p r a),
        glue (Nat.pos_of_ne_zero pos) (Nat.zero_le r) ra]
    rw [all] at both
    exact finish both sr
  exact finish path h

end Wow199.MarkedOrder
