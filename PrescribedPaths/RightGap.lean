import PrescribedPaths.AllTargets

/- A second promoted cut is obtained from a chord at the last vertex.
   Between two selected cuts a required vertex must still remain. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Road
namespace Wow199.MarkedOrder

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
    {R S M : Finset V} {i j n r s t y : ℕ}

/-- Split a nonempty interval just before an interior or final position. -/
theorem blocks_at_cut {a b c : ℕ} (ab : a < b) (bc : b ≤ c) :
    block p a (b-1) ∪ block p b c = block p a c := by
  ext v
  constructor
  · intro hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨q,hq,rfl⟩ := mem_image.mp h <;>
      obtain ⟨lo,up⟩ := mem_Icc.mp hq <;> exact block_mem (by omega) (by omega)
  intro hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨lo,up⟩ := mem_Icc.mp hq
  rcases lt_or_ge q b with h | h
  · exact mem_union_left _ (block_mem lo (by omega))
  exact mem_union_right _ (block_mem h up)

/-- Open the suffix circuit just before s, starting at s itself. -/
theorem suffix_arc (l : Line G p n) (ys : y < s) (sn : s ≤ n)
    (back : G.Adj (p n) (p y)) : Six.Route G (block p y n) (p s) (p (s-1)) := by
  have left := block_route l (show y ≤ s-1 by omega) (by omega)
  have path := (block_route l sn le_rfl).join left
    (dis l (show s-1 < s by omega) (by omega) le_rfl).symm back
  rw [union_comm,blocks_at_cut ys sn] at path
  exact path

/-- Join two disjoint intervals at the universal vertex, leaving
    their two prescribed roots as the endpoints of the resulting path. -/
theorem pair_windows (d : MarkedOrder G p n R S M) {x u v w : V}
    (ij : i < j) (jn : j ≤ n) (cover : S ∪ M ⊆ block p 0 i ∪ block p j n)
    (first : Six.Route G (block p 0 i) x u) (xs : x ∈ S)
    (last : Six.Route G (block p j n) v w) (vs : v ∈ S) : False := by
  have cap := (through first).after (u := none) (by simp) (by trivial)
  have sep : Disjoint (block p 0 i) (block p j n) := dis d.line ij (ij.le.trans jn) le_rfl
  have both := cap.join (through last.back)
    (disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr sep⟩)
    (by trivial)
  rw [insert_union,← image_union] at both
  refine d.forbid _ (insert_subset_insert none (image_subset_image cover)) ?_
    _ (mem_insert_of_mem (mem_image_of_mem _ xs)) _
    (mem_insert_of_mem (mem_image_of_mem _ vs)) both
  refine disjoint_insert_left.mpr ⟨by simp,(disjoint_image (Option.some_injective V)).mpr ?_⟩
  exact Finset.disjoint_left.mpr fun z hz hr =>
    d.avoid _ hr ((mem_union.mp hz).elim (block_on (ij.le.trans jn)) (block_on le_rfl))

/-- If both promoted cuts bound the gap, open the remaining circuit
    at r. For r = 0 the initial segment before r is empty. -/
theorem crossed_window (l : Line G p n) (ry : r < y) (yt : y < t) (tn : t ≤ n)
    (edge : G.Adj (p 0) (p t)) (back : G.Adj (p n) (p y)) :
    ∃ z, Six.Route G (block p 0 y ∪ block p t n) (p r) z := by
  have yn := yt.le.trans tn
  have core := (block_route l ry.le yn).join (block_route l tn le_rfl).back
    (dis l yt yn le_rfl) back.symm
  by_cases zero : r = 0
  · subst r
    exact ⟨_,core⟩
  have start := block_route l (Nat.zero_le (r-1)) (by omega)
  have path := core.join start (disjoint_union_left.mpr
    ⟨(dis l (by omega : r-1 < r) (by omega) yn).symm,
      (dis l (by omega : r-1 < t) (by omega) le_rfl).symm⟩) edge.symm
  rw [union_comm,← union_assoc,blocks_at_cut (show 0 < r by omega) ry.le] at path
  exact ⟨_,path⟩

/-- Consecutive selected roots, including the two promoted positions,
    enclose at least one vertex that must be retained. -/
theorem between_both (d : MarkedOrder G p n R S M)
    (rt : r < t) (tn : t ≤ n) (sr : p r ∈ S) (edge : G.Adj (p 0) (p t))
    (ry : r < y) (ys : y < s) (sn : s ≤ n) (ss : p s ∈ insert (p t) S)
    (back : G.Adj (p n) (p y)) (ij : i < j) (jn : j ≤ n)
    (si : p i ∈ insert (p y) (insert (p t) S))
    (sj : p j ∈ insert (p y) (insert (p t) S)) :
    ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ M := by
  have yn := ys.le.trans sn
  have ineq := ij.le.trans jn
  by_cases ordinary : i ≠ y ∧ j ≠ y
  · exact d.between rt tn sr edge ij jn
      ((mem_insert.mp si).resolve_left (line_ne d.line ineq yn ordinary.1))
      ((mem_insert.mp sj).resolve_left (line_ne d.line jn yn ordinary.2))
  by_contra no
  have cover : S ∪ M ⊆ block p 0 i ∪ block p j n := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := d.pass _ hv
    rcases le_or_gt a i with h | h
    · exact mem_union_left _ (block_mem (Nat.zero_le _) h)
    exact mem_union_right _ (block_mem (le_of_not_gt (fun lt => no ⟨a,h,lt,hv⟩)) ha)
  have gap {x z : V} (path : Six.Route G (block p 0 i ∪ block p j n) x z)
      (xs : x ∈ S) : False :=
    d.window path xs (fun _ hv => (mem_union.mp hv).elim (block_on ineq) (block_on le_rfl)) cover
  by_cases iy : i = y
  · subst i
    have root := (mem_insert.mp sj).resolve_left (line_ne d.line jn yn ij.ne.symm)
    rcases mem_insert.mp root with eq | js
    · have jt := d.line.inj jn tn eq
      subst j
      obtain ⟨z,path⟩ := crossed_window d.line ry ij tn edge back
      exact gap path sr
    have path := (block_route d.line (Nat.zero_le y) yn).join
      (block_route d.line jn le_rfl).back (dis d.line ij yn le_rfl) back.symm
    exact gap path.back js
  have jy : j = y := by_contra fun h => ordinary ⟨iy,h⟩
  subst j
  have root := (mem_insert.mp si).resolve_left (line_ne d.line ineq yn iy)
  rcases mem_insert.mp ss with eq | hs
  · have st := d.line.inj sn tn eq
    subst s
    have real := (mem_insert.mp root).resolve_left (line_ne d.line ineq tn (ij.trans ys).ne)
    have path := (block_route d.line (Nat.zero_le i) ineq).back.join
      (suffix_arc d.line ys tn back) (dis d.line ij ineq le_rfl) edge
    exact gap path real
  obtain ⟨x,hx,u,path⟩ := d.initial ineq root rt tn sr edge
  exact d.pair_windows ij yn cover path hx (suffix_arc d.line ys sn back) hs

end Wow199.MarkedOrder
