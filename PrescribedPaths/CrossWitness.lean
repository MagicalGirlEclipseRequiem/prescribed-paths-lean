import PrescribedPaths.AllTargets

/- The free end of the restricted path crosses a root. Reverse the
   path and replace only its frozen first run by a local rotation of
   the original run, keeping the same separator at position r. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross
namespace Wow199.Alpha.Road.Lock

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w z : V} {p q : ℕ → V} {n r : ℕ} {R S Y U : Finset V}

/-- Expose a neighbour of a chosen extra root without changing any
    position at or beyond the first separator. -/
private theorem expose_start (d : Lock G w p n r R S Y U)
    (h : Reach (shelter G p r) p n q)
    (early : ∀ i, i < r → q i ∈ run p r) (door : q r = p r)
    (late : ∀ i, r ≤ i → i ≤ n → q i ∉ run p r) (hz : z ∈ U) :
    ∃ a, Line G a n ∧ (∀ x, On a n x ↔ On p n x) ∧
      (∀ i, r ≤ i → a i = q i) ∧ G.Adj (a 0) z := by
  obtain ⟨x,hx,e⟩ := d.hit z hz
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  obtain ⟨dv,fv,runs⟩ := d.road.local_order d.first hv
  have line := (arm_reach h).line d.road.path.toLine
  let a := fun i => if i < r then v i else q i
  have tailEq (i : ℕ) (hi : r ≤ i) : a i = q i := ite_eq_right (Nat.not_lt.mpr hi)
  have headEq (i : ℕ) (hi : i ≤ r) : a i = v i := by
    rcases hi.eq_or_lt with rfl | lt
    · rw [tailEq _ le_rfl,door,hv.last]
    exact ite_eq_left lt
  have initial (i : ℕ) (hi : i ≤ n) : a i ∈ run p r ↔ i < r := by
    constructor
    · intro hm
      by_contra hn
      rw [tailEq i (le_of_not_gt hn)] at hm
      exact late i (le_of_not_gt hn) hi hm
    intro lt
    rw [headEq i lt.le,← runs]
    exact fv.mem lt
  refine ⟨a,?_,?_,tailEq,?_⟩
  · constructor
    · intro i j hi hj eq
      have side : i < r ↔ j < r := by rw [← initial i hi,← initial j hj,eq]
      by_cases lt : i < r
      · rw [headEq i lt.le,headEq j (side.mp lt).le] at eq
        exact dv.path.inj hi hj eq
      rw [tailEq i (le_of_not_gt lt),tailEq j (le_of_not_gt (mt side.mpr lt))] at eq
      exact line.inj hi hj eq
    intro i hi
    by_cases lt : i < r
    · rw [headEq i lt.le,headEq (i+1) lt]
      exact dv.path.adj i hi
    rw [tailEq i (le_of_not_gt lt),tailEq (i+1) (by omega)]
    exact line.adj i hi
  · intro y
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases lt : i < r
      · exact block_on (by have := d.first.le; omega) ((initial i hi).mpr lt)
      rw [tailEq i (le_of_not_gt lt)]
      exact h.same.mp ⟨i,hi,rfl⟩
    intro hy
    by_cases inside : y ∈ run p r
    · rw [← runs] at inside
      obtain ⟨i,lt,eq⟩ := fv.index inside
      exact ⟨i,lt.le.trans fv.le,(headEq i lt.le).trans eq⟩
    obtain ⟨i,hi,eq⟩ := h.same.mpr hy
    have ri : r ≤ i := le_of_not_gt fun lt => inside (eq ▸ early i lt)
    exact ⟨i,hi,(tailEq i ri).trans eq⟩
  rw [headEq 0 (Nat.zero_le _)]
  exact e.symm

/-- Both end contacts now occur on a single line in the original graph.
    If the root after the right contact is new, use that very root for
    the left contact. Otherwise any extra root suffices. -/
theorem both (d : Lock G w p n r R S Y U) (ne : U.Nonempty)
    (cross : ∃ q, Reach (shelter G p r) p n q ∧ Crossing (shelter G p r) q n (S ∪ U)) :
    ∃ q t y s, Line G q n ∧ (∀ v, On q n v ↔ On p n v) ∧
      r < t ∧ t ≤ n ∧ q t ∉ S ∧ q r ∈ S ∧ G.Adj (q 0) (q t) ∧
      r < y ∧ y < s ∧ s ≤ n ∧ q y ∉ insert (q t) S ∧
      q s ∈ insert (q t) S ∧ G.Adj (q n) (q y) := by
  obtain ⟨q,i,j,a⟩ := d.select_strike cross
  have out : q 0 ∉ run p r := fun hx => (mem_sdiff.mp a.start).2 (mem_union_left _ hx)
  obtain ⟨early,door,late⟩ := (d.road.arm_shape d.first a.reach).resolve_left
    (fun front => out (front.1 0 d.first.pos))
  let b := rev q n
  have reach : Reach (shelter G p r) p n b := a.reach.flip
  have br : b r ∈ S := by
    rw [show b r = p r from door]
    exact d.first.sep
  have hs : b (n-i) ∈ S ∪ U := by
    change q (n-(n-i)) ∈ S ∪ U
    rw [Nat.sub_sub_self a.first.le]
    exact a.first.sep
  have hy : b (n-j) ∉ S ∪ U := by
    change q (n-(n-j)) ∉ S ∪ U
    rw [Nat.sub_sub_self a.le]
    exact a.outside
  have edge : G.Adj (b n) (b (n-j)) := by
    change G.Adj (q (n-n)) (q (n-(n-j)))
    rw [Nat.sub_self,Nat.sub_sub_self a.le]
    exact a.edge.1
  have before := a.before
  have later := a.later
  have ry : r < n-j := by omega
  have ys : n-j < n-i := by omega
  have dis := d.extra.disjoint d.road
  have pick : ∃ t, r < t ∧ t ≤ n ∧ b t ∈ U ∧ b (n-i) ∈ insert (b t) S := by
    rcases mem_union.mp hs with old | added
    · obtain ⟨z,hz⟩ := ne
      obtain ⟨t,tn,eq⟩ := reach.same.mpr (d.extra.onPath z hz)
      have ut : b t ∈ U := by rwa [eq]
      have rt : r < t := by
        by_contra! le
        rcases le.eq_or_lt with he | lt
        · subst t
          exact Finset.disjoint_left.mp dis br ut
        exact (mem_sdiff.mp (d.extra.sub ut)).2 (early t lt)
      exact ⟨t,rt,tn,ut,mem_insert_of_mem old⟩
    exact ⟨n-i,ry.trans ys,Nat.sub_le _ _,added,mem_insert_self ..⟩
  obtain ⟨t,rt,tn,ut,root⟩ := pick
  have miss : b (n-j) ∉ insert (b t) S := by
    intro m
    apply hy
    rcases mem_insert.mp m with eq | old
    · rw [eq]
      exact mem_union_right _ ut
    exact mem_union_left _ old
  obtain ⟨v,line,same,fixed,hit⟩ := d.expose_start reach early door late ut
  refine ⟨v,t,n-j,n-i,line,same,rt,tn,?_,?_,?_,ry,ys,Nat.sub_le _ _,?_,?_,?_⟩
  · rw [fixed t rt.le]
    exact Finset.disjoint_right.mp dis ut
  · rwa [fixed r le_rfl]
  · rwa [fixed t rt.le]
  · rwa [fixed (n-j) ry.le,fixed t rt.le]
  · rwa [fixed (n-i) (ry.trans ys).le,fixed t rt.le]
  rwa [fixed n d.first.le,fixed (n-j) ry.le]

end Wow199.Alpha.Road.Lock
