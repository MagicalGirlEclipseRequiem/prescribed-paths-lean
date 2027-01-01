import PrescribedPaths.K3.Defs
import PrescribedPaths.K3.Imported
import PrescribedPaths.K3.Factor
import PrescribedPaths.K3.Forest

/-
Adapted to version 4.36.0 from David Torcivia, conjecture-199, kappa3/lean,
commit 2f9153b34af4b06eaef4bc30156bd727307fbdb2.
Source module K3.Closure. Imports, proofs and module boundaries
have been adjusted for this version of Mathlib.

MIT License

Copyright (c) 2026 David Torcivia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
/- Rotation and factor theorems; k3hand/sec1_foundations.tex.
Original implementation, no copied proofs. -/
namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

-- One bridge from list paths to the library's final Walk statement.
omit [Fintype V] [DecidableEq V] in
theorem pathList_to_walk {q : List V} (hq : PathList G q) :
    ∃ a b, ∃ p : G.Walk a b, p.support = q ∧ p.IsPath := by
  have aux : ∀ (l : List V) (a : V), (a :: l).IsChain G.Adj →
      ∃ b, ∃ p : G.Walk a b, p.support = a :: l := by
    intro l
    induction l with
    | nil => intro a _; exact ⟨a, .nil, rfl⟩
    | cons c l ih =>
      intro a hc
      obtain ⟨b, p, hp⟩ := ih c (List.isChain_cons_cons.mp hc).2
      exact ⟨b, p.cons (List.isChain_cons_cons.mp hc).1, by simp [hp]⟩
  rcases q with _ | ⟨a, l⟩
  · exact (hq.1 rfl).elim
  · obtain ⟨b, p, hp⟩ := aux l a hq.2.2
    exact ⟨a, b, p, hp, by rw [SimpleGraph.Walk.isPath_def, hp]; exact hq.2.1⟩

theorem spanning_pathList_traceable {q : List V} (hq : PathList G q)
    (hs : ∀ v, v ∈ q) : Traceable G := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq
  exact ⟨a, b, p, hpath.isHamiltonian_of_mem (by simpa [hp] using hs)⟩

theorem cycleList_to_cycle {q : List V} (hq : CycleList G q) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ ∀ x, x ∈ p.support ↔ x ∈ q := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  refine ⟨b, p.cons hab, (p.cons_isCycle_iff hab).mpr ⟨hpath, ?_⟩, ?_⟩
  · intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  · intro x
    simp only [Walk.support_cons, hp, List.mem_cons]
    exact or_iff_right_of_imp (by rintro rfl; exact List.mem_of_mem_getLast? he.2)

theorem factor_of_cycle_partition (cs : List (List V))
    (hc : ∀ c ∈ cs, CycleList G c) (hd : cs.flatten.Nodup)
    (hspan : ∀ x, x ∈ cs.flatten) : Nonempty (TwoFactor G) := by
  classical
  have hw (i : Fin cs.length) := cycleList_to_cycle (hc cs[i] (by simp))
  choose v p hp hs using hw
  have unique (i j : Fin cs.length) {x : V} (hi : x ∈ cs[i]) (hj : x ∈ cs[j]) : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hij) hi hj
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hji) hj hi
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ i, (p i).toSubgraph.Adj x y
    symm := ⟨by rintro x y ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
    loopless := ⟨by rintro x ⟨i, h⟩; exact G.irrefl ((p i).toSubgraph.adj_sub h)⟩ }
  have hsub : H ≤ G := by
    rintro x y ⟨i, h⟩
    exact (p i).toSubgraph.adj_sub h
  have hreg : ∀ x, Nat.card {y // H.Adj x y} = 2 := by
    intro x
    obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp (hspan x)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let k : Fin cs.length := ⟨i, hi⟩
    have hxk : x ∈ (p k).support := (hs k x).mpr hx
    have heq : H.neighborSet x = (p k).toSubgraph.neighborSet x := by
      ext y
      change (∃ j, (p j).toSubgraph.Adj x y) ↔ (p k).toSubgraph.Adj x y
      constructor
      · rintro ⟨j, hj⟩
        have hxj := (hs j x).mp ((p j).mem_verts_toSubgraph.mp
          ((p j).toSubgraph.edge_vert hj))
        have hjk := unique j k hxj hx
        exact hjk ▸ hj
      · exact fun h => ⟨k, h⟩
    change (H.neighborSet x).ncard = 2
    rw [heq]
    exact (hp k).ncard_neighborSet_toSubgraph_eq_two hxk
  exact ⟨⟨H, hsub, hreg⟩⟩

theorem cycleList_path_from {q : List V} (hq : CycleList G q) {a : V} (ha : a ∈ q) :
    ∃ r : List V, PathList G r ∧ r.head? = some a ∧ r.Perm q := by
  classical
  obtain ⟨v, p, hp, hs⟩ := cycleList_to_cycle hq
  let c := p.rotate a ((hs a).mpr ha)
  have hc : c.IsCycle := hp.rotate _
  cases he : c with
  | nil => exact (by simpa [he] using hc.three_le_length : False).elim
  | @cons _ b _ e r =>
    have hr := ((r.cons_isCycle_iff e).mp (he ▸ hc)).1
    have hmem (x : V) : x ∈ r.reverse.support ↔ x ∈ q := by
      have hrot : x ∈ c.support ↔ x ∈ q := by
        exact (p.mem_support_rotate_iff _ _).trans (hs x)
      rw [he, Walk.support_cons, List.mem_cons] at hrot
      have hx : x = a → x ∈ r.support := by rintro rfl; exact r.end_mem_support
      simpa only [Walk.support_reverse, List.mem_reverse, or_iff_right_of_imp hx] using hrot
    refine ⟨r.reverse.support, ⟨r.reverse.support_ne_nil, hr.reverse.support_nodup,
      r.reverse.isChain_adj_support⟩, ?_, ?_⟩
    · simp [List.head?_eq_some_head]
    · exact (List.perm_ext_iff_of_nodup hr.reverse.support_nodup hq.2.1.2.1).mpr hmem

theorem cover_long_path [Nontrivial V] (hc : G.Connected) (C : Cover G) :
    ∃ C' : Cover G, 2 ≤ C'.path.length := by
  classical
  by_cases hl : 2 ≤ C.path.length
  · exact ⟨C, hl⟩
  have hp : ∃ v, C.path = [v] := by
    cases he : C.path with
    | nil => exact (C.path_valid.1 he).elim
    | cons v l =>
      have hlen : (v :: l).length < 2 := by rw [← he]; omega
      have : l.length = 0 := by simpa using hlen
      exact ⟨v, by simp [List.length_eq_zero_iff.mp this]⟩
  obtain ⟨v, hv⟩ := hp
  have hvS : v ∈ G.support := by rw [hc.preconnected.support_eq_univ]; trivial
  obtain ⟨a, hva⟩ := hvS
  have ha : a ∈ C.cycles.flatten := by
    have := C.spanning a
    simpa [hv, hva.ne.symm] using this
  obtain ⟨c, hcC, hac⟩ := List.mem_flatten.mp ha
  obtain ⟨r, hr, hra, hrperm⟩ := cycleList_path_from (C.cycles_valid c hcC) hac
  have hperm : ((v :: r) ++ (C.cycles.erase c).flatten).Perm
      (C.path ++ C.cycles.flatten) := by
    rw [hv]
    have hh := (hrperm.append (List.Perm.refl (C.cycles.erase c).flatten)).trans
      (by simpa using (List.perm_cons_erase hcC).flatten.symm)
    simpa using hh.cons v
  have hnd := hperm.nodup_iff.mpr C.partition
  have hpath : PathList G (v :: r) := by
    refine ⟨by simp, (List.nodup_append.mp hnd).1, List.isChain_cons.mpr ⟨?_, hr.2.2⟩⟩
    intro y hy
    have : a = y := by simpa [hra] using hy
    exact this ▸ hva
  refine ⟨{
    path := v :: r
    cycles := C.cycles.erase c
    path_valid := hpath
    cycles_valid := fun c' hc' => C.cycles_valid c' (List.mem_of_mem_erase hc')
    partition := hnd
    spanning := fun x => hperm.mem_iff.mpr (C.spanning x) }, ?_⟩
  have := (C.cycles_valid c hcC).1
  have := hrperm.length_eq
  simp only [List.length_cons]
  omega

omit [Fintype V] [DecidableEq V] in
theorem pathList_plus_map {q : List V} (hq : PathList G q) :
    PathList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, hq.2.1.map (fun _ _ h => Option.some.inj h), ?_⟩
  simpa only [List.isChain_map, plus] using hq.2.2

theorem cycleList_plus_map {q : List V} (hq : CycleList G q) :
    CycleList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, pathList_plus_map hq.2.1, ?_⟩
  intro x y he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ he.1)
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (List.getLast?_map .. ▸ he.2)
  exact hq.2.2 a b ⟨ha, hb⟩

theorem close_path_through_none {q : List V} (hq : PathList G q) (hl : 2 ≤ q.length) :
    CycleList (plus G) (none :: q.map some) := by
  have hmap := pathList_plus_map hq
  refine ⟨by simp only [List.length_cons, List.length_map]; omega, ?_, ?_⟩
  · refine ⟨by simp, by simpa using hmap.2.1, List.isChain_cons.mpr ⟨?_, hmap.2.2⟩⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ hx)
    trivial
  · intro x y he
    have hx : x = none := by simpa using he.1.symm
    subst x
    have hy := he.2
    rw [List.getLast?_cons_of_ne_nil hmap.1, List.getLast?_map] at hy
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    trivial

theorem factor_of_long_cover (C : Cover G) (hl : 2 ≤ C.path.length) :
    Nonempty (TwoFactor (plus G)) := by
  let cs := (none :: C.path.map some) :: C.cycles.map (List.map some)
  apply factor_of_cycle_partition cs
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact close_path_through_none C.path_valid hl
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hc
      rw [← he]
      exact cycleList_plus_map (C.cycles_valid c' hc')
  · have hnd := C.partition.map (f := @Option.some V) (fun _ _ h => Option.some.inj h)
    simpa [cs, List.map_append, List.map_flatten] using
      (List.nodup_cons.mpr ⟨by simp, hnd⟩ : (none :: (C.path ++ C.cycles.flatten).map some).Nodup)
  · intro x
    cases x with
    | none => simp [cs]
    | some x =>
      have := C.spanning x
      simpa [cs, List.mem_flatten] using this

-- thm:f-factor, sec1_foundations.tex:10–14, full stated scope.
theorem factor_exists (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    Nonempty (TwoFactor (plus G)) := by
  classical
  have : Nontrivial V := by
    by_contra hn
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    simp only [vertexConnectivity_of_subsingleton] at hk
    omega
  obtain ⟨C⟩ := Imported.path_cycles_cover G hc hk ht
  obtain ⟨C', hlong⟩ := cover_long_path hc C
  exact factor_of_long_cover C' hlong

-- In a degree-two factor, a listed cycle exhausts its component: no edge leaves it.
theorem factor_cycle_closed (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x y : V} (hx : x ∈ q)
    (hxy : F.graph.Adj x y) : y ∈ q := by
  classical
  obtain ⟨v, p, hp, hsupport⟩ := cycleList_to_cycle hq
  have hx' : x ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr ((hsupport x).mpr hx)
  have he := (hp.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y).mpr hxy
  exact (hsupport y).mp (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he.symm))

theorem factor_cycle_reachable_iff (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x : V} (hx : x ∈ q) (y : V) :
    F.graph.Reachable x y ↔ y ∈ q := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact hx
    | @cons u v w he p ih =>
      exact ih (factor_cycle_closed F hq hx he)
  · intro hy
    obtain ⟨v, p, _, hs⟩ := cycleList_to_cycle hq
    exact (p.takeUntil x ((hs x).mpr hx)).reachable.symm.trans
      (p.takeUntil y ((hs y).mpr hy)).reachable

-- Basic list operations, sec1_foundations.tex:37–42.
omit [Fintype V] [DecidableEq V] in
theorem reverse_pathList {q : List V} (hq : PathList G q) : PathList G q.reverse := by
  refine ⟨by simpa using hq.1, by simpa using hq.2.1, ?_⟩
  exact List.isChain_reverse.mpr (hq.2.2.imp fun _ _ h => h.symm)

omit [Fintype V] [DecidableEq V] in
theorem rotate_pathList {q : List V} (hq : PathList G q) (i : ℕ)
    (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    PathList G (rotate q i) := by
  have hiq : i < q.length := by omega
  have hlast : q.length - 1 < q.length := by omega
  have hdrop : ¬ q.length ≤ i + 1 := by omega
  have hperm : (rotate q i).Perm q := by
    have hh := (List.Perm.refl (q.take (i + 1))).append (List.reverse_perm (q.drop (i + 1)))
    simpa [rotate] using hh
  refine ⟨?_, hperm.nodup_iff.mpr hq.2.1, ?_⟩
  · intro heq
    have hh := hperm.length_eq
    rw [heq] at hh
    have : q = [] := List.length_eq_zero_iff.mp hh.symm
    exact hq.1 this
  · apply List.isChain_append.mpr
    refine ⟨hq.2.2.take _, List.isChain_reverse.mpr ((hq.2.2.drop _).imp fun _ _ h => h.symm), ?_⟩
    intro x hx y hy
    have hx' : x = q[i] := by
      symm
      simpa [List.getLast?_take, List.getElem?_eq_getElem hiq] using hx
    have hy' : y = q[q.length - 1] := by
      rw [List.head?_reverse, List.getLast?_drop, ite_eq_right hdrop,
        List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast] at hy
      exact (Option.mem_some_iff.mp hy).symm
    simpa [hx', hy'] using he

omit [Fintype V] [DecidableEq V] in
theorem rotate_length (q : List V) (i : ℕ) : (rotate q i).length = q.length := by
  simp only [rotate, List.length_append, List.length_take, List.length_reverse, List.length_drop]
  omega

omit [Fintype V] [DecidableEq V] in
theorem rotate_mem (q : List V) (i : ℕ) (v : V) : v ∈ rotate q i ↔ v ∈ q := by
  simp only [rotate, List.mem_append, List.mem_reverse]
  rw [← List.mem_append, List.take_append_drop]

omit [Fintype V] [DecidableEq V] in
theorem reverse_reverse (q : List V) : q.reverse.reverse = q := List.reverse_reverse q

theorem closure_pathList {q₀ q : List V} (h₀ : PathList G q₀)
    (h : Closure G q₀ q) : PathList G q := by
  induction h with
  | base => exact h₀
  | @step q r h hm ih =>
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he => exact rotate_pathList ih i hi he

theorem closure_vertices {q₀ q : List V} (h : Closure G q₀ q) : q.toFinset = q₀.toFinset := by
  induction h with
  | base => rfl
  | @step q r h hm ih =>
    cases hm with
    | reverse => simpa using ih
    | rotation i hi he =>
      have hh : (rotate q i).toFinset = q.toFinset := by
        ext v
        simpa using rotate_mem q i v
      exact hh.trans ih

theorem endSet_subset {q₀ : List V} : endSet G q₀ ⊆ q₀.toFinset := by
  intro x hx
  obtain ⟨q, hq, hx⟩ := (Finset.mem_filter.mp hx).2
  rw [← closure_vertices hq]
  apply List.mem_toFinset.mpr
  rcases hx with hx | hx
  · exact List.mem_of_mem_head? hx
  · exact List.mem_of_mem_getLast? hx

omit [DecidableEq V] in
theorem endSet_ending {q₀ : List V} {v : V} (hv : v ∈ endSet G q₀) :
    ∃ q, Closure G q₀ q ∧ q.getLast? = some v := by
  obtain ⟨q, hq, hv⟩ := (Finset.mem_filter.mp hv).2
  rcases hv with hv | hv
  · exact ⟨q.reverse, .step hq (.reverse q), by simpa using hv⟩
  · exact ⟨q, hq, hv⟩

-- A legal rotation exposes precisely the successor of its pivot.
omit [Fintype V] [DecidableEq V] in
theorem rotate_getLast {q : List V} {i : ℕ} (hi : i + 1 < q.length) :
    (rotate q i).getLast? = some q[i + 1] := by
  simp [rotate, List.getLast?_append, List.getLast?_reverse,
    List.head?_drop, List.getElem?_eq_getElem hi]

omit [DecidableEq V] in
theorem closure_endpoint_mem {q₀ q : List V} (hq : Closure G q₀ q) {x : V}
    (hx : q.head? = some x ∨ q.getLast? = some x) : x ∈ endSet G q₀ := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hx⟩

theorem rotation_successor_mem {q₀ q : List V} (hq : Closure G q₀ q)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    q[i + 1] ∈ endSet G q₀ := by
  exact closure_endpoint_mem (.step hq (.rotation q i hi he))
    (Or.inr (rotate_getLast (by omega)))

-- A segment of the second list stays consecutive after concatenation.
theorem segment_after {α : Type*} {r b : List α} (a : List α) (h : r.IsInfix b) :
    r.IsInfix (a ++ b) := by
  obtain ⟨l, u, rfl⟩ := h
  exact ⟨a ++ l, u, by simp only [List.append_assoc]⟩

-- A segment avoiding all endpoints cannot cross the successor of a pivot.
theorem rotation_preserves_infix {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    r.IsInfix (rotate q i) ∨ r.reverse.IsInfix (rotate q i) := by
  obtain ⟨a,b,rfl⟩ := hr
  by_cases hend : (a ++ r).length ≤ i + 1
  · left
    let d := (a ++ r ++ b).drop (i + 1)
    refine ⟨a, b.take (i + 1 - (a ++ r).length) ++ d.reverse, ?_⟩
    unfold rotate
    rw [List.take_append, List.take_of_length_le hend, List.append_assoc]
    simp only [d, List.append_assoc]
  by_cases hstart : i + 1 ≤ a.length
  · right
    have hs : r.IsInfix ((a ++ r ++ b).drop (i + 1)) := by
      rw [List.append_assoc, List.drop_append_of_le_length hstart]
      exact ⟨a.drop (i + 1), b, List.append_assoc ..⟩
    exact segment_after _ hs.reverse
  have hm : (a ++ r ++ b)[i + 1] ∈ r := by
    rw [List.getElem_append_left (lt_of_not_ge hend),
      List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  exact (havoid _ hm (rotation_successor_mem hq hi he)).elim

theorem closure_preserves_infix {q₀ q r : List V} (hr : r.IsInfix q₀)
    (havoid : ∀ x ∈ r, x ∉ endSet G q₀) (hq : Closure G q₀ q) :
    r.IsInfix q ∨ r.reverse.IsInfix q := by
  induction hq with
  | base => exact Or.inl hr
  | @step q u hq hm ih =>
    cases hm with
    | reverse =>
      rcases ih with h | h
      · exact Or.inr h.reverse
      · exact Or.inl (by simpa using h.reverse)
    | rotation i hi he =>
      rcases ih with h | h
      · exact rotation_preserves_infix hq h havoid hi he
      · have hh := rotation_preserves_infix hq h
          (by simpa using havoid) hi he
        simpa only [List.reverse_reverse, or_comm] using hh

theorem interval_mem (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) : x ∈ s.W \ s.P := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [Setup.interval] using hk
  have hidx : t.1 + k < s.Q₀.length := by omega
  simpa [Setup.interval, List.getElem_take, List.getElem_drop] using
    hr.2.2.1 (t.1 + k) hidx (by omega) (by omega)

theorem interval_infix (s : Setup G) (t : ℕ × ℕ) : (s.interval t).IsInfix s.Q₀ := by
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem interval_infix_closure (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {q : List V} (hq : Closure G s.Q₀ q) :
    (s.interval t).IsInfix q ∨ (s.interval t).reverse.IsInfix q := by
  exact closure_preserves_infix (interval_infix s t)
    (fun _ hx => (Finset.mem_sdiff.mp (interval_mem s ht hx)).2) hq

-- Contacts with an endpoint can occur only at the last vertex of an avoiding segment.
theorem segment_contact_last {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {p x : V} (hend : q.getLast? = some p) (hx : x ∈ r) (he : G.Adj x p) :
    r.getLast? = some x := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_contra hn
  have hk1 : k + 1 < r.length := by
    by_contra hn1
    have hkl : k = r.length - 1 := by omega
    exact hn (by simp [List.getLast?_eq_getElem?, ← hkl, List.getElem?_eq_getElem hk])
  let i := a.length + k
  have hi : i + 1 < (a ++ r ++ b).length := by simp only [List.length_append]; omega
  have hxi : (a ++ r ++ b)[i] = r[k] := by
    simp [i, hk]
  have hyi : (a ++ r ++ b)[i + 1] = r[k + 1] := by
    simp [i, hk1, Nat.add_assoc]
  have hy : (a ++ r ++ b)[i + 1] ∉ endSet G q₀ := by
    rw [hyi]; exact havoid _ (List.getElem_mem hk1)
  have hlast : (a ++ r ++ b)[(a ++ r ++ b).length - 1] = p := by
    have hl : (a ++ r ++ b).length - 1 < (a ++ r ++ b).length := by omega
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] using hend
  have hlegal : i + 2 < (a ++ r ++ b).length := by
    by_contra h
    have hieq : i + 1 = (a ++ r ++ b).length - 1 := by omega
    apply hy
    have hh : (a ++ r ++ b)[i + 1] = p := by simpa only [hieq] using hlast
    rw [hh]
    exact closure_endpoint_mem hq (Or.inr hend)
  apply hy
  exact rotation_successor_mem hq hlegal (by simpa only [hxi, hlast] using he)

theorem interval_interior_no_contact (s : Setup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) {x : V}
    (hx : x ∈ (s.interval t).toFinset \ s.portals t) {p : V} (hp : p ∈ s.P) :
    ¬ G.Adj x p := by
  intro he
  obtain ⟨q, hq, hend⟩ := endSet_ending hp
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht hy)).2
  have hxm := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
  have hxn := (Finset.mem_sdiff.mp hx).2
  apply hxn
  rcases interval_infix_closure s ht hq with hr | hr
  · have hh := segment_contact_last hq hr havoid hend hxm he
    simp [Setup.portals, hh]
  · have hh := segment_contact_last hq hr (by simpa using havoid) hend
      (by simpa using hxm) he
    simp only [List.getLast?_reverse] at hh
    simp [Setup.portals, hh]

theorem interval_portals_disjoint (s : Setup G) {t : ℕ × ℕ} (ht : s.type2 t)
    {w u : V} (hu : Ends (s.interval t) w u) :
    Disjoint (mask G s.P w) (mask G s.P u) := by
  apply Finset.disjoint_left.mpr
  intro p hpw hpu
  have hw := Finset.mem_filter.mp hpw
  have hu' := Finset.mem_filter.mp hpu
  obtain ⟨q, hq, hend⟩ := endSet_ending hw.1
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht.1 hy)).2
  have hwmem := List.mem_of_mem_head? hu.1
  have humem := List.mem_of_mem_getLast? hu.2
  have hwu : w ≠ u := by
    have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
    intro heq
    have h0 : 0 < (s.interval t).length := by have := ht.2; omega
    have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
    have hh : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have hh' : (s.interval t)[(s.interval t).length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hu.2
    have := (List.Nodup.getElem_inj_iff hnd).mp (hh.trans (heq.trans hh'.symm))
    have := ht.2
    omega
  apply hwu
  rcases interval_infix_closure s ht.1 hq with hr | hr
  · have hh := segment_contact_last hq hr havoid hend hwmem hw.2
    exact Option.some.inj (hh.symm.trans hu.2)
  · have hh := segment_contact_last hq hr (by simpa using havoid) hend
      (by simpa using humem) hu'.2
    simp only [List.getLast?_reverse] at hh
    exact Option.some.inj (hu.1.symm.trans hh)

theorem interval_portal_contact (s : Setup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.portals t) : (mask G s.P x).Nonempty := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hij := hr.1
  have hjle := hr.2.1
  have hi : t.1 < s.Q₀.length := by have := hr.1; have := hr.2.1; omega
  have hj : t.2 - 1 < s.Q₀.length := by have := hr.1; have := hr.2.1; omega
  have hlen : (s.interval t).length = t.2 - t.1 := by
    simp [Setup.interval]; omega
  have hhead : (s.interval t).head? = some s.Q₀[t.1] := by
    simp [Setup.interval, List.head?_take, List.head?_drop,
      List.getElem?_eq_getElem hi, show t.2 - t.1 ≠ 0 by omega]
  have hlast : (s.interval t).getLast? = some s.Q₀[t.2 - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    simp only [hlen]
    simp only [Setup.interval, List.getElem_take, List.getElem_drop]
    congr 2
    omega
  have hfirstP : s.Q₀[0] ∈ s.P := by
    apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
    exact Or.inl (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < s.Q₀.length by omega)])
  have hlastP : s.Q₀[s.Q₀.length - 1] ∈ s.P := by
    apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
    exact Or.inr (by simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.Q₀.length - 1 < s.Q₀.length by omega)])
  have hi0 : 0 < t.1 := by
    by_contra hn
    have he : t.1 = 0 := by omega
    have hh := (Finset.mem_sdiff.mp (hr.2.2.1 0 (by omega) (by omega) (by omega))).2
    exact hh hfirstP
  have hjl : t.2 < s.Q₀.length := by
    by_contra hn
    have he : t.2 = s.Q₀.length := by omega
    have hh := (Finset.mem_sdiff.mp (hr.2.2.1 (s.Q₀.length - 1) (by omega)
      (by omega) (by omega))).2
    exact hh hlastP
  have hprev : s.Q₀[t.1 - 1] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.1 (t.1 - 1) (by omega) (by omega)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), hn⟩
  have hnext : s.Q₀[t.2] ∈ s.P := by
    by_contra hn
    apply hr.2.2.2.2 hjl
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hjl), hn⟩
  have hc := List.isChain_iff_getElem.mp s.cover.path_valid.2.2
  change ∀ i (h : i + 1 < s.Q₀.length), G.Adj s.Q₀[i] s.Q₀[i + 1] at hc
  have hx' : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
    simpa [Setup.portals] using hx
  rcases hx' with hx' | hx'
  · have he : s.Q₀[t.1] = x := Option.some.inj (hhead.symm.trans hx')
    refine ⟨s.Q₀[t.1 - 1], Finset.mem_filter.mpr ⟨hprev, ?_⟩⟩
    have hh := hc (t.1 - 1) (by omega)
    have heq : t.1 - 1 + 1 = t.1 := by omega
    simpa only [heq, he] using hh.symm
  · have he : s.Q₀[t.2 - 1] = x := Option.some.inj (hlast.symm.trans hx')
    refine ⟨s.Q₀[t.2], Finset.mem_filter.mpr ⟨hnext, ?_⟩⟩
    have hh := hc (t.2 - 1) (by omega)
    have heq : t.2 - 1 + 1 = t.2 := by omega
    simpa only [heq, he] using hh

omit [Fintype V] [DecidableEq V] in
theorem run_eq_of_overlap {q : List V} {H : Finset V} {i j k l n : ℕ}
    (h₁ : Setup.IsRun q H i j) (h₂ : Setup.IsRun q H k l)
    (hin : i ≤ n) (hnj : n < j) (hkn : k ≤ n) (hnl : n < l) :
    i = k ∧ j = l := by
  have hij := h₁.1
  have hkl := h₂.1
  have hj := h₁.2.1
  have hl := h₂.2.1
  have hik : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · exact (h₂.2.2.2.1 (k - 1) (by omega) (by omega)
        (h₁.2.2.1 _ (by omega) (by omega) (by omega))).elim
    · exact h
    · exact (h₁.2.2.2.1 (i - 1) (by omega) (by omega)
        (h₂.2.2.1 _ (by omega) (by omega) (by omega))).elim
  refine ⟨hik, ?_⟩
  rcases lt_trichotomy j l with h | h | h
  · exact (h₁.2.2.2.2 (by omega) (h₂.2.2.1 _ (by omega) (by omega) h)).elim
  · exact h
  · exact (h₂.2.2.2.2 (by omega) (h₁.2.2.1 _ (by omega) (by omega) h)).elim

theorem interval_index (s : Setup G) {t : ℕ × ℕ} (_ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) :
    ∃ k, ∃ hk : k < s.Q₀.length, t.1 ≤ k ∧ k < t.2 ∧ s.Q₀[k] = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [Setup.interval] using hk
  refine ⟨t.1 + k, by omega, by omega, by omega, ?_⟩
  simp [Setup.interval]

theorem intervals_disjoint (s : Setup G) {t u : ℕ × ℕ}
    (ht : t ∈ s.intervals) (hu : u ∈ s.intervals) (hne : t ≠ u) :
    Disjoint (s.interval t).toFinset (s.interval u).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k, hk, htk, hkt, hke⟩ := interval_index s ht (List.mem_toFinset.mp hx)
  obtain ⟨l, hl, hul, hlu, hle⟩ := interval_index s hu (List.mem_toFinset.mp hy)
  have hkl := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (hke.trans hle.symm)
  subst l
  have he := run_eq_of_overlap (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
    htk hkt hul hlu
  exact hne (Prod.ext he.1 he.2)

theorem portal_mem_interval (s : Setup G) {t : ℕ × ℕ} {x : V}
    (hx : x ∈ s.portals t) : x ∈ s.interval t := by
  have hh : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
    simpa [Setup.portals] using hx
  exact hh.elim List.mem_of_mem_head? List.mem_of_mem_getLast?

-- A nonempty intersection with a list always supplies a maximal run.
omit [Fintype V] in
theorem runs_nonempty {q : List V} {H : Finset V}
    (h : ∃ x ∈ q, x ∈ H) : (Setup.runs q H).Nonempty := by
  classical
  have hex : ∃ i, ∃ hi : i < q.length, q[i] ∈ H := by
    obtain ⟨x, hx, hxH⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, hxH⟩
  let i := Nat.find hex
  obtain ⟨hi, hiH⟩ := Nat.find_spec hex
  have hiex : i < q.length := hi
  have hjex : ∃ j, i < j ∧ (∀ hj : j < q.length, q[j] ∉ H) :=
    ⟨q.length, hiex, by omega⟩
  let j := Nat.find hjex
  obtain ⟨hij, hjH⟩ := Nat.find_spec hjex
  have hjle : j ≤ q.length := Nat.find_min' hjex ⟨hiex, by omega⟩
  unfold Setup.runs
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · refine ⟨hij, hjle, ?_, ?_, hjH⟩
    · intro k hk hik hkj
      by_cases hki : k = i
      · subst k; exact hiH
      · by_contra hkH
        have : j ≤ k := Nat.find_min' hjex ⟨by omega, fun _ => hkH⟩
        omega
    · intro k hk hki hkH
      have : i ≤ k := Nat.find_min' hex ⟨hk, hkH⟩
      omega

theorem component_block_pos (s : Setup G) {H : Finset V} (hH : H ∈ s.Hs) :
    0 < s.b H := by
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨x, hx⟩ := hcomp.2.1.nonempty
  apply Finset.card_pos.mpr
  exact runs_nonempty ⟨x, List.mem_toFinset.mp (endSet_subset (hcomp.1 hx)), hx⟩

-- lem:f-rigid, sec1_foundations.tex:197–203, all assertions.
theorem interval_rigidity (s : Setup G) :
    (∀ t ∈ s.intervals, ∀ q, Closure G s.Q₀ q →
      (s.interval t).IsInfix q ∨ (s.interval t).reverse.IsInfix q) ∧
    (∀ t ∈ s.intervals, ∀ x ∈ (s.interval t).toFinset \ s.portals t,
      ∀ p ∈ s.P, ¬ G.Adj x p) ∧
    (∀ t, s.type2 t → ∀ w u, Ends (s.interval t) w u →
      Disjoint (mask G s.P w) (mask G s.P u)) ∧
    (∀ x ∈ s.Sall, (mask G s.P x).Nonempty) := by
  refine ⟨fun t ht q hq => interval_infix_closure s ht hq,
    fun t ht x hx p hp => interval_interior_no_contact s ht hx hp,
    fun t ht w u hu => interval_portals_disjoint s ht hu, ?_⟩
  intro x hx
  obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
  exact interval_portal_contact s ht hx

-- lem:f-merge, sec1_foundations.tex:263–270: deleted-edge paths are a and b.
omit [Fintype V] in
theorem two_cycle_sequence (a b : List V) (p q d c : V)
    (ha : PathList G a) (hb : PathList G b) (hea : Ends a p q) (heb : Ends b d c)
    (hna : 3 ≤ a.length) (hnb : 3 ≤ b.length)
    (hd : Disjoint a.toFinset b.toFinset) (hqd : G.Adj q d) (hcp : G.Adj c p) :
    CycleList G (a ++ b) := by
  refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
  · refine ⟨by simp [ha.1], ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ha.2.1, hb.2.1, ?_⟩
      intro x hx y hy heq
      subst y
      exact Finset.disjoint_left.mp hd (by simpa using hx) (by simpa using hy)
    · apply List.isChain_append.mpr
      refine ⟨ha.2.2, hb.2.2, ?_⟩
      intro x hx y hy
      have hx' : q = x := by simpa [hea.2] using hx
      have hy' : d = y := by simpa [heb.1] using hy
      simpa [← hx', ← hy'] using hqd
  · intro x y hxy
    have hx : p = x := by
      have hh := hxy.1
      simpa [List.head?_append, hea.1] using hh
    have hy : c = y := by
      have hh := hxy.2
      simpa [List.getLast?_append, heb.2] using hh
    simpa [← hx, ← hy] using hcp

theorem two_cycle_merge (F : TwoFactor G) (a b : List V) (p q d c : V)
    (ha : CycleList F.graph a) (hb : CycleList F.graph b)
    (hea : Ends a p q) (heb : Ends b d c)
    (hd : Disjoint a.toFinset b.toFinset) (hqd : G.Adj q d) (hcp : G.Adj c p) :
    ∃ F' : TwoFactor G, F'.count + 1 = F.count := by
  have haG : PathList G a := ⟨ha.2.1.1, ha.2.1.2.1,
    ha.2.1.2.2.imp (fun _ _ h => F.subgraph h)⟩
  have hbG : PathList G b := ⟨hb.2.1.1, hb.2.1.2.1,
    hb.2.1.2.2.imp (fun _ _ h => F.subgraph h)⟩
  obtain ⟨v, r, hr, hs⟩ := cycleList_to_cycle
    (two_cycle_sequence a b p q d c haG hbG hea heb ha.1 hb.1 hd hqd hcp)
  have hclosed : ∀ x ∈ r.support, ∀ y, F.graph.Adj x y → y ∈ r.support := by
    intro x hx y hxy
    apply (hs y).mpr
    rcases List.mem_append.mp ((hs x).mp hx) with hx | hx
    · exact List.mem_append_left _ (factor_cycle_closed F ha hx hxy)
    · exact List.mem_append_right _ (factor_cycle_closed F hb hx hxy)
  obtain ⟨F', he⟩ := F.replace_by_cycle r hr hclosed
  refine ⟨F', component_count_single_merge F.graph F'.graph p d ?_ ?_⟩
  · intro hpd
    have hpa := List.mem_of_mem_head? hea.1
    have hdb := List.mem_of_mem_head? heb.1
    have hda := (factor_cycle_reachable_iff F ha hpa d).mp hpd
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hda) (List.mem_toFinset.mpr hdb)
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z p :=
      (factor_cycle_reachable_iff F ha (List.mem_of_mem_head? hea.1) z).symm.trans
        ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z d :=
      (factor_cycle_reachable_iff F hb (List.mem_of_mem_head? heb.1) z).symm.trans
        ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' r hclosed he]
    simp only [hs, List.mem_append, ha', hb']
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact Or.inl h
      · exact Or.inl (hx.trans hy.symm)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩

omit [Fintype V] [DecidableEq V] in
theorem listEdge_getElem (q : List V) (i : ℕ) (hi : i + 1 < q.length) :
    ListEdge q q[i] q[i + 1] := by
  apply Or.inl
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp; omega, ?_⟩
  simp

omit [Fintype V] [DecidableEq V] in
theorem cycleEdge_mem {q : List V} {x y : V} (h : CycleEdge q x y) : x ∈ q ∧ y ∈ q := by
  rcases h with h | h | h
  · rcases h with h | h
    · obtain ⟨hx, hy⟩ := List.of_mem_zip h
      exact ⟨hx, List.mem_of_mem_tail hy⟩
    · obtain ⟨hy, hx⟩ := List.of_mem_zip h
      exact ⟨List.mem_of_mem_tail hx, hy⟩
  · exact ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2⟩
  · exact ⟨List.mem_of_mem_getLast? h.2, List.mem_of_mem_head? h.1⟩

theorem cycleList_of_edges {q : List V} (hl : 3 ≤ q.length) (hn : q.Nodup)
    (he : ∀ x y, CycleEdge q x y → G.Adj x y) : CycleList G q := by
  refine ⟨hl, ⟨?_, hn, ?_⟩, ?_⟩
  · intro h; simp [h] at hl
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    exact he _ _ (Or.inl (listEdge_getElem q i hi))
  · intro x y h
    exact he _ _ (Or.inr (Or.inr h))

omit [Fintype V] [DecidableEq V] in
theorem listEdge_walk {a b : V} (p : G.Walk a b) (x y : V) :
    ListEdge p.support x y ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [ListEdge]
  | @cons a c b he p ih =>
    cases p with
    | nil => simp [ListEdge, or_comm, and_comm]
    | cons hf p =>
      simp only [Walk.support_cons, Walk.edges_cons,
        List.mem_cons] at ih ⊢
      simp only [ListEdge, List.tail_cons,
        List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at ih ⊢
      rw [← ih]
      simp [or_assoc, or_left_comm, or_comm, and_comm]

theorem factor_cycle_edges (F : TwoFactor G) {q : List V} (hq : CycleList F.graph q)
    {x : V} (hx : x ∈ q) (y : V) : F.graph.Adj x y ↔ CycleEdge q x y := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  have hcycle : (p.cons hab).IsCycle := by
    apply (p.cons_isCycle_iff hab).mpr
    refine ⟨hpath, ?_⟩
    intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  have hx' : x ∈ (p.cons hab).toSubgraph.verts := by
    rw [Walk.mem_verts_toSubgraph, Walk.support_cons, hp]
    exact List.mem_cons_of_mem _ hx
  rw [← hcycle.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y,
    Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons, List.mem_cons,
    ← listEdge_walk, hp]
  simp only [CycleEdge, Ends, he.1, he.2, Option.some.injEq, Sym2.eq_iff]
  tauto

theorem setup_main_cycle (s : Setup G) :
    CycleList s.factor.graph (none :: s.Q₀.map some) := by
  have hh := close_path_through_none s.cover.path_valid s.path_long
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inl he))

theorem setup_residual_cycle (s : Setup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    CycleList s.factor.graph (c.map some) := by
  have hh := cycleList_plus_map (s.cover.cycles_valid c hc)
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inr ⟨c, hc, he⟩))

-- Any cycle on precisely the union of two factor components performs the same surgery.
theorem two_cycle_replace (F : TwoFactor G) {a b r : List V}
    (ha : CycleList F.graph a) (hb : CycleList F.graph b)
    (hd : Disjoint a.toFinset b.toFinset) (hr : CycleList G r)
    (hmem : ∀ x, x ∈ r ↔ x ∈ a ∨ x ∈ b) :
    ∃ F' : TwoFactor G, F'.count + 1 = F.count := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ a := List.exists_mem_of_ne_nil a ha.2.1.1
  obtain ⟨d, hd'⟩ : ∃ d, d ∈ b := List.exists_mem_of_ne_nil b hb.2.1.1
  obtain ⟨v, w, hw, hs⟩ := cycleList_to_cycle hr
  have hs' (x : V) : x ∈ w.support ↔ x ∈ a ∨ x ∈ b := (hs x).trans (hmem x)
  have hclosed : ∀ x ∈ w.support, ∀ y, F.graph.Adj x y → y ∈ w.support := by
    intro x hx y hxy
    apply (hs' y).mpr
    rcases (hs' x).mp hx with hx | hx
    · exact Or.inl (factor_cycle_closed F ha hx hxy)
    · exact Or.inr (factor_cycle_closed F hb hx hxy)
  obtain ⟨F', he⟩ := F.replace_by_cycle w hw hclosed
  refine ⟨F', component_count_single_merge F.graph F'.graph p d ?_ ?_⟩
  · intro hpd
    exact Finset.disjoint_left.mp hd
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F ha hp d).mp hpd))
      (List.mem_toFinset.mpr hd')
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z p :=
      (factor_cycle_reachable_iff F ha hp z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z d :=
      (factor_cycle_reachable_iff F hb hd' z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' w hclosed he]
    simp only [hs', ha', hb']
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact Or.inl h
      · exact Or.inl (hx.trans hy.symm)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩

theorem setup_cycle_disjoint (s : Setup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    Disjoint s.Q₀.toFinset c.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp s.cover.partition).2.2
    x (List.mem_toFinset.mp hx) x (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hy⟩) rfl

theorem setup_forbids_spanning_two_cycles (s : Setup G) {c r : List V}
    (hc : c ∈ s.cover.cycles) (hr : PathList G r)
    (hm : ∀ x, x ∈ r ↔ x ∈ s.Q₀ ∨ x ∈ c) : False := by
  have hrl : 2 ≤ r.length := by
    have hsub : s.Q₀ ⊆ r := fun x hx => (hm x).mpr (Or.inl hx)
    have hle := s.cover.path_valid.2.1.length_le_of_subset hsub
    change s.Q₀.length ≤ r.length at hle
    have hl : 2 ≤ s.Q₀.length := s.path_long
    omega
  have hd : Disjoint (none :: s.Q₀.map some).toFinset (c.map some).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hcy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have hx' : y ∈ s.Q₀ := by simpa using hx
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr hx') (List.mem_toFinset.mpr hcy)
  obtain ⟨F', he⟩ := two_cycle_replace s.factor (setup_main_cycle s)
    (setup_residual_cycle s hc) hd (close_path_through_none hr hrl) (by
      intro x
      cases x with
      | none => simp
      | some x => simpa using hm x)
  have hmin := s.minimal F'
  omega

omit [Fintype V] in
theorem pathList_append {a b : List V} (ha : PathList G a) (hb : PathList G b)
    (hd : Disjoint a.toFinset b.toFinset) {x y : V}
    (hx : a.getLast? = some x) (hy : b.head? = some y) (he : G.Adj x y) :
    PathList G (a ++ b) := by
  refine ⟨by simp [ha.1], ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ha.2.1, hb.2.1, ?_⟩
    intro u hu v hv huv
    subst v
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  · apply List.isChain_append.mpr
    refine ⟨ha.2.2, hb.2.2, ?_⟩
    intro u hu v hv
    have hu' : x = u := by simpa only [hx, Option.mem_some_iff] using hu
    have hv' : y = v := by simpa only [hy, Option.mem_some_iff] using hv
    simpa only [← hu', ← hv'] using he

theorem setup_no_endpoint_outside (s : Setup G) {q : List V}
    (hq : Closure G s.Q₀ q) {v y : V} (hend : q.getLast? = some v)
    (he : G.Adj v y) : y ∈ s.W := by
  by_contra hy
  have hyC : y ∈ s.cover.cycles.flatten := by
    have hh := s.cover.spanning y
    exact (List.mem_append.mp hh).resolve_left (by simpa [Setup.W, Setup.Q₀] using hy)
  obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hyC
  obtain ⟨r, hr, hhead, hperm⟩ := cycleList_path_from (s.cover.cycles_valid c hc) hyc
  have hqmem (x : V) : x ∈ q ↔ x ∈ s.Q₀ := by
    have hh := congrArg (fun S : Finset V => x ∈ S) (closure_vertices hq)
    simpa using hh
  have hd : Disjoint q.toFinset r.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr ((hqmem x).mp (List.mem_toFinset.mp hx)))
      (List.mem_toFinset.mpr (hperm.mem_iff.mp (List.mem_toFinset.mp hy)))
  exact setup_forbids_spanning_two_cycles s hc
    (pathList_append (closure_pathList s.cover.path_valid hq) hr hd hend hhead he)
    (fun x => by simp only [List.mem_append, hqmem, hperm.mem_iff])

theorem endpoint_neighbors_mem (s : Setup G) {x : V} (hx : x ∈ s.P)
    {y : V} (he : G.Adj x y) : y ∈ s.W := by
  obtain ⟨q, hq, hend⟩ := endSet_ending hx
  exact setup_no_endpoint_outside s hq hend he

theorem connected_crossing (hc : G.Connected) {S : Finset V}
    (hs : S.Nonempty) (ht : ∃ y, y ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  by_contra hn
  have hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
    intro x hx y he
    by_contra hy
    exact hn ⟨x, hx, y, hy, he⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  obtain ⟨w⟩ := hc.preconnected x y
  have hw : ∀ {a b}, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | cons he p ih => exact fun ha => ih (hclosed _ ha _ he)
  exact hy (hw w hx)

theorem setup_outside_nonempty (s : Setup G) : ∃ y, y ∉ s.W := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil s.cover.cycles s.residual
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil c (s.cover.cycles_valid c hc).2.1.1
  refine ⟨y, ?_⟩
  intro hh
  exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc) hh (List.mem_toFinset.mpr hy)

theorem setup_path_length_three (s : Setup G) : 3 ≤ s.Q₀.length := by
  have hlong : 2 ≤ s.Q₀.length := s.path_long
  by_contra hn
  have hlen : s.Q₀.length = 2 := by omega
  obtain ⟨a, ha, b, hb, he⟩ := connected_crossing s.bad.1
    (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s.Q₀ s.cover.path_valid.1
        exact ⟨x, List.mem_toFinset.mpr hx⟩) (setup_outside_nonempty s)
  apply hb
  apply endpoint_neighbors_mem s ?_ he
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  apply closure_endpoint_mem (Closure.base (G := G) (q₀ := s.Q₀))
  have hil : i = 0 ∨ i = 1 := by omega
  rcases hil with rfl | rfl
  · exact Or.inl (by simpa only [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] using congrArg some hia)
  · exact Or.inr (by simpa only [List.getLast?_eq_getElem?, hlen, Nat.reduceSub,
      List.getElem?_eq_getElem hi] using congrArg some hia)

theorem closure_nonclosed (s : Setup G) {q : List V} (hq : Closure G s.Q₀ q)
    {a b : V} (hend : Ends q a b) : ¬ G.Adj a b := by
  intro hab
  have hp := closure_pathList s.cover.path_valid hq
  have hqmem (x : V) : x ∈ q ↔ x ∈ s.Q₀ := by
    have hh := congrArg (fun S : Finset V => x ∈ S) (closure_vertices hq)
    simpa using hh
  have hlen : 3 ≤ q.length := by
    have he := (List.perm_ext_iff_of_nodup hp.2.1 s.cover.path_valid.2.1).mpr hqmem
    rw [he.length_eq]; exact setup_path_length_three s
  have hcycle : CycleList G q := by
    refine ⟨hlen, hp, ?_⟩
    intro x y hxy
    have hx := Option.some.inj (hend.1.symm.trans hxy.1)
    have hy := Option.some.inj (hend.2.symm.trans hxy.2)
    simpa only [← hx, ← hy] using hab.symm
  obtain ⟨x, hx, y, hy, he⟩ := connected_crossing s.bad.1
    (by obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil s.Q₀ s.cover.path_valid.1
        exact ⟨v, List.mem_toFinset.mpr hv⟩) (setup_outside_nonempty s)
  obtain ⟨r, hr, hhead, hperm⟩ := cycleList_path_from hcycle
    ((hqmem x).mpr (List.mem_toFinset.mp hx))
  have hyC : y ∈ s.cover.cycles.flatten :=
    (List.mem_append.mp (s.cover.spanning y)).resolve_left (by simpa [Setup.W, Setup.Q₀] using hy)
  obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hyC
  obtain ⟨t, ht, hthead, htperm⟩ := cycleList_path_from (s.cover.cycles_valid c hc) hyc
  have hrmem (v : V) : v ∈ r.reverse ↔ v ∈ s.Q₀ := by
    simp only [List.mem_reverse, hperm.mem_iff, hqmem]
  have hd : Disjoint r.reverse.toFinset t.toFinset := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr ((hrmem v).mp (List.mem_toFinset.mp hv)))
      (List.mem_toFinset.mpr (htperm.mem_iff.mp (List.mem_toFinset.mp hw)))
  exact setup_forbids_spanning_two_cycles s hc
    (pathList_append (reverse_pathList hr) ht hd (by simpa using hhead) hthead he)
    (fun v => by simp only [List.mem_append, hrmem, htperm.mem_iff])

omit [Fintype V] in
theorem exists_run_index {q : List V} {H : Finset V} {k : ℕ}
    (hk : k < q.length) (hkH : q[k] ∈ H) :
    ∃ i j, Setup.IsRun q H i j ∧ i ≤ k ∧ k < j := by
  have hstart : ∃ i, i ≤ k ∧ ∀ n (hn : n < q.length), i ≤ n → n ≤ k → q[n] ∈ H := by
    refine ⟨k, le_rfl, ?_⟩
    intro n hn hkn hnk
    have he : n = k := by omega
    simpa only [he] using hkH
  let i := Nat.find hstart
  obtain ⟨hik, hiH⟩ := Nat.find_spec hstart
  have hfinish : ∃ j, k < j ∧ ∀ hj : j < q.length, q[j] ∉ H :=
    ⟨q.length, hk, by omega⟩
  let j := Nat.find hfinish
  obtain ⟨hkj, hjH⟩ := Nat.find_spec hfinish
  have hjle : j ≤ q.length := Nat.find_min' hfinish ⟨hk, by omega⟩
  refine ⟨i, j, ⟨by omega, hjle, ?_, ?_, hjH⟩, hik, hkj⟩
  · intro n hn hin hnj
    by_cases hnk : n ≤ k
    · exact hiH n hn hin hnk
    · by_contra hnH
      have hh : j ≤ n := Nat.find_min' hfinish ⟨by omega, fun _ => hnH⟩
      omega
  · intro n hn hni hnH
    have hh : i ≤ n := Nat.find_min' hstart ⟨by omega, by
      intro m hm hnm hmk
      by_cases hmn : m = n
      · simpa only [hmn] using hnH
      · exact hiH m hm (by omega) hmk⟩
    omega

theorem interval_cover (s : Setup G) {x : V} (hx : x ∈ s.W \ s.P) :
    ∃ t ∈ s.intervals, x ∈ s.interval t := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
  obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk (hke ▸ hx)
  have hij := hr.1
  have hjle := hr.2.1
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · apply List.mem_iff_getElem.mpr
    refine ⟨k - i, by simp [Setup.interval]; omega, ?_⟩
    simpa [Setup.interval, Nat.add_sub_of_le hik] using hke

theorem boundary_mem_portals (s : Setup G) : boundary G s.P ⊆ s.Sall := by
  intro x hx
  obtain ⟨hxP, p, hp, hxp⟩ := (Finset.mem_filter.mp hx).2
  have hxW := endpoint_neighbors_mem s hp hxp.symm
  obtain ⟨t, ht, hxt⟩ := interval_cover s (Finset.mem_sdiff.mpr ⟨hxW, hxP⟩)
  have hxportal : x ∈ s.portals t := by
    by_contra hn
    exact interval_interior_no_contact s ht
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxt, hn⟩) hp hxp
  exact Finset.mem_biUnion.mpr ⟨t, ht, hxportal⟩

-- lem:f-Pclosed, sec1_foundations.tex:224–228.
theorem endpoint_confinement (s : Setup G) :
    (∀ q, Closure G s.Q₀ q → ∀ a b, Ends q a b → ¬ G.Adj a b) ∧
    3 ≤ s.Q₀.length ∧
    (∀ x ∈ s.P, ∀ y, G.Adj x y → y ∈ s.W) ∧
    boundary G s.P ⊆ s.P ∪ s.Sall ∧
    (∀ c ∈ s.cover.cycles, Anticomplete G s.P c.toFinset) := by
  refine ⟨fun q hq a b hend => closure_nonclosed s hq hend,
    setup_path_length_three s, fun x hx y he => endpoint_neighbors_mem s hx he,
    fun x hx => Finset.mem_union_right _ (boundary_mem_portals s hx), ?_⟩
  intro c hc
  have hd := setup_cycle_disjoint s hc
  refine ⟨hd.mono_left endSet_subset, ?_⟩
  intro x hx y hy he
  exact Finset.disjoint_left.mp hd (endpoint_neighbors_mem s hx he) hy

omit [Fintype V] [DecidableEq V] in
theorem cycleList_mono {H : SimpleGraph V} (hGH : G ≤ H) {q : List V}
    (hq : CycleList G q) : CycleList H q := by
  exact ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.imp (fun _ _ h => hGH h)⟩,
    fun x y h => hGH (hq.2.2 x y h)⟩

theorem factor_component_list (F : TwoFactor G) (C : F.graph.ConnectedComponent)
    (v : V) (hv : v ∈ C.supp) :
    ∃ q, CycleList F.graph q ∧ q.head? = some v ∧ ∀ x, x ∈ q ↔ x ∈ C.supp := by
  exact CoverProof.factor_component_cycle F.graph ⟨F.graph, le_rfl, F.regular⟩ C v hv

-- Serialize an arbitrary factor before selecting the minimum one.
theorem cover_with_factor_edges (F : TwoFactor (plus G)) :
    ∃ C : Cover G, 2 ≤ C.path.length ∧ ∀ x y, F.graph.Adj x y ↔
      CycleEdge (none :: C.path.map some) x y ∨
        ∃ c ∈ C.cycles, CycleEdge (c.map some) x y := by
  classical
  let C₀ := F.graph.connectedComponentMk none
  obtain ⟨l₀, hl₀, hhead, hmem₀⟩ := factor_component_list F C₀ none rfl
  have hform : l₀ = none :: l₀.tail := by
    cases l₀ with
    | nil => simp at hhead
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hn : none ∉ l₀.tail := by
    have h := hl₀.2.1.2.1
    rw [hform, List.nodup_cons] at h
    exact h.1
  obtain ⟨p, hp⟩ := CoverProof.list_eq_map_some l₀.tail hn
  have hform' : l₀ = none :: p.map some := by rw [hp]; exact hform
  have hpLong : 2 ≤ p.length := by
    have hh := hl₀.1
    rw [hform'] at hh
    simpa using hh
  have hpvalid : PathList G p := by
    apply CoverProof.pathList_of_map_some
    rw [hp]
    refine ⟨?_, hl₀.2.1.2.1.tail, ?_⟩
    · intro hh
      have := hl₀.1
      rw [hform, hh] at this
      simp at this
    · exact hl₀.2.1.2.2.tail.imp (fun _ _ h => F.subgraph h)
  have pmem (v : V) : v ∈ p ↔ some v ∈ C₀.supp := by
    simpa [hform'] using hmem₀ (some v)
  let T := {C : F.graph.ConnectedComponent // C ≠ C₀}
  have hex : ∀ C : T, ∃ q : List V, CycleList F.graph (q.map some) ∧
      ∀ v, v ∈ q ↔ some v ∈ C.val.supp := by
    intro C
    obtain ⟨v, hv⟩ := C.val.nonempty_supp
    obtain ⟨l, hl, _, hmem⟩ := factor_component_list F C.val v hv
    have hn : none ∉ l := by
      intro h
      exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem none).mp h)
        (show none ∈ C₀.supp from rfl))
    obtain ⟨q, hq⟩ := CoverProof.list_eq_map_some l hn
    refine ⟨q, hq ▸ hl, ?_⟩
    intro v
    simpa [← hq] using hmem (some v)
  choose q hq hmem using hex
  let ts : List T := Finset.univ.toList
  let qs := ts.map q
  have hvalid : ∀ l ∈ qs, CycleList G l := by
    intro l hl
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact CoverProof.cycleList_of_map_some G (q C) (cycleList_mono F.subgraph (hq C))
  have hnd : qs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun l hl => (hvalid l hl).2.1.2.1, ?_⟩
    apply List.pairwise_map.mpr
    apply (Finset.nodup_toList (Finset.univ : Finset T)).imp
    intro C D hne v hv hw
    exact hne (Subtype.ext (ConnectedComponent.eq_of_common_vertex
      ((hmem C v).mp hv) ((hmem D v).mp hw)))
  have hpart : (p ++ qs.flatten).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hpvalid.2.1, hnd, ?_⟩
    intro v hv hw
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hw
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem C v).mp hvl) ((pmem v).mp hv))
  have hspan : ∀ v, v ∈ p ++ qs.flatten := by
    intro v
    by_cases hv : F.graph.connectedComponentMk (some v) = C₀
    · exact List.mem_append_left _ ((pmem v).mpr hv)
    · apply List.mem_append_right
      apply List.mem_flatten.mpr
      let C : T := ⟨F.graph.connectedComponentMk (some v), hv⟩
      exact ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩, (hmem C v).mpr rfl⟩
  refine ⟨⟨p, qs, hpvalid, hvalid, hpart, hspan⟩, hpLong, ?_⟩
  intro x y
  change F.graph.Adj x y ↔ CycleEdge (none :: p.map some) x y ∨
    ∃ c ∈ qs, CycleEdge (c.map some) x y
  constructor
  · intro hxy
    by_cases hx : x ∈ C₀.supp
    · exact Or.inl (hform' ▸ (factor_cycle_edges F hl₀ ((hmem₀ x).mpr hx) y).mp hxy)
    · have hxnone : x ≠ none := by intro he; subst x; exact hx rfl
      cases x with
      | none => exact (hxnone rfl).elim
      | some v =>
        let C : T := ⟨F.graph.connectedComponentMk (some v), hx⟩
        have hvc : some v ∈ (q C).map some := by
          exact List.mem_map.mpr ⟨v, (hmem C v).mpr rfl, rfl⟩
        exact Or.inr ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩,
          (factor_cycle_edges F (hq C) hvc y).mp hxy⟩
  · rintro (h | ⟨c, hc, he⟩)
    · have h' : CycleEdge l₀ x y := hform'.symm ▸ h
      exact (factor_cycle_edges F hl₀ (cycleEdge_mem h').1 y).mpr h'
    · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      exact (factor_cycle_edges F (hq C) (cycleEdge_mem he).1 y).mpr he

-- Setup construction: sec1_foundations.tex:28–37.
theorem setup_exists (h : Counterexample G) : Nonempty (Setup G) := by
  obtain ⟨F, hF⟩ := TwoFactor.exists_minimum
    (factor_exists h.1 h.2.1 (h.2.2.1.trans (Nat.add_le_add_right h.2.1 2)))
  obtain ⟨C, hlong, hedges⟩ := cover_with_factor_edges F
  have hres : C.cycles ≠ [] := by
    intro he
    apply h.2.2.2
    apply spanning_pathList_traceable C.path_valid
    intro v
    simpa [he] using C.spanning v
  exact ⟨⟨h, F, hF, C, hlong, hres, hedges⟩⟩

end K3
