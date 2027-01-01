import PrescribedPaths.FanRoutes

open SimpleGraph Finset Wow190
namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {ι : Type} [DecidableEq ι]

private theorem extend_conn {G : SimpleGraph V} {B : Finset V} {x y : V}
    (hc : (G.induce (B : Set V)).Connected) (hx : x ∈ B) (e : G.Adj x y) :
    (G.induce (↑(insert y B) : Set V)).Connected := by
  have h := connected_induce_union (K3.singleton_tree (G := G) y).connected.preconnected
    hc.preconnected (show y ∈ (({y} : Finset V) : Set V) from mem_singleton_self _)
    (show x ∈ (B : Set V) from hx) e.symm
  rwa [← Finset.coe_union,singleton_union] at h

/-- Grow disjoint connected seeds inside Y until their union is closed
    under adjacency within Y. Components without a seed may stay uncovered. -/
theorem domains (G : SimpleGraph V) (I : Finset ι) (D : ι → Finset V) (Y : Finset V)
    (sub : ∀ i ∈ I, D i ⊆ Y)
    (conn : ∀ i ∈ I, (G.induce (D i : Set V)).Connected)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) :
    ∃ H : ι → Finset V, (∀ i ∈ I, D i ⊆ H i) ∧ (∀ i ∈ I, H i ⊆ Y) ∧
      (∀ i ∈ I, (G.induce (H i : Set V)).Connected) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (H i) (H j)) ∧
      ∀ i ∈ I, ∀ x ∈ H i, ∀ y ∈ Y, G.Adj x y → ∃ j ∈ I, y ∈ H j := by
  generalize hn : (Y \ I.biUnion D).card = n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases closed : ∀ i ∈ I, ∀ x ∈ D i, ∀ y ∈ Y, G.Adj x y → ∃ j ∈ I, y ∈ D j
    · exact ⟨D,fun _ _ => Subset.rfl,sub,conn,dis,closed⟩
    push Not at closed
    obtain ⟨i,hi,x,hx,y,hy,e,fresh⟩ := closed
    let E := fun j => if j = i then insert y (D j) else D j
    have at_i : E i = insert y (D i) := by simp [E]
    have away (j : ι) (neq : j ≠ i) : E j = D j := by simp [E,neq]
    have grow (j : ι) : D j ⊆ E j := by
      by_cases h : j = i
      · subst j
        rw [at_i]
        exact subset_insert _ _
      rw [away _ h]
    have subE : ∀ j ∈ I, E j ⊆ Y := by
      intro j hj
      by_cases h : j = i
      · subst j
        rw [at_i]
        exact insert_subset hy (sub _ hi)
      rw [away _ h]
      exact sub _ hj
    have connE : ∀ j ∈ I, (G.induce (E j : Set V)).Connected := by
      intro j hj
      by_cases h : j = i
      · subst j
        rw [at_i]
        exact extend_conn (conn _ hi) hx e
      rw [away _ h]
      exact conn _ hj
    have disE : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (E j) (E k) := by
      intro j hj k hk jk
      by_cases ji : j = i
      · subst j
        rw [at_i,away _ jk.symm]
        exact disjoint_insert_left.mpr ⟨fresh _ hk,dis _ hi _ hk jk⟩
      rw [away _ ji]
      by_cases ki : k = i
      · subst k
        rw [at_i]
        exact disjoint_insert_right.mpr ⟨fresh _ hj,dis _ hj _ hi jk⟩
      rw [away _ ki]
      exact dis _ hj _ hk jk
    have smaller : Y \ I.biUnion E ⊂ Y \ I.biUnion D := by
      constructor
      · intro v hv
        obtain ⟨hY,hE⟩ := mem_sdiff.mp hv
        refine mem_sdiff.mpr ⟨hY,?_⟩
        intro hD
        obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp hD
        exact hE (mem_biUnion.mpr ⟨j,hj,grow j hv'⟩)
      intro inc
      have free : y ∉ I.biUnion D := by
        intro h
        obtain ⟨j,hj,h'⟩ := mem_biUnion.mp h
        exact fresh j hj h'
      exact (mem_sdiff.mp (inc (mem_sdiff.mpr ⟨hy,free⟩))).2
        (mem_biUnion.mpr ⟨i,hi,by rw [at_i]; exact mem_insert_self ..⟩)
    obtain ⟨H,ext,rest⟩ := ih _ ((card_lt_card smaller).trans_eq hn) E subE connE disE rfl
    exact ⟨H,fun j hj => (grow j).trans (ext j hj),rest⟩

/-- Follow a path inside D up to, but excluding, its first vertex in T.
    If the first neighbour already lies in T, the route consists of x. -/
theorem towards (G : SimpleGraph V) {D T : Finset V} {x : V}
    (hd : (G.induce (D : Set V)).Connected) (sub : T ⊆ D) (ne : T.Nonempty)
    (touch : Hits G x D) (out : x ∉ D) :
    ∃ P : Finset V, x ∈ P ∧ P ⊆ insert x (D \ T) ∧
      ∃ y z, Six.Route G P x y ∧ z ∈ T ∧ G.Adj y z := by
  obtain ⟨a,ha,e⟩ := touch
  obtain ⟨b,hb⟩ := ne
  obtain ⟨p,n,line,inside,h0,hn⟩ := exterior_line hd ha (sub hb)
  have ex : ∃ i, i ≤ n ∧ p i ∈ T := ⟨n,le_rfl,hn.symm ▸ hb⟩
  have spec := Nat.find_spec ex
  cases h : Nat.find ex with
  | zero =>
    rw [h,h0] at spec
    exact ⟨{x},mem_singleton_self _,singleton_subset_iff.mpr (mem_insert_self ..),
      x,a,.one G x,spec.2,e⟩
  | succ j =>
    rw [h] at spec
    have lt : j < n := spec.1
    have inc : block p 0 j ⊆ D \ T := by
      intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      have kj := (mem_Icc.mp hk).2
      have kn := kj.trans lt.le
      exact mem_sdiff.mpr ⟨inside k kn,fun g =>
        Nat.find_min ex (show k < Nat.find ex by rw [h]; omega) ⟨kn,g⟩⟩
    have fresh : x ∉ block p 0 j := fun hm => out (mem_sdiff.mp (inc hm)).1
    have route := (block_route line (Nat.zero_le j) lt.le).before fresh
      (show G.Adj x (p 0) by rwa [h0])
    exact ⟨_,route.first,insert_subset_insert x inc,_,_,route,spec.2,line.adj j lt⟩

/-- The vertices of a route induce a connected subgraph. -/
theorem route_conn [Fintype V] {G : SimpleGraph V} {D : Finset V} {x y : V}
    (p : Six.Route G D x y) : (G.induce (D : Set V)).Connected := by
  obtain ⟨q,hq,rfl,_,_⟩ := p
  exact K3.shortfall_path_connected hq

end Wow199.Fan
