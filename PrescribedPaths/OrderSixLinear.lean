import PrescribedPaths.K3.ClosurePaths
import PrescribedPaths.Reduction
import PrescribedPaths.Frontier
import PrescribedPaths.Thin
import PrescribedPaths.Beyond
import Mathlib.Combinatorics.Hall.Finite

/- OrderSixPath -/
section
open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {A T C D : Finset V}
  {x y : V}

/-- A traversal of two parts which starts in the first and ends in the second. -/
def Segment (F : SimpleGraph V) (A T : Finset V) : Prop :=
  ∃ q : List V, K3.PathList F q ∧ q.toFinset = A ∪ T ∧
    (∃ x ∈ A, q.head? = some x) ∧ ∃ y ∈ T, q.getLast? = some y

theorem Segment.pair (e : F.Adj x y) : Segment F {x} {y} := by
  refine ⟨[x,y],⟨by simp,by simp [e.ne],by simp [e]⟩,by simp,
    ⟨x,mem_singleton_self _,rfl⟩,y,mem_singleton_self _,rfl⟩

theorem Segment.single (F : SimpleGraph V) (y : V) : Segment F {y} {y} := by
  exact ⟨[y],⟨by simp,by simp,by simp⟩,by simp,
    ⟨y,mem_singleton_self _,rfl⟩,y,mem_singleton_self _,rfl⟩

theorem Segment.join (ha : Segment F A T) (hc : Segment F C D)
    (hd : Disjoint (A ∪ T) (C ∪ D))
    (hcross : ∀ z ∈ C, ∀ v ∈ T, F.Adj z v) :
    Segment F (A ∪ C) (T ∪ D) := by
  obtain ⟨p,hp,he,⟨a,hA,ha⟩,b,hB,hb⟩ := ha
  obtain ⟨q,hq,hf,⟨c,hC,hc⟩,d,hD,hd'⟩ := hc
  have dis : Disjoint p.toFinset q.toFinset := by rwa [he,hf]
  refine ⟨p ++ q, K3.pathList_append hp hq dis hb hc (hcross c hC b hB).symm, ?_,
    ⟨a,mem_union_left _ hA,?_⟩, d,mem_union_right _ hD, ?_⟩
  · rw [List.toFinset_append,he,hf]
    ac_rfl
  · rw [List.head?_append,ha]
    rfl
  rw [List.getLast?_append,hd']
  rfl

/-- Place one prescribed adjacent pair first. The remaining rows may
    follow in any order when each is complete to the column set. -/
theorem weave (hd : Disjoint A T) (he : A.card = T.card)
    (hx : x ∈ A) (hy : y ∈ T) (e : F.Adj x y)
    (h : ∀ z ∈ A, z ≠ x → ∀ v ∈ T, F.Adj z v) : Segment F A T := by
  induction A using Finset.strongInductionOn generalizing T x y with
  | _ A ih =>
    have eq : (A.erase x).card = (T.erase y).card := by
      rw [card_erase_of_mem hx,card_erase_of_mem hy,he]
    by_cases ha : (A.erase x).Nonempty
    · have ht := card_pos.mp (eq ▸ card_pos.mpr ha : 0 < (T.erase y).card)
      obtain ⟨a,hA⟩ := ha
      obtain ⟨b,hB⟩ := ht
      have full : ∀ z ∈ A.erase x, ∀ v ∈ T, F.Adj z v := by
        intro z hz
        exact h z (mem_erase.mp hz).2 (mem_erase.mp hz).1
      have hs := ih (A.erase x) (erase_ssubset hx)
        ((hd.mono_left (erase_subset _ _)).mono_right (erase_subset _ _)) eq hA hB
        (full a hA b (mem_erase.mp hB).2)
        (fun z hz _ v hv => full z hz v (mem_erase.mp hv).2)
      have dis : Disjoint ({x} ∪ {y} : Finset V) (A.erase x ∪ T.erase y) := by
        refine Finset.disjoint_left.mpr ?_
        intro v hv hmem
        rcases mem_union.mp hv with hv' | hv' <;> rw [mem_singleton] at hv' <;> subst v
        · rcases mem_union.mp hmem with h₁ | h₂
          · exact (mem_erase.mp h₁).1 rfl
          exact Finset.disjoint_left.mp hd hx (mem_erase.mp h₂).2
        rcases mem_union.mp hmem with h₁ | h₂
        · exact Finset.disjoint_left.mp hd (mem_erase.mp h₁).2 hy
        exact (mem_erase.mp h₂).1 rfl
      have res := (Segment.pair e).join hs dis (fun z hz v hv =>
        full z hz v ((mem_singleton.mp hv).symm ▸ hy))
      rwa [singleton_union, singleton_union, insert_erase hx, insert_erase hy] at res
    have hA : A.erase x = ∅ := not_nonempty_iff_eq_empty.mp ha
    have hT : T.erase y = ∅ := card_eq_zero.mp (by rw [← eq,hA,card_empty])
    have eqA := insert_erase hx
    have eqT := insert_erase hy
    rw [hA, insert_empty_eq] at eqA
    rw [hT, insert_empty_eq] at eqT
    rw [← eqA,← eqT]
    exact Segment.pair e

theorem alternating (hd : Disjoint A T) (he : A.card = T.card) (ha : A.Nonempty)
    (h : ∀ z ∈ A, ∀ v ∈ T, F.Adj z v) : Segment F A T := by
  obtain ⟨y,hy⟩ := card_pos.mp (he ▸ card_pos.mpr ha : 0 < T.card)
  obtain ⟨x,hx⟩ := ha
  exact weave hd he hx hy (h x hx y hy) (fun z hz _ => h z hz)

theorem Segment.spans [Fintype V] (h : Segment F A T) (hs : A ∪ T = univ) : Trace F := by
  obtain ⟨q,hq,he,_⟩ := h
  apply K3.spanning_pathList_traceable hq
  intro v
  exact List.mem_toFinset.mp (by rw [he,hs]; exact mem_univ _)

theorem alternate_extra [Fintype V] (hd : Disjoint A T) (he : A.card+1 = T.card)
    (ha : A.Nonempty) (h : ∀ z ∈ A, ∀ v ∈ T, F.Adj z v)
    (hs : A ∪ T = univ) : Trace F := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
  have eq : A.card = (T.erase y).card := by rw [card_erase_of_mem hy]; omega
  have hq := alternating (hd.mono_right (erase_subset _ _)) eq ha
    (fun z hz v hv => h z hz v (mem_erase.mp hv).2)
  have dis : Disjoint ({y} ∪ {y} : Finset V) (A ∪ T.erase y) := by
    rw [union_idempotent, disjoint_singleton_left, mem_union]
    exact not_or.mpr ⟨fun h' => Finset.disjoint_left.mp hd h' hy, notMem_erase _ _⟩
  apply ((Segment.single F y).join hq dis (fun z hz v hv =>
    h z hz v ((mem_singleton.mp hv).symm ▸ hy))).spans
  rw [singleton_union, singleton_union, insert_erase hy, insert_union,
    hs, insert_eq_of_mem (mem_univ _)]

end Wow199.Six

end

/- OrderSixBounds -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Six

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {k m : ℕ} {I B W : Finset V} {x y : V}

/-- A nontraceable graph satisfying the two bounds has an independent set
    with at least k+3 vertices. Take one of maximum size so that it dominates. -/
theorem large_set [DecidableRel G.Adj] (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hn : ¬Trace G) :
    ∃ I : Finset V, Stable G I ∧ k+3 ≤ I.card ∧
      ∀ x ∉ I, ∃ y ∈ I, G.Adj x y := by
  classical
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  obtain ⟨u,ho⟩ : ∃ u, ¬On p n u := by
    by_contra! h
    exact hn (hp.toLine.ham h)
  obtain ⟨R,S,Y,L,H,d⟩ := necessary_piece hp ho hk hs ht
  obtain ⟨J,hJ,hj⟩ := d.extra_global hp (end_three hc hk hs ht hp ho)
  let C := univ.filter (Stable G)
  have hjC : J ∈ C := mem_filter.mpr ⟨mem_univ _, hJ⟩
  obtain ⟨I,hI,hmax⟩ := C.exists_max_image Finset.card ⟨J,hjC⟩
  have hi := (mem_filter.mp hI).2
  refine ⟨I,hi,hj.trans (hmax _ hjC),?_⟩
  intro x hx
  by_contra! h
  have hs' : Stable G (insert x I) := by
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl | h₁ <;> rcases mem_insert.mp hb with rfl | h₂
    · exact e.ne rfl
    · exact h b h₂ e
    · exact h a h₁ e.symm
    exact hi _ h₁ _ h₂ e
  have hle := hmax (insert x I) (mem_filter.mpr ⟨mem_univ _, hs'⟩)
  rw [card_insert_of_notMem hx] at hle
  omega

/-- The total number of cross edges is at least k times the column count. -/
theorem count [DecidableRel G.Adj] (hi : Stable G I) (hs : CutBound G k) :
    I.card * k ≤ ∑ x ∈ Iᶜ, (I.filter (G.Adj x)).card := by
  calc
    I.card * k = ∑ _y ∈ I, k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ y ∈ I, ((Iᶜ).filter (fun x => G.Adj x y)).card := by
      apply sum_le_sum
      intro y hy
      have eq : (Iᶜ).filter (fun x => G.Adj x y) = G.neighborFinset y := by
        ext x
        rw [mem_filter, mem_compl, mem_neighborFinset, adj_comm]
        exact ⟨And.right, fun e => ⟨fun hx => hi _ hy _ hx e, e⟩⟩
      rw [eq, card_neighborFinset_eq_degree]
      exact hs.degree y
    _ = _ := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      (s := Iᶜ) (t := I)).symm

omit [Fintype V] in
theorem star_cap [DecidableRel G.Adj] (hi : Stable G I) (ht : TreeBound G k) (x : V) :
    (I.filter (G.Adj x)).card ≤ k+1 := by
  let A := I.filter (G.Adj x)
  have sub : A ⊆ I := filter_subset _ _
  have hx : x ∉ A := fun h => (mem_filter.mp h).2.ne rfl
  have stable : Stable G A := fun a ha b hb => hi a (sub ha) b (sub hb)
  have h := ht _ (star_of_stable hx stable (fun _ h => (mem_filter.mp h).2.symm)).tree
  rw [card_insert_of_notMem hx] at h
  change A.card ≤ _
  omega

omit [Fintype V] [DecidableEq V] in
private theorem cost_sum {U T : Finset V} [DecidablePred (· ∈ T)] (hs : T ⊆ U) (m : ℕ) :
    (∑ x ∈ U, if x ∈ T then m else 0) = T.card * m := by
  rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, Nat.nsmul_eq_mul]

/-- A row in B loses at least k+1-m of the star bound. Rows in W lose
    one further unit. Count in the original graph, using the enlarged
    graph only for the upper bounds on these rows. -/
theorem budget [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k) (hle : G ≤ F)
    (hb : B ⊆ Iᶜ) (hw : W ⊆ B) (hm : m ≤ k+1)
    (hrow : ∀ x ∈ B, (I.filter (F.Adj x)).card ≤ m)
    (hsmall : ∀ x ∈ W, (I.filter (F.Adj x)).card < m) :
    I.card*k + B.card*(k+1-m) + W.card ≤ (Iᶜ).card*(k+1) := by
  have point : ∀ x ∈ Iᶜ, (I.filter (G.Adj x)).card +
      (if x ∈ B then k+1-m else 0) + (if x ∈ W then 1 else 0) ≤ k+1 := by
    intro x _
    have hl : (I.filter (G.Adj x)).card ≤ (I.filter (F.Adj x)).card :=
      card_le_card (fun _ h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1, hle (mem_filter.mp h).2⟩)
    by_cases h : x ∈ W
    · rw [ite_eq_left h, ite_eq_left (hw h)]
      have := hsmall x h
      omega
    rw [ite_eq_right h, Nat.add_zero]
    split
    next h' => have := hrow x h'; omega
    next => simpa using star_cap hi ht x
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, cost_sum hb, cost_sum (hw.trans hb),
    Nat.mul_one, sum_const, Nat.nsmul_eq_mul] at h
  exact (Nat.add_le_add_right (Nat.add_le_add_right (count hi hs) _) _).trans h

/-- A stable set of size at least k+3 can exceed its complement by
    at most one at the order in question. -/
theorem sizes [DecidableRel G.Adj] (hi : Stable G I) (hs : CutBound G k)
    (ht : TreeBound G k) (hk : 4 ≤ k) (hl : k+3 ≤ I.card)
    (hn : Fintype.card V ≤ 2*k+6) :
    (I.card = k+3 ∧ (Iᶜ).card = k+3) ∨ (I.card = k+3 ∧ (Iᶜ).card = k+2) := by
  have hc := Finset.card_compl_add_card I
  have hupper : I.card ≤ (Iᶜ).card + 1 := by
    by_contra! h
    have hsum : ((Iᶜ).card+2)*k ≤ (Iᶜ).card*(k+1) := by
      refine (Nat.mul_le_mul_right k h).trans ((count hi hs).trans ?_)
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun x _ => star_cap hi ht x)
    rw [Nat.add_mul, Nat.mul_succ] at hsum
    omega
  omega

end Wow199.Six

end

/- OrderSixRows -/
section
open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {k m : ℕ} {I : Finset V} {x y z : V}

/-- Rows outside I which are still incomplete in the enlarged graph. -/
noncomputable def bad (F : SimpleGraph V) (I : Finset V) : Finset V := by
  classical
  exact (Iᶜ).filter fun x => ∃ y ∈ I, ¬F.Adj x y

theorem mem_bad : x ∈ bad F I ↔ x ∉ I ∧ ∃ y ∈ I, ¬F.Adj x y := by
  classical
  rw [bad, mem_filter, mem_compl]

theorem bad_sub : bad F I ⊆ Iᶜ :=
  fun _ hx => mem_compl.mpr (mem_bad.mp hx).1

theorem complete (hx : x ∈ Iᶜ \ bad F I) (hy : y ∈ I) : F.Adj x y := by
  obtain ⟨hx',h⟩ := mem_sdiff.mp hx
  exact by_contra fun hn => h (mem_bad.mpr ⟨mem_compl.mp hx', y, hy, hn⟩)

variable [DecidableRel F.Adj]

theorem full_neighbors (hy : y ∈ I) : Iᶜ \ bad F I ⊆ F.neighborFinset y :=
  fun _ hx => (mem_neighborFinset ..).mpr (complete hx hy).symm

theorem row_le (hc : CrossClosed F I) (hx : x ∈ bad F I) :
    (I.filter (F.Adj x)).card ≤ (bad F I).card := by
  obtain ⟨hx',y,hy,hxy⟩ := mem_bad.mp hx
  have h := hc.bound hx' hy hxy
  have hn := card_le_card (full_neighbors (F := F) hy)
  rw [card_neighborFinset_eq_degree] at hn
  have := card_sdiff_add_card_eq_card (bad_sub (I := I) (F := F))
  omega

/-- A row of maximum possible size in the incomplete part contains all
    other incomplete rows. A missing column already sees every full row. -/
theorem contains (hc : CrossClosed F I) (hx : x ∈ bad F I)
    (he : (I.filter (F.Adj x)).card = (bad F I).card) (hz : z ∈ bad F I)
    (hy : y ∈ I) (e : F.Adj z y) : F.Adj x y := by
  by_contra hn
  have h := hc.bound (mem_bad.mp hx).1 hy hn
  have hs := card_sdiff_add_card_eq_card (bad_sub (I := I) (F := F))
  have eq : Iᶜ \ bad F I = F.neighborFinset y := by
    apply eq_of_subset_of_card_le (full_neighbors hy)
    rw [card_neighborFinset_eq_degree]
    omega
  have hm : z ∈ Iᶜ \ bad F I := eq.symm ▸ (mem_neighborFinset ..).mpr e.symm
  exact (mem_sdiff.mp hm).2 hz

/-- If all but at most one incomplete row have size b, choose the
    exceptional row first and a column adjacent to it. Every remaining
    incomplete row sees this entire set of b columns. -/
theorem common_columns (hc : CrossClosed F I)
    (hit : ∀ x ∉ I, ∃ y ∈ I, F.Adj x y) (hb : (bad F I).Nonempty)
    (hw : ((bad F I).filter fun x => (I.filter (F.Adj x)).card < (bad F I).card).card ≤ 1) :
    ∃ x ∈ bad F I, ∃ T ⊆ I, T.card = (bad F I).card ∧
      (∃ y ∈ T, F.Adj x y) ∧ ∀ z ∈ bad F I, z ≠ x → ∀ y ∈ T, F.Adj z y := by
  let B := bad F I
  let W := B.filter fun x => (I.filter (F.Adj x)).card < B.card
  obtain ⟨x,hx,h⟩ : ∃ x ∈ B, ∀ z ∈ W, z = x := by
    by_cases ht : W.Nonempty
    · obtain ⟨x,hx⟩ := ht
      exact ⟨x,(mem_filter.mp hx).1,fun z hz => card_le_one.mp hw z hz x hx⟩
    obtain ⟨x,hx⟩ := hb
    exact ⟨x,hx,fun z hz => (ht ⟨z,hz⟩).elim⟩
  have full : ∀ z ∈ B, z ≠ x → (I.filter (F.Adj z)).card = B.card := by
    intro z hz hn
    exact le_antisymm (row_le hc hz)
      (le_of_not_gt fun ht => hn (h z (mem_filter.mpr ⟨hz,ht⟩)))
  obtain ⟨y,hy,ex⟩ := hit x (mem_bad.mp hx).1
  by_cases ht : ∃ z ∈ B, z ≠ x
  · obtain ⟨z,hz,hne⟩ := ht
    have eq := full z hz hne
    refine ⟨x,hx,I.filter (F.Adj z),filter_subset _ _,eq,
      ⟨y,mem_filter.mpr ⟨hy,contains hc hz eq hx hy ex⟩,ex⟩,?_⟩
    intro a ha hn b hmem
    obtain ⟨hb,e⟩ := mem_filter.mp hmem
    exact contains hc ha (full a ha hn) hz hb e
  have eq : B = {x} := by
    exact Subset.antisymm (fun z hz => mem_singleton.mpr
      (by_contra fun hne => ht ⟨z,hz,hne⟩)) (singleton_subset_iff.mpr hx)
  exact ⟨x,hx,{y}, singleton_subset_iff.mpr hy,
    by change _ = B.card; simp only [eq, card_singleton], ⟨y,mem_singleton_self _,ex⟩,
    fun z hz hn => (ht ⟨z,hz,hn⟩).elim⟩

variable [DecidableRel G.Adj]

theorem small_row (hc : CrossClosed F I) (hs : CutBound G k) (hle : G ≤ F)
    (hx : x ∈ bad F I) : (I.filter (F.Adj x)).card + k ≤ (Iᶜ).card := by
  obtain ⟨hx',y,hy,hxy⟩ := mem_bad.mp hx
  have hsub : G.neighborFinset y ⊆ F.neighborFinset y :=
    fun _ h => (mem_neighborFinset ..).mpr (hle (Wow190.edge h))
  have h := card_le_card hsub
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h
  exact (Nat.add_le_add_left ((hs.degree y).trans h) _).trans (hc.bound hx' hy hxy)

/-- With one more column than row there are not enough missing incidences
    in the original graph to leave even one incomplete row. -/
theorem no_bad (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hk : 4 ≤ k)
    (htot : I.card = k+3) (hsz : (Iᶜ).card = k+2) : bad F I = ∅ := by
  have hc' := budget hi hs ht hle (bad_sub (F := F)) (empty_subset _) (m := 2) (by omega)
    (fun _ hx => by have := small_row hc hs hle hx; omega) (by simp)
  rw [htot, hsz, Nat.mul_succ, Nat.add_mul, Nat.add_mul, card_empty] at hc'
  by_contra hn
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  have h := Nat.mul_le_mul_right (k+1-2) (show 1 ≤ (bad F I).card from hpos)
  omega

/-- With equal part sizes, b ≤ 3. If b is two or three, the count
    permits at most one missing entry from the row bound b. -/
theorem almost_full (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hk : 4 ≤ k)
    (htot : I.card = k+3) (hsz : (Iᶜ).card = k+3) :
    (bad F I).card ≤ 3 ∧
      ((bad F I).filter fun x => (I.filter (F.Adj x)).card < (bad F I).card).card ≤ 1 := by
  let B := bad F I
  have hb : B.card ≤ 3 := by
    have h := budget hi hs ht hle (bad_sub (F := F)) (empty_subset _) (m := 3) (by omega)
      (fun _ hx => by have := small_row hc hs hle hx; omega) (by simp)
    rw [htot, hsz, Nat.mul_succ, card_empty] at h
    by_contra! hge
    have h' := Nat.mul_le_mul_right (k+1-3) (show 4 ≤ B.card from hge)
    change (bad F I).card ≥ 4 at hge
    unfold B at h'
    omega
  refine ⟨hb,?_⟩
  let W := B.filter fun x => (I.filter (F.Adj x)).card < B.card
  have sub : W ⊆ B := filter_subset _ _
  have h := budget hi hs ht hle (bad_sub (F := F)) sub (m := B.card) (by omega)
    (fun _ hx => row_le hc hx) (fun _ hx => (mem_filter.mp hx).2)
  rw [htot, hsz, Nat.mul_succ] at h
  change W.card ≤ 1
  change (k+3)*k + B.card*(k+1-B.card) + W.card ≤ (k+3)*k + (k+3) at h
  rcases (show B.card ≤ 1 ∨ B.card = 2 ∨ B.card = 3 by omega) with hle' | he | he
  · exact (card_le_card sub).trans hle'
  · rw [he] at h
    omega
  rw [he] at h
  omega

end Wow199.Six

end

/- OrderSixCover -/
section
/- Path covers with an explicit set of initial vertices. Successive
   longest paths have independent starts. Splitting a path increases
   the number of parts one at a time. -/

open SimpleGraph Finset Wow190
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {T U W J : Finset V}
  {x y z v : V}

def Route (F : SimpleGraph V) (T : Finset V) (x y : V) : Prop :=
  ∃ q : List V, K3.PathList F q ∧ q.toFinset = T ∧ q.head? = some x ∧ q.getLast? = some y

namespace Route

theorem one (F : SimpleGraph V) (x : V) : Route F {x} x x :=
  ⟨[x],⟨by simp,by simp,by simp⟩,by simp,rfl,rfl⟩

theorem first (h : Route F T x y) : x ∈ T := by
  obtain ⟨q,_,rfl,he,_⟩ := h
  exact List.mem_toFinset.mpr (List.mem_of_mem_head? (by simp [he]))

theorem last (h : Route F T x y) : y ∈ T := by
  obtain ⟨q,_,rfl,_,he⟩ := h
  exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simp [he]))

theorem join (h : Route F T x y) (h' : Route F U z v) (hd : Disjoint T U)
    (e : F.Adj y z) : Route F (T ∪ U) x v := by
  obtain ⟨p,hp,rfl,ha,hb⟩ := h
  obtain ⟨q,hq,rfl,hc,hd'⟩ := h'
  exact ⟨p ++ q,K3.pathList_append hp hq hd hb hc e,List.toFinset_append,
    by rw [List.head?_append,ha]; rfl, by rw [List.getLast?_append,hd']; rfl⟩

theorem peel (h : Route F T x y) (ht : 1 < T.card) :
    ∃ z, Route F (T.erase x) z y := by
  obtain ⟨q,hq,rfl,hx,hy⟩ := h
  rcases q with _ | ⟨a,q⟩
  · exact (hq.1 rfl).elim
  have ha : a = x := Option.some.inj hx
  subst a
  have hmem : x ∉ q.toFinset := mt List.mem_toFinset.mp (List.nodup_cons.mp hq.2.1).1
  have eq : (x :: q).toFinset.erase x = q.toFinset := by simp [hmem]
  rw [eq]
  rcases q with _ | ⟨z,q⟩
  · simp at ht
  exact ⟨z,z :: q, ⟨by simp, hq.2.1.tail,hq.2.2.tail⟩,rfl,rfl,hy⟩

theorem trace [Fintype V] (h : Route F univ x y) : Trace F := by
  obtain ⟨q,hq,he,_⟩ := h
  exact K3.spanning_pathList_traceable hq (fun _ => List.mem_toFinset.mp (by rw [he]; simp))

end Route

inductive Pack (F : SimpleGraph V) : Finset V → Finset V → Prop where
  | nil : Pack F ∅ ∅
  | cons {T U J : Finset V} {x y : V} (ht : Route F T x y)
      (hu : Pack F U J) (hd : Disjoint T U) : Pack F (T ∪ U) (insert x J)

namespace Pack

theorem sub (h : Pack F U J) : J ⊆ U := by
  induction h with
  | nil => exact Subset.rfl
  | cons ht _ _ ih => exact insert_subset (mem_union_left _ ht.first) (ih.trans subset_union_right)

theorem zero (h : Pack F U J) (hj : J.card = 0) : U = ∅ := by
  cases h with
  | nil => rfl
  | @cons T W J x y _ _ _ =>
    have hpos := card_pos.mpr (show (insert x J).Nonempty from ⟨x,mem_insert_self ..⟩)
    omega

theorem singletons (F : SimpleGraph V) (U : Finset V) : Pack F U U := by
  induction U using Finset.induction_on with
  | empty => exact .nil
  | @insert x U hx ih =>
    rw [← singleton_union]
    simpa only [singleton_union] using Pack.cons (Route.one F x) ih (disjoint_singleton_left.mpr hx)

/-- In a longest path within U, no point of the rest sees its first point. -/
theorem take_route (F : SimpleGraph V) (h : U.Nonempty) :
    ∃ T ⊆ U, ∃ x y, Route F T x y ∧ ∀ v ∈ U \ T, ¬F.Adj x v := by
  obtain ⟨a,ha⟩ := h
  let W := (U : Set V)
  obtain ⟨p,n,hp⟩ := Long.exists_path (F.induce W) ⟨a,ha⟩
  let f := fun i => (p i).val
  have line : Line F f n :=
    ⟨fun _ _ i j he => hp.inj i j (Subtype.ext he), fun i hi => hp.adj i hi⟩
  obtain ⟨q,hq,hx,hm⟩ := list_of_line line
  have sub : q.toFinset ⊆ U := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := (hm u).mp (List.mem_toFinset.mp hu)
    exact (p i).property
  refine ⟨q.toFinset,sub,f 0,q.getLast hq.1,⟨q,hq,rfl,hx,List.getLast?_eq_some_getLast hq.1⟩,?_⟩
  intro v hv e
  obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
  have ev : (F.induce W).Adj (p 0) ⟨v,hv'⟩ := e
  obtain ⟨i,hi,he⟩ := hp.head_on ev
  exact hn (List.mem_toFinset.mpr ((hm v).mpr ⟨i,hi,congrArg Subtype.val he⟩))

theorem independent (F : SimpleGraph V) (U : Finset V) :
    ∃ J, Pack F U J ∧ Stable F J := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,.nil,by simp [Stable]⟩
    obtain ⟨T,ht,x,y,hr,hm⟩ := take_route F hn
    have lt : U \ T ⊂ U := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ht hr.first))).2 hr.first⟩
    obtain ⟨J,hJ,hstab⟩ := ih _ lt
    refine ⟨insert x J, ?_, ?_⟩
    · have h := Pack.cons hr hJ disjoint_sdiff
      rwa [union_sdiff_of_subset ht] at h
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact e.ne rfl
    · exact hm b (hJ.sub hb') e
    · exact hm a (hJ.sub ha') e.symm
    exact hstab a ha' b hb' e

theorem split (h : Pack F U J) (hlt : J.card < U.card) :
    ∃ K, Pack F U K ∧ K.card = J.card+1 := by
  induction h with
  | nil => exact (lt_irrefl _ hlt).elim
  | @cons T W J x y ht hw hd ih =>
    have hx : x ∉ J := fun hm => Finset.disjoint_left.mp hd ht.first (hw.sub hm)
    rw [card_union_of_disjoint hd,card_insert_of_notMem hx] at hlt
    rw [card_insert_of_notMem hx]
    by_cases hsmall : J.card < W.card
    · obtain ⟨K,hk,he⟩ := ih hsmall
      have hn : x ∉ K := fun hm => Finset.disjoint_left.mp hd ht.first (hk.sub hm)
      exact ⟨_,.cons ht hk hd,by rw [card_insert_of_notMem hn,he]⟩
    obtain ⟨z,hz⟩ := ht.peel (by omega)
    have hzJ : z ∉ J := fun hm =>
      Finset.disjoint_left.mp hd (mem_erase.mp hz.first).2 (hw.sub hm)
    have hx' : x ∉ insert z J := fun h' =>
      (mem_insert.mp h').elim (mem_erase.mp hz.first).1.symm hx
    have htail := Pack.cons hz hw (hd.mono_left (erase_subset _ _))
    have hxW : x ∉ W := Finset.disjoint_left.mp hd ht.first
    have hnew := Pack.cons (Route.one F x) htail
      (disjoint_singleton_left.mpr (show x ∉ T.erase x ∪ W by simp [hxW]))
    rw [singleton_union, ← insert_union, insert_erase ht.first] at hnew
    exact ⟨_,hnew,by rw [card_insert_of_notMem hx',card_insert_of_notMem hzJ]⟩

theorem resize (h : Pack F U J) {m : ℕ} (hmin : J.card ≤ m) (hmax : m ≤ U.card) :
    ∃ K, Pack F U K ∧ K.card = m := by
  induction m, hmin using Nat.le_induction with
  | base => exact ⟨J,h,rfl⟩
  | succ m _ ih =>
    obtain ⟨K,hk,he⟩ := ih (by omega)
    obtain ⟨L,hl,he'⟩ := hk.split (by omega)
    exact ⟨L,hl,by omega⟩

end Pack
end Wow199.Six

end

/- OrderSixMatch -/
section
open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {U J I : Finset V}
  {x : V}

/-- An independent set disjoint from a maximum independent set can be
    matched into it. Otherwise its deficient subset improves the maximum. -/
theorem match_heads (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hi : Stable F I) (hj : Stable F J) (hd : Disjoint J I) :
    ∃ f : V → V, Set.InjOn f (J : Set V) ∧ ∀ z ∈ J, f z ∈ I ∧ F.Adj z (f z) := by
  classical
  let S := fun z : (J : Set V) => I.filter (F.Adj z.val)
  have hall : ∀ L : Finset (J : Set V), L.card ≤ (L.biUnion S).card := by
    intro L
    let A := L.image Subtype.val
    let N := L.biUnion S
    have sub : A ⊆ J := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      exact z.property
    have subN : N ⊆ I := by
      intro v hv
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hz).1
    have sep : ∀ a ∈ A, ∀ b ∈ I \ N, ¬F.Adj a b := by
      intro a ha b hb e
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨hb',hn⟩ := mem_sdiff.mp hb
      exact hn (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hb',e⟩⟩)
    have bound := hmax (A ∪ (I \ N)) (by
      intro a ha b hb e
      rcases mem_union.mp ha with ha' | ha' <;> rcases mem_union.mp hb with hb' | hb'
      · exact hj _ (sub ha') _ (sub hb') e
      · exact sep a ha' b hb' e
      · exact sep b hb' a ha' e.symm
      exact hi a (mem_sdiff.mp ha').1 b (mem_sdiff.mp hb').1 e)
    have eq : A.card = L.card := card_image_of_injective _ Subtype.val_injective
    rw [card_union_of_disjoint ((hd.mono_left sub).mono_right sdiff_subset),eq] at bound
    have := card_sdiff_add_card_eq_card subN
    change L.card ≤ N.card
    omega
  obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  let f := fun z => if hz : z ∈ J then g ⟨z,hz⟩ else z
  refine ⟨f,?_,?_⟩
  · intro a ha b hb he
    simp only [f,dite_eq_left (show a ∈ J from ha),dite_eq_left (show b ∈ J from hb)] at he
    exact congrArg Subtype.val (hg he)
  intro z hz
  simp only [f,dite_eq_left hz]
  exact mem_filter.mp (hm ⟨z,hz⟩)

/-- All vertices on nonsingleton paths account for at most twice the
    excess of vertices over paths. A larger set contains a removable
    singleton, preserving the original excess. -/
theorem Pack.remove_single (h : Pack F U J) (P : V → Prop) [DecidablePred P]
    (hsize : 2*(U.card-J.card) < (U.filter P).card) :
    ∃ z ∈ U, P z ∧ ∃ K, Pack F (U.erase z) K ∧ K.card + 1 = J.card := by
  induction h with
  | nil => simp at hsize
  | @cons T W L x y ht hw hd ih =>
    have hx : x ∉ W := Finset.disjoint_left.mp hd ht.first
    have hxL : x ∉ L := fun h => hx (hw.sub h)
    have hl := card_le_card hw.sub
    have htpos := card_pos.mpr (show T.Nonempty from ⟨x,ht.first⟩)
    have hd' := (hd.mono_left (filter_subset P T)).mono_right (filter_subset P W)
    rw [card_union_of_disjoint hd,card_insert_of_notMem hxL,
      filter_union, card_union_of_disjoint hd'] at hsize
    by_cases hsingle : T.card = 1 ∧ P x
    · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr ht.first)
        (by rw [card_singleton,hsingle.1])
      refine ⟨x,mem_union_left _ ht.first,hsingle.2,L,?_,by rw [card_insert_of_notMem hxL]⟩
      rwa [← eq,singleton_union,erase_insert hx]
    have hcost : (T.filter P).card ≤ 2*(T.card-1) := by
      by_cases he : T.card = 1
      · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr ht.first)
          (by rw [card_singleton,he])
        have hn : ¬P x := fun h => hsingle ⟨he,h⟩
        simp [← eq,hn]
      have := card_le_card (filter_subset P T)
      omega
    obtain ⟨z,hz,hp,K,hK,he⟩ := ih (by omega)
    have hn : z ∉ T := fun h => Finset.disjoint_left.mp hd h hz
    have hxK : x ∉ K := fun h => hx (mem_erase.mp (hK.sub h)).2
    refine ⟨z,mem_union_right _ hz,hp,insert x K,?_,?_⟩
    · have eq : (T ∪ W).erase z = T ∪ W.erase z := by
        ext a
        simp only [mem_erase,mem_union]
        by_cases ha : a = z
        · simp [ha,hn]
        simp [ha]
      rw [eq]
      exact .cons ht hK (hd.mono_right (erase_subset _ _))
    rw [card_insert_of_notMem hxL,card_insert_of_notMem hxK,he]

end Wow199.Six

end

/- OrderSixJoin -/
section
open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V}
  {U K I B J T W : Finset V} {x y a u : V}

theorem Route.before (h : Route F T x y) (ha : a ∉ T) (e : F.Adj a x) :
    Route F (insert a T) a y := by
  rw [← singleton_union]
  exact (Route.one F _).join h (disjoint_singleton_left.mpr ha) e

theorem Route.after (h : Route F T x y) (hu : u ∉ T) (e : F.Adj y u) :
    Route F (insert u T) x u := by
  rw [← singleton_union,union_comm]
  exact h.join (Route.one F _) (disjoint_singleton_right.mpr hu) e

/-- Interleave the remaining universal paths with independent vertices.
    A surplus of one independent vertex is allowed. -/
theorem Pack.interleave (h : Pack F U K) (hi : I.Nonempty) (hd : Disjoint U I)
    (hs : K.card ≤ I.card ∧ I.card ≤ K.card+1)
    (he : ∀ u ∈ U, ∀ y ∈ I, F.Adj u y) :
    ∃ a ∈ I, ∃ v, Route F (I ∪ U) a v := by
  induction h generalizing I with
  | nil =>
    obtain ⟨a,ha⟩ := hi
    have hi' := hs.2
    rw [card_empty] at hi'
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
      (by rw [card_singleton]; exact hi')
    exact ⟨a,ha,a,by rw [union_empty,← eq]; exact Route.one F _⟩
  | @cons T W J x y ht hw htw ih =>
    obtain ⟨a,ha⟩ := hi
    obtain ⟨htI,hwI⟩ := disjoint_union_left.mp hd
    have hx : x ∉ J := fun h => Finset.disjoint_left.mp htw ht.first (hw.sub h)
    rw [card_insert_of_notMem hx] at hs
    have hstart := ht.before (Finset.disjoint_left.mp htI.symm ha)
      (he x (mem_union_left _ ht.first) a ha).symm
    have hcount := card_erase_add_one ha
    by_cases hn : (I.erase a).Nonempty
    · obtain ⟨z,hz,v,hr⟩ := ih hn (hwI.mono_right (erase_subset _ _))
        (by omega) (fun u hu b hb => he u (mem_union_right _ hu) b (mem_erase.mp hb).2)
      have dis : Disjoint (insert a T) (I.erase a ∪ W) := by
        refine disjoint_insert_left.mpr ⟨?_,disjoint_union_right.mpr
          ⟨htI.mono_right (erase_subset _ _),htw⟩⟩
        rw [mem_union]
        exact not_or.mpr ⟨notMem_erase _ _,Finset.disjoint_left.mp hwI.symm ha⟩
      have hpath := hstart.join hr dis
        (he y (mem_union_left _ ht.last) z (mem_erase.mp hz).2)
      have eq : insert a T ∪ (I.erase a ∪ W) = I ∪ (T ∪ W) := by
        rw [insert_union, show T ∪ (I.erase a ∪ W) = I.erase a ∪ (T ∪ W) by ac_rfl,
          ← insert_union, insert_erase ha]
      rw [eq] at hpath
      exact ⟨a,ha,v,hpath⟩
    have hempty := not_nonempty_iff_eq_empty.mp hn
    rw [hempty,card_empty] at hcount
    have hw' := hw.zero (by omega)
    have eq := insert_erase ha
    rw [hempty,insert_empty_eq] at eq
    exact ⟨a,ha,y,by rw [hw',union_empty,← eq,singleton_union]; exact hstart⟩

private theorem erase_cost (P : V → Prop) [DecidablePred P] (u : V) (U : Finset V) :
    (U.filter P).card ≤ ((U.erase u).filter P).card + 1 := by
  have hs : U.filter P ⊆ insert u ((U.erase u).filter P) := by
    intro v hv
    obtain ⟨hv',hp⟩ := mem_filter.mp hv
    by_cases h : v = u
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨h,hv'⟩,hp⟩))
  exact (card_le_card hs).trans (card_insert_le ..)

/-- Place the incomplete paths first. Match their starts to independent
    vertices and choose a fresh universal singleton after every path.
    Removing two matched vertices preserves the final interleaving sizes. -/
theorem Pack.assemble [DecidableRel F.Adj] (h : Pack F B J) (hu : Pack F U K)
    (hd : Disjoint B I) (hb : Disjoint B U) (ht : Disjoint U I)
    (hi : J.card < I.card) (hs : K.card ≤ I.card ∧ I.card ≤ K.card+1)
    (he : ∀ u ∈ U, ∀ y ∈ I, F.Adj u y)
    (hne : ∀ z ∈ B, J.card + 2*(U.card-K.card) ≤ (U.filter (F.Adj z)).card)
    (f : V → V) (hf : Set.InjOn f (J : Set V))
    (hm : ∀ x ∈ J, f x ∈ I ∧ F.Adj x (f x)) :
    ∃ a ∈ I, ∃ v, Route F (B ∪ (I ∪ U)) a v := by
  induction h generalizing I U K with
  | nil =>
    rw [empty_union]
    exact hu.interleave (card_pos.mp (by omega)) ht hs he
  | @cons T W L x y hr hw htw ih =>
    have hx : x ∉ L := fun h => Finset.disjoint_left.mp htw hr.first (hw.sub h)
    rw [card_insert_of_notMem hx] at hi hne
    obtain ⟨hTI,hWI⟩ := disjoint_union_left.mp hd
    obtain ⟨hTU,hWU⟩ := disjoint_union_left.mp hb
    obtain ⟨ha,ea⟩ := hm x (mem_insert_self ..)
    obtain ⟨u,hmem,eu,K',hu',heq⟩ := hu.remove_single (F.Adj y) (by
      have := hne y (mem_union_left _ hr.last)
      omega)
    have hI' := card_erase_add_one ha
    have hU' := card_erase_add_one hmem
    have hl : (L : Set V) ⊆ (insert x L : Finset V) := subset_insert _ _
    have hm' : ∀ z ∈ L, f z ∈ I.erase (f x) ∧ F.Adj z (f z) := by
      intro z hz
      obtain ⟨hz',e⟩ := hm z (mem_insert_of_mem hz)
      exact ⟨mem_erase.mpr ⟨fun h => hx ((hf (hl hz) (mem_insert_self ..) h) ▸ hz),hz'⟩,e⟩
    have hn' : ∀ z ∈ W, L.card + 2*((U.erase u).card-K'.card) ≤
        ((U.erase u).filter (F.Adj z)).card := by
      intro z hz
      have := hne z (mem_union_right _ hz)
      have := erase_cost (F.Adj z) u U
      omega
    obtain ⟨z,hz,v,hrest⟩ := ih hu' (hWI.mono_right (erase_subset _ _))
      (hWU.mono_right (erase_subset _ _))
      ((ht.mono_left (erase_subset _ _)).mono_right (erase_subset _ _))
      (by omega) (by omega)
      (fun a ha b hb => he a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
      hn' (hf.mono hl) hm'
    have hleft := hr.before (Finset.disjoint_left.mp hTI.symm ha) ea.symm
    have hux : u ∉ insert (f x) T := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact Finset.disjoint_left.mp ht hmem (h.symm ▸ ha)
      exact Finset.disjoint_left.mp hTU h hmem
    have hseg := hleft.after hux eu
    have d : Disjoint (insert u (insert (f x) T)) (W ∪ (I.erase (f x) ∪ U.erase u)) := by
      refine disjoint_insert_left.mpr ⟨?_,disjoint_insert_left.mpr ⟨?_,?_⟩⟩
      · simp only [mem_union,not_or]
        exact ⟨Finset.disjoint_left.mp hWU.symm hmem,
          fun h => Finset.disjoint_left.mp ht hmem (mem_erase.mp h).2,notMem_erase _ _⟩
      · simp only [mem_union,not_or]
        exact ⟨Finset.disjoint_left.mp hWI.symm ha,notMem_erase _ _,
          fun h => Finset.disjoint_left.mp ht.symm ha (mem_erase.mp h).2⟩
      exact disjoint_union_right.mpr ⟨htw,disjoint_union_right.mpr
        ⟨hTI.mono_right (erase_subset _ _),hTU.mono_right (erase_subset _ _)⟩⟩
    have hpath := hseg.join hrest d (he u hmem z (mem_erase.mp hz).2)
    have eq : insert u (insert (f x) T) ∪ (W ∪ (I.erase (f x) ∪ U.erase u)) =
        T ∪ W ∪ (I ∪ U) := by
      rw [insert_union,insert_union]
      ext v
      simp only [mem_insert,mem_union,mem_erase]
      by_cases e : v = u
      · subst v; simp [hmem]
      by_cases e' : v = f x
      · subst v; simp [ha]
      simp [e,e',or_assoc]
    rw [eq] at hpath
    exact ⟨f x,ha,v,hpath⟩

end Wow199.Six

end

/- OrderSix -/
section
open SimpleGraph Finset
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {I : Finset V} {k : ℕ}

namespace Six

theorem parts (I : Finset V) : Disjoint Iᶜ I ∧ Iᶜ ∪ I = univ := by
  constructor
  · exact Finset.disjoint_left.mpr fun _ h => mem_compl.mp h
  ext x
  simp only [mem_union,mem_compl,mem_univ,iff_true]
  exact or_iff_not_imp_left.mpr not_not.mp

/-- First traverse the incomplete rows and their common column set.
    All remaining rows see all columns, so the two traversals join. -/
theorem balanced [DecidableRel F.Adj] (hc : CrossClosed F I)
    (hit : ∀ x ∉ I, ∃ y ∈ I, F.Adj x y) (he : (Iᶜ).card = I.card)
    (hlt : (bad F I).card < (Iᶜ).card)
    (hw : ((bad F I).filter fun x => (I.filter (F.Adj x)).card < (bad F I).card).card ≤ 1) :
    Trace F := by
  obtain ⟨hd,hall⟩ := parts I
  by_cases hb : (bad F I).Nonempty
  · obtain ⟨x,hx,T,ht,eq,⟨y,hy,e⟩,hfull⟩ := common_columns hc hit hb hw
    have hsub : bad F I ⊆ Iᶜ := bad_sub
    have hp := weave ((hd.mono_left hsub).mono_right ht) eq.symm hx hy e hfull
    have he' : (Iᶜ \ bad F I).card = (I \ T).card := by
      rw [card_sdiff_of_subset hsub, card_sdiff_of_subset ht, eq, he]
    have hn : (Iᶜ \ bad F I).Nonempty :=
      card_pos.mp (by rw [card_sdiff_of_subset hsub]; omega)
    have hq := alternating ((hd.mono_left sdiff_subset).mono_right sdiff_subset) he' hn
      (fun _ hz _ hv => complete hz (mem_sdiff.mp hv).1)
    have dis : Disjoint (bad F I ∪ T) ((Iᶜ \ bad F I) ∪ (I \ T)) :=
      disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨disjoint_sdiff,(hd.mono_left hsub).mono_right sdiff_subset⟩,
         disjoint_union_right.mpr ⟨(hd.symm.mono_left ht).mono_right sdiff_subset,disjoint_sdiff⟩⟩
    apply (hp.join hq dis (fun _ hz _ hv => complete hz (ht hv))).spans
    rwa [union_sdiff_of_subset hsub, union_sdiff_of_subset ht]
  have hi : (Iᶜ).Nonempty := card_pos.mp (by omega)
  apply (alternating hd he hi (F := F) ?_).spans hall
  intro x hx y hy
  exact complete (mem_sdiff.mpr ⟨hx,fun h => hb ⟨x,h⟩⟩) hy

theorem alternating_trace [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (hi : Stable G I) (hl : k+3 ≤ I.card)
    (hit : ∀ x ∉ I, ∃ y ∈ I, G.Adj x y)
    (hle : G ≤ F) (hc : CrossClosed F I) (hn : Fintype.card V ≤ 2*k+6) :
    Trace F := by
  rcases sizes hi hs ht hk hl hn with ⟨htot,hsz⟩ | ⟨htot,hsz⟩
  · obtain ⟨hsmall,hweak⟩ := almost_full hi hs ht hle hc hk htot hsz
    refine balanced hc ?_ (hsz.trans htot.symm) (by omega) hweak
    intro x hx
    obtain ⟨y,hy,e⟩ := hit x hx
    exact ⟨y,hy,hle e⟩
  have hbad := no_bad hi hs ht hle hc hk htot hsz
  obtain ⟨hd,hall⟩ := parts I
  refine alternate_extra hd (by omega) (card_pos.mp (by omega)) ?_ hall
  intro x hx y hy
  exact complete (mem_sdiff.mpr ⟨hx,by simp [hbad]⟩) hy

end Six

/-- The order-six boundary follows from the extra independent vertex,
    the star count, and closure across a maximum independent set. -/
theorem trace_at_six [DecidableRel G.Adj] (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : Fintype.card V ≤ 2*k+6) : Trace G := by
  classical
  by_contra h
  obtain ⟨I,hi,hl,hit⟩ := Six.large_set hc (by omega) hs ht h
  obtain ⟨F,hle,hf,_,hclosed⟩ := cross_closure hi h
  exact hf (Six.alternating_trace hk hs ht hi hl hit hle hclosed hn)

theorem trace_through_six [DecidableRel G.Adj] (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : Fintype.card V ≤ 2*k+6) : Trace G := by
  rcases le_or_gt 4 k with h | h
  · exact trace_at_six hc h hs ht hn
  exact small_connectivity hc hk hs ht (by omega)

end Wow199

end

/- OrderSixThreshold -/
section
open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {I B U : Finset V} {x : V} {k g : ℕ}

omit [Fintype V] in
theorem enough_paths (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (h : I.card ≤ U.card + 1) :
    ∃ K, Pack F U K ∧ (K.card ≤ I.card ∧ I.card ≤ K.card + 1) ∧
      U.card - K.card = U.card - I.card := by
  by_cases ht : I.card ≤ U.card
  · obtain ⟨J,hj,hs⟩ := Pack.independent F U
    obtain ⟨K,hk,he⟩ := hj.resize (hmax J hs) ht
    exact ⟨K,hk,by omega,by omega⟩
  exact ⟨U,Pack.singletons F U,by omega,by omega⟩

/-- A splitting criterion. The universal rows form enough paths to
    separate all independent vertices. Bad rows need enough universal
    neighbours to find distinct singleton connectors. -/
theorem assemble_criterion [DecidableRel F.Adj] (hi : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hsmall : (bad F I).card < I.card)
    (hcount : I.card ≤ (Iᶜ \ bad F I).card + 1)
    (hdeg : ∀ z ∈ bad F I, (bad F I).card + 2*((Iᶜ \ bad F I).card-I.card) ≤
        ((Iᶜ \ bad F I).filter (F.Adj z)).card) : Trace F := by
  let B := bad F I
  let U := Iᶜ \ B
  have hsub : B ⊆ Iᶜ := bad_sub
  obtain ⟨hd,hall⟩ := parts I
  have hbi := hd.mono_left hsub
  have hui : Disjoint U I := hd.mono_left sdiff_subset
  obtain ⟨J,hb,hj⟩ := Pack.independent F B
  obtain ⟨f,hf,hm⟩ := match_heads hmax hi hj (hbi.mono_left hb.sub)
  obtain ⟨K,hk,hs,he⟩ := enough_paths (U := U) hmax hcount
  have hjb := card_le_card hb.sub
  have hne : ∀ z ∈ B, J.card + 2*(U.card-K.card) ≤ (U.filter (F.Adj z)).card := by
    intro z hz
    rw [he]
    exact (Nat.add_le_add_right hjb _).trans (hdeg z hz)
  obtain ⟨a,_,v,hr⟩ := hb.assemble hk hbi disjoint_sdiff hui (hjb.trans_lt hsmall)
    hs (fun _ hu _ hy => complete hu hy) hne f hf hm
  have eq : B ∪ (I ∪ U) = univ := by
    rw [show B ∪ (I ∪ U) = (B ∪ U) ∪ I by ac_rfl,
      show B ∪ U = Iᶜ from union_sdiff_of_subset hsub,hall]
  rw [eq] at hr
  exact hr.trace

variable [DecidableRel G.Adj] [DecidableRel F.Adj]

/-- A bad row sees at most g columns, and at most b-1 other bad rows. -/
theorem universal_degree (hs : CutBound G k) (hle : G ≤ F) (hc : CrossClosed F I)
    (hsz : (Iᶜ).card = k+g) (hx : x ∈ bad F I) :
    k+1 ≤ ((Iᶜ \ bad F I).filter (F.Adj x)).card + (bad F I).card + g := by
  let B := bad F I
  let U := Iᶜ \ B
  have hn : G.neighborFinset x ⊆ (U.filter (F.Adj x) ∪ B.erase x) ∪ I.filter (F.Adj x) := by
    intro y hy
    have e := hle (Wow190.edge hy)
    by_cases h : y ∈ I
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    apply mem_union_left
    by_cases hB : y ∈ B
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,hB⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr h,hB⟩,e⟩)
  have h := (card_le_card hn).trans (card_union_le ..)
  rw [card_neighborFinset_eq_degree] at h
  have h' := card_union_le (U.filter (F.Adj x)) (B.erase x)
  have hb : (B.erase x).card + 1 = B.card := card_erase_add_one hx
  have := small_row hc hs hle hx
  have := hs.degree x
  change k+1 ≤ (U.filter (F.Adj x)).card + B.card + g
  omega

/-- In the range with at most s-t+1 bad rows, the numerical hypothesis
    guarantees enough singletons for every matched path. -/
theorem small_bad (hs : CutBound G k) (hle : G ≤ F) (hc : CrossClosed F I)
    (hi : Stable F I) (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hsz : (Iᶜ).card = k+g) (ht : k+3 ≤ I.card) (hk : 3*g ≤ k+5)
    (hb : (bad F I).card + I.card ≤ (Iᶜ).card + 1) : Trace F := by
  have he := card_sdiff_add_card_eq_card (bad_sub (F := F) (I := I))
  refine assemble_criterion hi hmax (by omega) (by omega) ?_
  intro z hz
  have := universal_degree hs hle hc hsz hz
  omega

end Wow199.Six

end

/- OrderSixMerge -/
section
/- A path cover rooted at the independent vertices need not consist of
   singletons. A new vertex seeing two roots joins two different paths
   even when both roots already carry paths through incomplete rows. -/

open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V}
  {T U W J I D : Finset V} {x y z : V}

theorem Route.back (h : Route F T x y) : Route F T y x := by
  obtain ⟨p,hp,rfl,hx,hy⟩ := h
  exact ⟨p.reverse,K3.reverse_pathList hp,by simp,by simpa using hy,by simpa using hx⟩

namespace Pack

theorem pop (h : Pack F W J) (hz : z ∈ W) :
    ∃ T U L x y, Route F T x y ∧ Pack F U L ∧ Disjoint T U ∧
      z ∈ T ∧ W = T ∪ U ∧ J = insert x L := by
  induction h with
  | nil => exact (notMem_empty _ hz).elim
  | @cons T W J a b ht hw hd ih =>
    rcases mem_union.mp hz with h | h
    · exact ⟨T,W,J,a,b,ht,hw,hd,h,rfl,rfl⟩
    obtain ⟨A,C,K,x,y,hr,hc,hd',hz',rfl,rfl⟩ := ih h
    obtain ⟨hA,hC⟩ := disjoint_union_right.mp hd
    exact ⟨A,T ∪ C,insert a K,x,y,hr,.cons ht hc hC,
      disjoint_union_right.mpr ⟨hA.symm,hd'⟩,hz',by ac_rfl,insert_comm ..⟩

theorem pop_head (h : Pack F W J) (hz : z ∈ J) :
    ∃ T U y, Route F T z y ∧ Pack F U (J.erase z) ∧ Disjoint T U ∧ W = T ∪ U := by
  obtain ⟨T,U,L,x,y,ht,hu,hd,hz',eq,rfl⟩ := h.pop (h.sub hz)
  have hn : z ∉ L := fun h => Finset.disjoint_left.mp hd hz' (hu.sub h)
  have he := (mem_insert.mp hz).resolve_right hn
  subst x
  rw [erase_insert hn]
  exact ⟨T,U,y,ht,hu,hd,eq⟩

/-- Each path gets its own matched vertex at the front, and the
    unmatched vertices are singleton paths. -/
theorem anchor (h : Pack F W J) (hd : Disjoint W I)
    (f : V → V) (hf : Set.InjOn f (J : Set V))
    (hm : ∀ x ∈ J, f x ∈ I ∧ F.Adj x (f x)) : Pack F (W ∪ I) I := by
  induction h generalizing I with
  | nil => rw [empty_union]; exact singletons F I
  | @cons T U L x y ht hu htu ih =>
    obtain ⟨hTI,hUI⟩ := disjoint_union_left.mp hd
    obtain ⟨ha,e⟩ := hm x (mem_insert_self ..)
    have hx : x ∉ L := fun h => Finset.disjoint_left.mp htu ht.first (hu.sub h)
    have hl : (L : Set V) ⊆ (insert x L : Finset V) := subset_insert _ _
    have hm' : ∀ z ∈ L, f z ∈ I.erase (f x) ∧ F.Adj z (f z) := by
      intro z hz
      obtain ⟨hz',e⟩ := hm z (mem_insert_of_mem hz)
      exact ⟨mem_erase.mpr ⟨fun h => hx ((hf (hl hz) (mem_insert_self ..) h) ▸ hz),hz'⟩,e⟩
    have hrest := ih (hUI.mono_right (erase_subset _ _)) (hf.mono hl) hm'
    have hr := ht.before (Finset.disjoint_left.mp hTI.symm ha) e.symm
    have hd' : Disjoint (insert (f x) T) (U ∪ I.erase (f x)) :=
      disjoint_insert_left.mpr
        ⟨fun h => (mem_union.mp h).elim (Finset.disjoint_left.mp hUI.symm ha)
          (notMem_erase _ _),
          disjoint_union_right.mpr ⟨htu,hTI.mono_right (erase_subset _ _)⟩⟩
    have res := Pack.cons hr hrest hd'
    rw [insert_erase ha,insert_union,← union_assoc,
      ← union_insert,insert_erase ha] at res
    exact res

/-- Reverse the first path, cross through a new vertex, and follow the
    second path. All unused old roots remain available. -/
theorem merge_two (h : Pack F W J) (hz : z ∉ W) (hx : x ∈ J) (hy : y ∈ J)
    (hne : x ≠ y) (ex : F.Adj z x) (ey : F.Adj z y) :
    ∃ K, Pack F (insert z W) K ∧ K.card+1 = J.card ∧ J ⊆ insert x (insert y K) := by
  obtain ⟨T,U,a,ht,hu,h₁,rfl⟩ := h.pop_head hx
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  obtain ⟨S,R,b,hs,hr,h₂,rfl⟩ := hu.pop_head hy'
  obtain ⟨hts,htr⟩ := disjoint_union_right.mp h₁
  have hzt : z ∉ T := fun h => hz (mem_union_left _ h)
  have hzs : z ∉ S := fun h => hz (mem_union_right _ (mem_union_left _ h))
  have hzr : z ∉ R := fun h => hz (mem_union_right _ (mem_union_right _ h))
  have hseg := (ht.back.after hzt ex.symm).join hs (disjoint_insert_left.mpr ⟨hzs,hts⟩) ey
  have hh := Pack.cons hseg hr
    (disjoint_union_left.mpr ⟨disjoint_insert_left.mpr ⟨hzr,htr⟩,h₂⟩)
  rw [insert_union,insert_union,union_assoc] at hh
  refine ⟨_,hh,?_,?_⟩
  · have hna : a ∉ (J.erase x).erase y :=
      fun h => Finset.disjoint_left.mp htr ht.last (hr.sub h)
    rw [card_insert_of_notMem hna,card_erase_add_one hy',card_erase_add_one hx]
  intro v hv
  by_cases h₁ : v = x
  · exact mem_insert.mpr (.inl h₁)
  by_cases h₂ : v = y
  · exact mem_insert_of_mem (mem_insert.mpr (.inl h₂))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hv⟩⟩)))

/-- Adding e vertices seeing at least 2e roots each decreases the
    number of paths by e. Each move loses at most two old roots. -/
theorem merge_many [DecidableRel F.Adj] (h : Pack F W J) (hd : Disjoint D W)
    (hdeg : ∀ z ∈ D, 2*D.card ≤ (J.filter (F.Adj z)).card) :
    ∃ K, Pack F (D ∪ W) K ∧ K.card + D.card = J.card := by
  induction D using Finset.induction_on generalizing W J with
  | empty => exact ⟨J,by rwa [empty_union],by simp⟩
  | @insert z D hz ih =>
    obtain ⟨hzw,hd'⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hz] at hdeg
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp
      (show 1 < (J.filter (F.Adj z)).card by have := hdeg z (mem_insert_self ..); omega)
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    obtain ⟨L,hl,eq,sub⟩ := h.merge_two hzw hx' hy' hne ex ey
    have hn : ∀ v ∈ D, 2*D.card ≤ (L.filter (F.Adj v)).card := by
      intro v hv
      have hsub : J.filter (F.Adj v) ⊆ insert x (insert y (L.filter (F.Adj v))) := by
        intro a ha
        obtain ⟨ha',ea⟩ := mem_filter.mp ha
        rcases mem_insert.mp (sub ha') with h | h
        · exact mem_insert.mpr (.inl h)
        rcases mem_insert.mp h with h | h
        · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
        exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨h,ea⟩))
      have := (card_le_card hsub).trans (card_insert_le ..)
      have := card_insert_le y (L.filter (F.Adj v))
      have := hdeg v (mem_insert_of_mem hv)
      omega
    obtain ⟨K,hk,he⟩ := ih hl (disjoint_insert_right.mpr ⟨hz,hd'⟩) hn
    rw [union_insert] at hk
    exact ⟨K,by rwa [insert_union],by rw [card_insert_of_notMem hz]; omega⟩

end Pack
end Wow199.Six

end

/- OrderSixThread -/
section
/- Fix the order of the paths before choosing any connectors. Paths
   containing exceptional vertices come first. Each such path consumes
   at most one connector, after which the required common degree drops. -/

open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
  {W J T U I : Finset V} {x y : V}

def shared (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V) (x y : V) :=
  U.filter (fun a => F.Adj x a ∧ F.Adj y a)

theorem shared_lower :
    (U.filter (F.Adj x)).card + (U.filter (F.Adj y)).card ≤
      (shared F U x y).card + U.card := by
  have he : shared F U x y = U.filter (F.Adj x) ∩ U.filter (F.Adj y) := by
    ext a
    simp only [shared,mem_filter,mem_inter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  rw [he, ← card_inter_add_card_union]
  exact Nat.add_le_add_left (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) _

private theorem order_drop {z : V} (hd : Disjoint T W) (hz : z ∈ T)
    (hn : ((T ∪ W) \ I).Nonempty → z ∉ I) :
    (W \ I).card = 0 ∨ (W \ I).card < ((T ∪ W) \ I).card := by
  have sub : W \ I ⊆ (T ∪ W) \ I := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  by_cases h : (W \ I).Nonempty
  · refine .inr (card_lt_card ⟨sub, fun hc => ?_⟩)
    have hbig := h.mono sub
    have hm := hc (mem_sdiff.mpr ⟨mem_union_left _ hz,hn hbig⟩)
    exact Finset.disjoint_left.mp hd hz (mem_sdiff.mp hm).1
  exact .inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))

theorem Pack.thread (h : Pack F W J) (I : Finset V) (hn : J.Nonempty) :
    ∃ x ∈ W, ∀ U : Finset V, U.card + 1 = J.card → Disjoint W U →
      (∀ a ∈ W, a ∈ I → ∀ u ∈ U, F.Adj a u) →
      (∀ a ∈ W, ∀ b ∈ W, (W \ I).card ≤ (shared F U a b).card) →
      ∃ y, Route F (W ∪ U) x y := by
  induction W using Finset.strongInductionOn generalizing J with
  | _ W ih =>
    obtain ⟨z,hz,ho⟩ : ∃ z ∈ W, (W \ I).Nonempty → z ∉ I := by
      by_cases hb : (W \ I).Nonempty
      · obtain ⟨z,hz⟩ := hb
        exact ⟨z,(mem_sdiff.mp hz).1,fun _ => (mem_sdiff.mp hz).2⟩
      obtain ⟨z,hz⟩ := hn
      exact ⟨z,h.sub hz,fun h => (hb h).elim⟩
    obtain ⟨T,R,L,x,y,ht,hr,hd,hzt,rfl,rfl⟩ := h.pop hz
    have hx : x ∉ L := fun hm => Finset.disjoint_left.mp hd ht.first (hr.sub hm)
    refine ⟨x,mem_union_left _ ht.first,?_⟩
    intro U he hdis hfull hdeg
    rw [card_insert_of_notMem hx] at he
    obtain ⟨htU,hrU⟩ := disjoint_union_left.mp hdis
    by_cases hL : L.Nonempty
    · have hlt : R ⊂ T ∪ R :=
        ⟨subset_union_right,fun h => Finset.disjoint_left.mp hd hzt (h (mem_union_left _ hzt))⟩
      obtain ⟨a,ha,tail⟩ := ih R hlt hr hL
      have hprev : y ∈ T ∪ R := mem_union_left _ ht.last
      have hnext : a ∈ T ∪ R := mem_union_right _ ha
      obtain ⟨u,hu,ey,ea⟩ : ∃ u ∈ U, F.Adj y u ∧ F.Adj a u := by
        by_cases hb : ((T ∪ R) \ I).Nonempty
        · have hs := (card_pos.mpr hb).trans_le (hdeg _ hprev _ hnext)
          obtain ⟨u,hu⟩ := card_pos.mp hs
          exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
        have sub : T ∪ R ⊆ I := by
          intro v hv
          exact by_contra fun hm => hb ⟨v,mem_sdiff.mpr ⟨hv,hm⟩⟩
        have := card_pos.mpr hL
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
        exact ⟨u,hu,hfull _ hprev (sub hprev) _ hu,hfull _ hnext (sub hnext) _ hu⟩
      have hrem : ∀ a ∈ R, ∀ b ∈ R, (R \ I).card ≤ (shared F (U.erase u) a b).card := by
        intro v hv w hw
        have h := hdeg v (mem_union_right _ hv) w (mem_union_right _ hw)
        have hd' := order_drop hd hzt ho
        have hl : (shared F U v w).card-1 ≤ (shared F (U.erase u) v w).card := by
          rw [shared,shared,filter_erase]
          exact pred_card_le_card_erase
        omega
      obtain ⟨v,hv⟩ := tail (U.erase u) (by rw [card_erase_add_one hu]; omega)
        (hrU.mono_right (erase_subset _ _))
        (fun w hw hwI b hb => hfull _ (mem_union_right _ hw) hwI _ (mem_erase.mp hb).2) hrem
      have dis : Disjoint (insert u T) (R ∪ U.erase u) :=
        disjoint_insert_left.mpr ⟨fun h => (mem_union.mp h).elim
          (Finset.disjoint_left.mp hrU.symm hu) (notMem_erase _ _),
          disjoint_union_right.mpr ⟨hd,htU.mono_right (erase_subset _ _)⟩⟩
      have hpath := (ht.after (Finset.disjoint_left.mp htU.symm hu) ey).join hv dis ea.symm
      rw [insert_union,← union_assoc,← union_insert,insert_erase hu] at hpath
      exact ⟨v,hpath⟩
    have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hL)
    rw [hr.zero hzero,card_eq_zero.mp (show U.card = 0 by omega),union_empty,union_empty]
    exact ⟨y,ht⟩

end Wow199.Six

end

/- OrderSixDense -/
section
/- When the universal rows fall e short, at least e incomplete rows
   have enough neighbours for the path-merging operation. -/

open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {I A : Finset V} {k g e : ℕ}

/-- Count original edges, retaining the contribution of the individual
    rows in the incomplete part of the enlarged graph. -/
theorem bad_count (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) :
    I.card*k + (bad F I).card*(k+1) ≤
      (Iᶜ).card*(k+1) + ∑ x ∈ bad F I, (I.filter (F.Adj x)).card := by
  let B := bad F I
  let U := Iᶜ \ B
  have sub : B ⊆ Iᶜ := bad_sub
  have hall := count hi hs
  have hpart : U ∪ B = Iᶜ := sdiff_union_of_subset sub
  rw [← hpart, sum_union sdiff_disjoint] at hall
  have hu : (∑ x ∈ U, (I.filter (G.Adj x)).card) ≤ U.card*(k+1) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x _ => star_cap hi ht x)
  have hb : (∑ x ∈ B, (I.filter (G.Adj x)).card) ≤
      ∑ x ∈ B, (I.filter (F.Adj x)).card := by
    refine sum_le_sum (fun x _ => card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hle (mem_filter.mp hy).2⟩
  have hsplit : U.card*(k+1) + B.card*(k+1) = (Iᶜ).card*(k+1) := by
    rw [← Nat.add_mul, ← card_union_of_disjoint sdiff_disjoint,hpart]
  change I.card*k ≤ (∑ x ∈ U, (I.filter (G.Adj x)).card) +
    ∑ x ∈ B, (I.filter (G.Adj x)).card at hall
  change I.card*k + B.card*(k+1) ≤ (Iᶜ).card*(k+1) + ∑ x ∈ B, (I.filter (F.Adj x)).card
  omega

theorem edge_floor (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (he : (Iᶜ).card+e+1 = (bad F I).card+I.card)
    (heq : (Iᶜ).card = k+g) :
    e*k + (bad F I).card ≤ g + ∑ x ∈ bad F I, (I.filter (F.Adj x)).card := by
  have h := bad_count hi hs ht hle
  rw [Nat.mul_succ, Nat.mul_succ] at h
  have hm := congrArg (fun a => a*k) he
  simp only [Nat.add_mul,Nat.one_mul] at hm
  omega

omit [Fintype V] [DecidableEq V] in
private theorem card_cap {A : Finset V} {m : ℕ} (p : V → ℕ)
    (h : ∀ x ∈ A, p x ≤ m) : (∑ x ∈ A, p x) ≤ A.card*m := by
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

theorem dense_rows (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hk : 3*g ≤ k) (hg : 0 < g)
    (hl : k+3 ≤ I.card) (heq : (Iᶜ).card = k+g)
    (he : (Iᶜ).card+e+1 = (bad F I).card+I.card) (he' : 0 < e) :
    ∃ D ⊆ bad F I, D.card = e ∧ ∀ x ∈ D, 2*e ≤ (I.filter (F.Adj x)).card := by
  let B := bad F I
  let f := fun x => (I.filter (F.Adj x)).card
  let H := B.filter fun x => 2*e ≤ f x
  have small : ∀ x ∈ B, f x ≤ g := by
    intro x hx
    have := small_row hc hs hle hx
    unfold f
    omega
  have low : e*k + B.card ≤ g + ∑ x ∈ B, f x := edge_floor hi hs ht hle he heq
  change (Iᶜ).card+e+1 = B.card+I.card at he
  have hL : e ≤ B.card := by
    by_contra! h
    have := card_cap f small
    have h₁ := Nat.mul_le_mul_right g (show B.card+1 ≤ e by omega)
    have h₂ := Nat.mul_le_mul_left e (show g+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₁
    rw [Nat.mul_succ] at h₂
    omega
  have hH : e ≤ H.card := by
    by_contra! h
    obtain ⟨A,hHA,hAB,ha⟩ := exists_subsuperset_card_eq
      (show H ⊆ B from filter_subset _ _) (show H.card ≤ e-1 by omega) (by omega)
    have hA := card_cap f (fun x hx => small x (hAB hx))
    have hweak : ∀ x ∈ B \ A, f x ≤ 2*e := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun h => hn (hHA (mem_filter.mpr ⟨hx,h.le⟩))
    have hlow := card_cap f hweak
    have hsum : (∑ x ∈ B \ A, f x) + ∑ x ∈ A, f x = ∑ x ∈ B, f x :=
      sum_sdiff hAB
    have hw := card_sdiff_add_card_eq_card hAB
    have hmul := Nat.mul_le_mul_right (2*e) (show (B \ A).card ≤ g by omega)
    have hmul' := Nat.mul_le_mul_left e hk
    have hsimp : A.card*g + g = e*g := by
      rw [← Nat.succ_mul, show A.card.succ = e by omega]
    rw [Nat.mul_left_comm g 2 e,Nat.mul_comm g e] at hmul
    rw [Nat.mul_left_comm e 3 g] at hmul'
    omega
  obtain ⟨D,hd,heD⟩ := exists_subset_card_eq hH
  exact ⟨D,hd.trans (filter_subset _ _),heD,fun _ hx => (mem_filter.mp (hd hx)).2⟩

/-- The exceptional part stays small enough for common connectors. -/
theorem bad_width (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hk : 11*g ≤ 2*k+12) (hg : 4 ≤ g)
    (hl : k+3 ≤ I.card) (heq : (Iᶜ).card = k+g)
    (he : (Iᶜ).card+e+1 = (bad F I).card+I.card) :
    3*g + 2*(bad F I).card ≤ k+2 := by
  have hu := card_cap (fun x => (I.filter (F.Adj x)).card)
    (A := bad F I) (m := g) (fun x hx => by have := small_row hc hs hle hx; omega)
  have hlo := edge_floor hi hs ht hle he heq
  have hm := Nat.mul_le_mul_left e (show 4*(g-1)+g ≤ k by omega)
  rw [Nat.mul_add,← Nat.mul_assoc] at hm
  have hmul := Nat.mul_le_mul_right g (show (bad F I).card + 2 ≤ g+e by omega)
  rw [Nat.add_mul,Nat.add_mul] at hmul
  have eq : g*(g-1) + g = g*g := by
    rw [← Nat.mul_succ, show (g-1).succ = g by omega]
  have h₁ : e*4*(g-1) ≤ g*(g-1) := by omega
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (by omega : 0 < g-1)
  omega

end Wow199.Six

end

/- OrderSixSquare -/
section
/- Write s = k+g for the complement of a maximum independent set.
   The two caps g and b on the size of each incomplete row yield
   different bounds according to which is smaller. -/

open SimpleGraph Finset
namespace Wow199
namespace Six

private theorem cut_product {k c : ℕ} (h : c ≤ k+1) :
    c*(k+1-c) + c*c = c*k + c := by
  rw [← Nat.mul_add, Nat.sub_add_cancel h, Nat.mul_succ]

private theorem square_arith {s t b k g : ℕ} (he : s = k+g)
    (ht : k+3 ≤ t) (hk : 4 ≤ k) (hc : (g-1)*(g-1)+1 < k)
    (h₁ : t*k + b*(k+1-g) ≤ s*(k+1))
    (h₂ : b < g → t*k + b*(k+1-b) ≤ s*(k+1)) :
    3*g ≤ k+5 ∧ b+t ≤ s+1 := by
  have hbase := Nat.mul_le_mul_right k ht
  have hprod : s*k = k*k + g*k := by rw [he,Nat.add_mul]
  rw [Nat.add_mul] at hbase
  rw [Nat.mul_succ] at h₁
  have hg : 2 ≤ g := by
    by_contra! h
    have hu := Nat.mul_le_mul_right k (show g ≤ 1 by omega)
    omega
  have haux : g*g ≤ 2*((g-1)*(g-1)+1) ∧
      g+(g-1)*(g-2) = (g-1)*(g-1)+1 ∧ 3*g ≤ (g-1)*(g-1)+6 := by
    obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le hg
    rw [h, show 2+a-1 = 1+a by omega, show 2+a-2 = a by omega]
    simp only [Nat.add_mul, Nat.mul_add]
    have := Nat.le_mul_self a
    omega
  have hlt : b < g := by
    by_contra! h
    have := Nat.mul_le_mul_right (k+1-g) h
    have := cut_product (c := g) (k := k) (by omega)
    omega
  refine ⟨by omega,?_⟩
  by_contra! hbig
  have hcost := h₂ hlt
  rw [Nat.mul_succ] at hcost
  have hm := Nat.mul_le_mul_right k (show s+2 ≤ b+t by omega)
  rw [Nat.add_mul, Nat.add_mul] at hm
  have hb := cut_product (c := b) (k := k) (by omega)
  have hsmall := Nat.mul_le_mul (show b ≤ g-1 by omega) (show b-1 ≤ g-2 by omega)
  rw [Nat.mul_sub, Nat.mul_one] at hsmall
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {I : Finset V} {k g : ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem maximum (G : SimpleGraph V) :
    ∃ I, Stable G I ∧ ∀ A, Stable G A → A.card ≤ I.card := by
  classical
  let M := univ.filter (Stable G)
  obtain ⟨I,hi,hm⟩ := M.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Stable]⟩⟩
  exact ⟨I,(mem_filter.mp hi).2,fun A ha => hm A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

theorem complement_lower (hi : Stable G I) (hs : CutBound G k) (hl : k+3 ≤ I.card) :
    k ≤ (Iᶜ).card := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < I.card by omega)
  have h : G.neighborFinset y ⊆ Iᶜ :=
    fun x hx => mem_compl.mpr fun he => hi y hy x he (Wow190.edge hx)
  have := card_le_card h
  rw [card_neighborFinset_eq_degree] at this
  exact (hs.degree y).trans this

theorem square (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hf : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hl : k+3 ≤ I.card) (hk : 4 ≤ k) (he : (Iᶜ).card = k+g)
    (hnum : (g-1)*(g-1)+1 < k) : Trace F := by
  have hg : g ≤ k+1 := by have := Nat.le_mul_self (g-1); omega
  have h₁ := budget hi hs ht hle (bad_sub (F := F)) (empty_subset _) hg
    (fun _ hx => by have := small_row hc hs hle hx; omega) (by simp)
  rw [card_empty, Nat.add_zero] at h₁
  have h₂ : (bad F I).card < g →
      I.card*k + (bad F I).card*(k+1-(bad F I).card) ≤ (Iᶜ).card*(k+1) := by
    intro h
    have hrow := budget hi hs ht hle (bad_sub (F := F)) (empty_subset _)
      (m := (bad F I).card) (by omega) (fun _ hx => row_le hc hx) (by simp)
    rwa [card_empty, Nat.add_zero] at hrow
  obtain ⟨hd,hbad⟩ := square_arith he hl hk hnum h₁ h₂
  exact small_bad hs hle hc hf hmax he hl hd hbad

end Six

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k r : ℕ}

/-- An order criterion with an unbounded improvement over the constant
    additive terms. Only a lower bound on the connectivity is used. -/
theorem trace_order_square (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hr : r*r+1 < k) (hn : Fintype.card V ≤ 2*k+4+r) : Trace G := by
  classical
  rcases le_or_gt 4 k with hk4 | hk3
  · by_contra h
    obtain ⟨J,hj,hl,_⟩ := Six.large_set hc hk hs ht h
    obtain ⟨I,hi,hmax⟩ := Six.maximum G
    have hm := hl.trans (hmax J hj)
    obtain ⟨g,he⟩ := Nat.exists_eq_add_of_le (Six.complement_lower hi hs hm)
    have hsum := card_compl_add_card I
    have hgr : g-1 ≤ r := by omega
    have hsq := Nat.mul_le_mul hgr hgr
    obtain ⟨F,hle,hno,hf,hclosed⟩ := cross_closure hi h
    apply hno
    exact Six.square hi hs ht hle hclosed hf
      (fun A ha => hmax A (fun a h₁ b h₂ e => ha a h₁ b h₂ (hle e)))
      hm hk4 he (by omega)
  exact small_connectivity hc hk hs ht (by omega)

theorem trace_order_sqrt (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : Fintype.card V ≤ 2*k+4+Nat.sqrt (k-2)) : Trace G := by
  rcases le_or_gt 4 k with hk4 | hk3
  · exact trace_order_square hc hk hs ht (by have := Nat.sqrt_le (k-2); omega) hn
  exact small_connectivity hc hk hs ht (by omega)

end Wow199

end

/- OrderSixThird -/
section
/- OrderSixLinks -/
section
/- Track the ends of a path cover. A vertex in I accepts any universal
   connector. An end in C costs one constrained choice of a connector. -/

open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {U W J I C : Finset V}
  {m : ℕ} {x y z : V}

def fee (I : Finset V) (x : V) := if x ∈ I then 0 else 1

inductive Links (F : SimpleGraph V) (I C : Finset V) :
    Finset V → Finset V → ℕ → Prop where
  | nil : Links F I C ∅ ∅ 0
  | cons {T R L : Finset V} {x y : V} {l : ℕ}
      (ht : Route F T x y) (hx : x ∈ I ∪ C) (hy : y ∈ I ∪ C)
      (hr : Links F I C R L l) (hd : Disjoint T R) :
      Links F I C (T ∪ R) (insert x L) (l + fee I x + fee I y)

namespace Links

theorem pack (h : Links F I C W J m) : Pack F W J := by
  induction h with
  | nil => exact .nil
  | cons ht _ _ _ hd ih => exact .cons ht ih hd

theorem isolated (F : SimpleGraph V) (C : Finset V) (hU : U ⊆ I) :
    Links F I C U U 0 := by
  induction U using Finset.induction_on with
  | empty => exact .nil
  | @insert x U hx ih =>
    obtain ⟨h,hs⟩ := insert_subset_iff.mp hU
    have hm : x ∈ I ∪ C := mem_union_left _ h
    simpa [fee,h] using Links.cons (Route.one F x) hm hm
      (ih hs) (disjoint_singleton_left.mpr hx)

/-- Pick a path with prescribed ends whenever the test on the root
    set and the number of constrained ends guarantees such a path. -/
theorem choose (h : Links F I C W J m) (P : V → V → Prop)
    (Q : Finset V → ℕ → Prop) (hq : Q J m) (h0 : ¬Q ∅ 0)
    (step : ∀ x y L n, x ∉ L → Q (insert x L) (n + fee I x + fee I y) → P x y ∨ Q L n) :
    ∃ T R L x y l, Route F T x y ∧ x ∈ I ∪ C ∧ y ∈ I ∪ C ∧
      Links F I C R L l ∧ Disjoint T R ∧ P x y ∧
      W = T ∪ R ∧ J = insert x L ∧ m = l + fee I x + fee I y := by
  induction h with
  | nil => exact (h0 hq).elim
  | @cons T R L x y l ht hx hy hr hd ih =>
    have hn : x ∉ L := fun h => Finset.disjoint_left.mp hd ht.first (hr.pack.sub h)
    rcases step x y L l hn hq with hp | hp
    · exact ⟨T,R,L,x,y,l,ht,hx,hy,hr,hd,hp,rfl,rfl,rfl⟩
    obtain ⟨A,B,K,a,b,k,ha,h₁,h₂,hb,hdis,hp',rfl,rfl,rfl⟩ := ih hp
    obtain ⟨hA,hB⟩ := disjoint_union_right.mp hd
    exact ⟨A,T ∪ B,insert x K,a,b,_,ha,h₁,h₂,.cons ht hx hy hb hB,
      disjoint_union_right.mpr ⟨hA.symm,hdis⟩,hp',by ac_rfl,insert_comm ..,by omega⟩

theorem by_root (h : Links F I C W J m) (hz : z ∈ J) :
    ∃ T R y l, Route F T z y ∧ y ∈ I ∪ C ∧ Links F I C R (J.erase z) l ∧
      Disjoint T R ∧ W = T ∪ R ∧ m = l + fee I z + fee I y := by
  obtain ⟨T,R,L,x,y,l,ht,_,hy,hr,hd,hx,eq,rfl,he⟩ :=
    h.choose (fun x _ => z = x) (fun L _ => z ∈ L) hz (notMem_empty _)
      (fun _ _ _ _ _ h => mem_insert.mp h)
  subst x
  have hn : z ∉ L := fun h => Finset.disjoint_left.mp hd ht.first (hr.pack.sub h)
  rw [erase_insert hn]
  exact ⟨T,R,y,l,ht,hy,hr,hd,eq,he⟩

theorem merge (h : Links F I C W J m) (hz : z ∉ W) (hx : x ∈ J) (hy : y ∈ J)
    (hne : x ≠ y) (ex : F.Adj z x) (ey : F.Adj z y) :
    ∃ K k, Links F I C (insert z W) K k ∧ K.card+1 = J.card ∧
      J ⊆ insert x (insert y K) ∧ k ≤ m := by
  obtain ⟨T,R,a,l,ht,ha,hr,h₁,rfl,hl⟩ := h.by_root hx
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  obtain ⟨S,B,b,j,hs,hb,hb',h₂,rfl,hj⟩ := hr.by_root hy'
  obtain ⟨hts,htb⟩ := disjoint_union_right.mp h₁
  have hzt : z ∉ T := fun h => hz (mem_union_left _ h)
  have hzs : z ∉ S := fun h => hz (mem_union_right _ (mem_union_left _ h))
  have hzb : z ∉ B := fun h => hz (mem_union_right _ (mem_union_right _ h))
  have hseg := (ht.back.after hzt ex.symm).join hs (disjoint_insert_left.mpr ⟨hzs,hts⟩) ey
  have hh := Links.cons hseg ha hb hb'
    (disjoint_union_left.mpr ⟨disjoint_insert_left.mpr ⟨hzb,htb⟩,h₂⟩)
  rw [insert_union,insert_union,union_assoc] at hh
  refine ⟨_,_,hh,?_,?_,by omega⟩
  · have hna : a ∉ (J.erase x).erase y :=
      fun h => Finset.disjoint_left.mp htb ht.last (hb'.pack.sub h)
    rw [card_insert_of_notMem hna,card_erase_add_one hy',card_erase_add_one hx]
  intro v hv
  by_cases h₁ : v = x
  · exact mem_insert.mpr (.inl h₁)
  by_cases h₂ : v = y
  · exact mem_insert_of_mem (mem_insert.mpr (.inl h₂))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hv⟩⟩)))

theorem absorb [DecidableRel F.Adj] (h : Links F I C W J m) (hd : Disjoint U W)
    (hdeg : ∀ z ∈ U, 2*U.card ≤ (J.filter (F.Adj z)).card) :
    ∃ K k, Links F I C (U ∪ W) K k ∧ K.card + U.card = J.card ∧ k ≤ m := by
  induction U using Finset.induction_on generalizing W J m with
  | empty => exact ⟨J,m,by rwa [empty_union],by simp,le_rfl⟩
  | @insert z D hz ih =>
    obtain ⟨hzw,hd'⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hz] at hdeg
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp
      (show 1 < (J.filter (F.Adj z)).card by have := hdeg z (mem_insert_self ..); omega)
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    obtain ⟨L,l,hl,eq,sub,hlm⟩ := h.merge hzw hx' hy' hne ex ey
    have hn : ∀ v ∈ D, 2*D.card ≤ (L.filter (F.Adj v)).card := by
      intro v hv
      have hsub : J.filter (F.Adj v) ⊆ insert x (insert y (L.filter (F.Adj v))) := by
        intro a ha
        obtain ⟨ha',ea⟩ := mem_filter.mp ha
        rcases mem_insert.mp (sub ha') with h | h
        · exact mem_insert.mpr (.inl h)
        rcases mem_insert.mp h with h | h
        · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
        exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨h,ea⟩))
      have := (card_le_card hsub).trans (card_insert_le ..)
      have := card_insert_le y (L.filter (F.Adj v))
      have := hdeg v (mem_insert_of_mem hv)
      omega
    obtain ⟨K,k,hk,he,hkl⟩ := ih hl (disjoint_insert_right.mpr ⟨hz,hd'⟩) hn
    rw [union_insert] at hk
    exact ⟨K,k,by rwa [insert_union],by rw [card_insert_of_notMem hz]; omega,hkl.trans hlm⟩

end Links
end Wow199.Six

end

/- OrderSixEnds -/
section
/- Choose paths greedily in the remaining incomplete part. Neither end
   of a longest path sees a later path, so the starts can be matched into
   I and the tails form an independent set of constrained ends. -/

open SimpleGraph Finset
namespace Wow199.Six

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {B C W I D : Finset V}
  {x : V}

private theorem longest_piece (F : SimpleGraph V) (hb : B.Nonempty) :
    ∃ T ⊆ B, ∃ x y, Route F T x y ∧
      (∀ z ∈ B \ T, ¬F.Adj x z) ∧ (∀ z ∈ B \ T, ¬F.Adj y z) := by
  classical
  let P := B.powerset.filter (fun T => ∃ x y, Route F T x y)
  obtain ⟨a,ha⟩ := hb
  have h0 : P.Nonempty := ⟨{a},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),a,a,Route.one _ _⟩⟩
  obtain ⟨T,ht,hm⟩ := P.exists_max_image Finset.card h0
  obtain ⟨hsub,x,y,hp⟩ := mem_filter.mp ht
  have hT := mem_powerset.mp hsub
  have stop : ∀ z ∈ B \ T, ∀ u v, ¬Route F (insert z T) u v := by
    intro z hz u v h
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have := hm (insert z T) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hz hT),u,v,h⟩)
    rw [card_insert_of_notMem hn] at this
    omega
  exact ⟨T,hT,x,y,hp,
    fun z hz e => stop z hz _ _ (hp.before (mem_sdiff.mp hz).2 e.symm),
    fun z hz e => stop z hz _ _ (hp.after (mem_sdiff.mp hz).2 e)⟩

private theorem stable_insert (hw : Stable F W) (h : ∀ z ∈ W, ¬F.Adj x z) :
    Stable F (insert x W) := by
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact e.ne rfl
  · exact h _ hb' e
  · exact h _ ha' e.symm
  exact hw _ ha' _ hb' e

/-- The match is supplied after the two endpoint sets are known.
    E allows the induction to keep the full set of chosen tails. -/
private theorem anchor_plan (F : SimpleGraph V) (hd : Disjoint B I) :
    ∃ J ⊆ B, ∃ C ⊆ B, Stable F J ∧ Stable F C ∧
      ∀ W ⊆ I, ∀ f : V → V, Set.InjOn f (J : Set V) →
      (∀ x ∈ J, f x ∈ W ∧ F.Adj x (f x)) →
      ∀ E, C ⊆ E → Links F I E (B ∪ W) W C.card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hb
    · refine ⟨∅,Subset.rfl,∅,Subset.rfl,by simp [Stable],by simp [Stable],?_⟩
      intro W hw _ _ _ E _
      rw [empty_union,card_empty]
      exact Links.isolated F E hw
    obtain ⟨T,ht,x,y,hr,hx,hy⟩ := longest_piece F hb
    have ht' : B \ T ⊂ B := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ht hr.first))).2 hr.first⟩
    obtain ⟨J,hJ,C,hC,hstable,hst,plan⟩ := ih _ ht' (hd.mono_left sdiff_subset)
    refine ⟨insert x J,insert_subset (ht hr.first) (hJ.trans sdiff_subset),
      insert y C,insert_subset (ht hr.last) (hC.trans sdiff_subset),
      stable_insert hstable (fun _ h => hx _ (hJ h)),
      stable_insert hst (fun _ h => hy _ (hC h)),?_⟩
    intro W hw f hf hm E he
    obtain ⟨ha,ea⟩ := hm x (mem_insert_self ..)
    have hxa := hw ha
    have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 hr.first
    have hyC : y ∉ C := fun h => (mem_sdiff.mp (hC h)).2 hr.last
    have hl : (J : Set V) ⊆ (insert x J : Finset V) := subset_insert _ _
    have hm' : ∀ z ∈ J, f z ∈ W.erase (f x) ∧ F.Adj z (f z) := by
      intro z hz
      obtain ⟨hz',e⟩ := hm z (mem_insert_of_mem hz)
      exact ⟨mem_erase.mpr ⟨fun h => hxJ ((hf (hl hz) (mem_insert_self ..) h) ▸ hz),hz'⟩,e⟩
    have hrest := plan (W.erase (f x)) ((erase_subset _ _).trans hw) f (hf.mono hl) hm' E
      ((subset_insert _ _).trans he)
    have htI := hd.mono_left ht
    have hyI := Finset.disjoint_left.mp hd (ht hr.last)
    have hstart := hr.before (Finset.disjoint_left.mp htI.symm hxa) ea.symm
    have hdis : Disjoint (insert (f x) T) (B \ T ∪ W.erase (f x)) := by
      refine disjoint_insert_left.mpr ⟨?_,disjoint_union_right.mpr ⟨disjoint_sdiff,?_⟩⟩
      · intro h
        exact (mem_union.mp h).elim
          (fun h => Finset.disjoint_left.mp hd (mem_sdiff.mp h).1 hxa) (notMem_erase _ _)
      exact htI.mono_right ((erase_subset _ _).trans hw)
    have hh := Links.cons hstart (mem_union_left E hxa)
      (mem_union_right I (he (mem_insert_self ..))) hrest hdis
    rw [insert_erase ha, insert_union, ← union_assoc, union_sdiff_of_subset ht,
      ← union_insert, insert_erase ha] at hh
    simpa only [card_insert_of_notMem hyC, fee, ite_eq_left hxa,
      ite_eq_right hyI, Nat.add_zero] using hh

theorem routed [DecidableRel F.Adj] (hi : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hd : Disjoint B I) (hsub : D ⊆ B)
    (hdeg : ∀ z ∈ D, 2*D.card ≤ (I.filter (F.Adj z)).card) :
    ∃ C ⊆ B \ D, Stable F C ∧ ∃ J m, Links F I C (B ∪ I) J m ∧
      J.card+D.card = I.card ∧ m ≤ C.card := by
  have hdis := hd.mono_left (show B \ D ⊆ B from sdiff_subset)
  obtain ⟨L,hl,C,hC,hstab,hst,plan⟩ := anchor_plan F hdis
  obtain ⟨f,hf,hm⟩ := match_heads hmax hi hstab (hdis.mono_left hl)
  have hp := plan I Subset.rfl f hf hm C Subset.rfl
  have hdu : Disjoint D (B \ D ∪ I) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff,hd.mono_left hsub⟩
  obtain ⟨J,m,hj,he,hbound⟩ := hp.absorb hdu hdeg
  rw [← union_assoc,union_sdiff_of_subset hsub] at hj
  exact ⟨C,hC,hst,J,m,hj,he,hbound⟩

end Wow199.Six

end

/- OrderSixArrange -/
section
/- A path with one constrained end is read towards that end. A path
   with two constrained ends is first joined to a path with none.
   Each step spends exactly one choice until all remaining ends are free. -/

open SimpleGraph Finset
namespace Wow199.Six.Links

variable {V : Type} [DecidableEq V] {F : SimpleGraph V} {W I C J U : Finset V}
  {m N : ℕ}

private theorem priority (h : Links F I C W J m) (hs : m < J.card) :
    ∃ T R L x y l, Route F T x y ∧ x ∈ I ∪ C ∧ y ∈ I ∪ C ∧
      Links F I C R L l ∧ Disjoint T R ∧ (m = 0 ∨ x ∉ I ∨ y ∉ I) ∧
      W = T ∪ R ∧ J = insert x L ∧ m = l + fee I x + fee I y := by
  apply h.choose _ (fun L n => (m = 0 ∧ 0 < L.card) ∨ 0 < n)
  · omega
  · simp
  intro x y L n _ hq
  by_cases hx : x ∈ I
  · by_cases hy : y ∈ I
    · simp only [fee,ite_eq_left hx,ite_eq_left hy,Nat.add_zero] at hq
      rcases hq with h0 | h'
      · exact .inl (.inl h0.1)
      exact .inr (.inr h')
    exact .inl (.inr (.inr hy))
  exact .inl (.inr (.inl hx))

private theorem free (h : Links F I C W J m) (hs : m < J.card) :
    ∃ T R L x y, Route F T x y ∧ x ∈ I ∧ y ∈ I ∧ Links F I C R L m ∧
      Disjoint T R ∧ W = T ∪ R ∧ J.card = L.card+1 := by
  have test : ∀ x y (L : Finset V) n, x ∉ L → n + fee I x + fee I y < (insert x L).card →
      (x ∈ I ∧ y ∈ I) ∨ n < L.card := by
    intro x y L n hx hlt
    rw [card_insert_of_notMem hx] at hlt
    unfold fee at hlt
    split_ifs at hlt <;> first | exact .inl ⟨by assumption,by assumption⟩ | exact .inr (by omega)
  obtain ⟨T,R,L,x,y,l,ht,_,_,hr,hd,⟨hx,hy⟩,rfl,rfl,he⟩ := h.choose
    (fun x y => x ∈ I ∧ y ∈ I) (fun L n => n < L.card) hs (by simp) test
  simp only [fee,ite_eq_left hx,ite_eq_left hy,Nat.add_zero] at he
  subst l
  exact ⟨T,R,L,x,y,ht,hx,hy,hr,hd,rfl,card_insert_of_notMem
    (fun h => Finset.disjoint_left.mp hd ht.first (hr.pack.sub h))⟩

variable [DecidableRel F.Adj]

private theorem spend (h : ∀ c ∈ C, m ≤ (U.filter (F.Adj c)).card) (u : V)
    (l : ℕ) (hl : l ≤ m-1) : ∀ c ∈ C, l ≤ ((U.erase u).filter (F.Adj c)).card := by
  intro c hc
  rw [filter_erase]
  exact (hl.trans (Nat.sub_le_sub_right (h c hc) 1)).trans pred_card_le_card_erase

set_option maxHeartbeats 800000 in
private theorem arrange_aux (h : Links F I C W J m) (hn : J.card ≤ N)
    (hs : m < J.card) (hu : U.card+1 = J.card) (hd : Disjoint W U)
    (hf : ∀ i ∈ I, ∀ u ∈ U, F.Adj i u)
    (hg : ∀ c ∈ C, m ≤ (U.filter (F.Adj c)).card) :
    ∃ a ∈ I, ∃ b, Route F (W ∪ U) a b := by
  induction N generalizing W J U m with
  | zero => omega
  | succ N ih =>
    obtain ⟨T,R,L,x,y,l,ht,hx,hy,hr,htr,hp,rfl,rfl,he⟩ := h.priority hs
    have hnL : x ∉ L := fun h => Finset.disjoint_left.mp htr ht.first (hr.pack.sub h)
    rw [card_insert_of_notMem hnL] at hn hs hu
    obtain ⟨htU,hrU⟩ := disjoint_union_left.mp hd
    have finish : ∀ a b, Route F T a b → a ∈ I → b ∈ I ∪ C →
        m = l + fee I b → (m = 0 ∨ b ∉ I) →
        ∃ i ∈ I, ∃ j, Route F (T ∪ R ∪ U) i j := by
      intro a b hab ha hb hm hpay
      by_cases hL : L.card = 0
      · rw [hr.pack.zero hL,card_eq_zero.mp (show U.card = 0 by omega),union_empty,union_empty]
        exact ⟨a,ha,b,hab⟩
      obtain ⟨u,hmem,e,hl⟩ : ∃ u ∈ U, F.Adj b u ∧ l ≤ m-1 := by
        by_cases hbi : b ∈ I
        · have hzero := hpay.resolve_right (not_not.mpr hbi)
          obtain ⟨u,hmem⟩ := card_pos.mp (show 0 < U.card by omega)
          exact ⟨u,hmem,hf b hbi u hmem,by omega⟩
        have hbc := (mem_union.mp hb).resolve_left hbi
        simp only [fee,ite_eq_right hbi] at hm
        obtain ⟨u,hmem⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < m by omega) (hg b hbc))
        exact ⟨u,(mem_filter.mp hmem).1,(mem_filter.mp hmem).2,by omega⟩
      obtain ⟨c,hc,v,hpath⟩ := ih hr (by omega) (by omega)
        (U := U.erase u) (by rw [card_erase_add_one hmem]; omega)
        (hrU.mono_right (erase_subset _ _)) (fun i hi u hu => hf i hi u (mem_erase.mp hu).2)
        (spend hg u l hl)
      have dis : Disjoint (insert u T) (R ∪ U.erase u) :=
        disjoint_insert_left.mpr ⟨fun h => (mem_union.mp h).elim
          (Finset.disjoint_left.mp hrU.symm hmem) (notMem_erase _ _),
          disjoint_union_right.mpr ⟨htr,htU.mono_right (erase_subset _ _)⟩⟩
      have hnew := (hab.after (Finset.disjoint_left.mp htU.symm hmem) e).join
        hpath dis (hf c hc u hmem).symm
      rw [insert_union,← union_assoc,← union_insert,insert_erase hmem] at hnew
      exact ⟨a,ha,v,hnew⟩
    by_cases hxi : x ∈ I
    · exact finish x y ht hxi hy (by simpa [fee,hxi] using he)
        (hp.imp_right (fun h => h.resolve_left (not_not.mpr hxi)))
    by_cases hyi : y ∈ I
    · exact finish y x ht.back hyi hx (by simpa [fee,hyi] using he) (.inr hxi)
    simp only [fee,ite_eq_right hxi,ite_eq_right hyi] at he
    obtain ⟨A,B,K,a,b,ha,hai,hbi,hb,hab,rfl,hsz⟩ := hr.free (by omega)
    have hxc := (mem_union.mp hx).resolve_left hxi
    obtain ⟨u,hmem⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < m by omega) (hg x hxc))
    obtain ⟨hu',ex⟩ := mem_filter.mp hmem
    obtain ⟨hta,htb⟩ := disjoint_union_right.mp htr
    obtain ⟨haU,hbU⟩ := disjoint_union_left.mp hrU
    have hpath := (ha.after (Finset.disjoint_left.mp haU.symm hu') (hf b hbi u hu')).join
      ht (disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp htU.symm hu',hta.symm⟩) ex.symm
    have hpB : Disjoint (insert u A ∪ T) B :=
      disjoint_union_left.mpr ⟨disjoint_insert_left.mpr
        ⟨Finset.disjoint_left.mp hbU.symm hu',hab⟩,htb⟩
    have hnew := Links.cons hpath (mem_union_left C hai) hy hb hpB
    have eq : insert u A ∪ T ∪ B = insert u (T ∪ (A ∪ B)) := by
      rw [insert_union,insert_union]
      congr 1
      ac_rfl
    rw [eq, show fee I a = 0 by simp [fee,hai], show fee I y = 1 by simp [fee,hyi],
      Nat.add_zero] at hnew
    have haK : a ∉ K := fun h => Finset.disjoint_left.mp hab ha.first (hb.pack.sub h)
    have hK := card_insert_of_notMem haK
    have dis : Disjoint (insert u (T ∪ (A ∪ B))) (U.erase u) :=
      disjoint_insert_left.mpr ⟨notMem_erase _ _,hd.mono_right (erase_subset _ _)⟩
    obtain ⟨i,hii,j,hres⟩ := ih hnew (by omega) (by omega)
      (by rw [card_erase_add_one hu']; omega) dis
      (fun i hi u hu => hf i hi u (mem_erase.mp hu).2) (spend hg u _ (by omega))
    rw [insert_union,← union_insert,insert_erase hu'] at hres
    exact ⟨i,hii,j,hres⟩

theorem arrange (h : Links F I C W J m) (hs : m < J.card) (hu : U.card+1 = J.card)
    (hd : Disjoint W U) (hf : ∀ i ∈ I, ∀ u ∈ U, F.Adj i u)
    (hg : ∀ c ∈ C, m ≤ (U.filter (F.Adj c)).card) :
    ∃ a ∈ I, ∃ b, Route F (W ∪ U) a b :=
  h.arrange_aux le_rfl hs hu hd hf hg

end Wow199.Six.Links

end

/- OrderSixThirdCount -/
section
/- The losses of individual incomplete rows give both the number of
   available mergers and a degree estimate for the constrained ends. -/

open SimpleGraph Finset
namespace Wow199.Six

private theorem width_third {b t k e g : ℕ} (hk : 3*g ≤ k+4) (hg : 4 ≤ g)
    (ht : k+3 ≤ t) (he : k+g+e+1 = b+t) (he' : 0 < e)
    (hfloor : e*k+b ≤ g+b*g) :
    e ≤ b ∧ e+2 ≤ g ∧ g+b ≤ k := by
  have hle : e ≤ b := by
    by_contra! h
    have hm := Nat.mul_le_mul_right g (show b+1 ≤ e by omega)
    have hn := Nat.mul_le_mul_left e (show g+1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [Nat.mul_succ] at hn
    omega
  have hedge : e+2 ≤ g := by
    by_contra! h
    have hu := Nat.mul_le_mul_right g (show b+2 ≤ g+e by omega)
    rw [Nat.add_mul,Nat.add_mul] at hu
    have h₁ := Nat.mul_le_mul_left e (show 2*g ≤ k by omega)
    rw [Nat.mul_left_comm e 2 g] at h₁
    have h₂ := Nat.mul_le_mul_right g (show g ≤ e+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h₂
    omega
  exact ⟨hle,hedge,by omega⟩

private theorem impossible_sum {b e k g a : ℕ} (hk : 3*g ≤ k+4) (hg : 4 ≤ g)
    (he : e ≤ b) (he' : 0 < e) (hl : e+2 ≤ g) (ha : a+1 = e)
    (h : e*k+b ≤ g+(g-1)*(2*e-1)+a*g) : False := by
  have h₁ := Nat.mul_le_mul_left e hk
  rw [Nat.mul_left_comm e 3 g, Nat.mul_add] at h₁
  have h₂ : a*g + g = e*g := by rw [← Nat.succ_mul, show a.succ=e from ha]
  have h₃ : (g-1)*(2*e-1) + (g-1) + 2*e = 2*(e*g) := by
    rw [← Nat.mul_succ,show (2*e-1).succ=2*e by omega,
      ← Nat.succ_mul,show (g-1).succ=g by omega,Nat.mul_left_comm g 2 e,Nat.mul_comm g e]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {I C : Finset V} {k g e : ℕ}

theorem third_rows (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hk : 3*g ≤ k+4) (hg : 4 ≤ g)
    (hl : k+3 ≤ I.card) (heq : (Iᶜ).card = k+g)
    (he : (Iᶜ).card+e+1 = (bad F I).card+I.card) (he' : 0 < e) :
    g+(bad F I).card ≤ k ∧
      ∃ D ⊆ bad F I, D.card = e ∧ ∀ x ∈ D, 2*e ≤ (I.filter (F.Adj x)).card := by
  let B := bad F I
  let f := fun x => (I.filter (F.Adj x)).card
  let H := B.filter fun x => 2*e ≤ f x
  have cap : ∀ A ⊆ B, (∑ x ∈ A, f x) ≤ A.card*g := by
    intro A ha
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun x hx => ?_)
    have := small_row hc hs hle (ha hx)
    unfold f
    omega
  have hlow : e*k+B.card ≤ g + ∑ x ∈ B, f x := edge_floor hi hs ht hle he heq
  change (Iᶜ).card+e+1 = B.card+I.card at he
  obtain ⟨heb,heg,hwidth⟩ := width_third hk hg hl (heq ▸ he) he'
    (hlow.trans (Nat.add_le_add_left (cap B Subset.rfl) _))
  have hen : e ≤ H.card := by
    by_contra! h
    obtain ⟨A,hHA,hAB,ha⟩ := exists_subsuperset_card_eq (show H ⊆ B from filter_subset _ _)
      (show H.card ≤ e-1 by omega) (by omega)
    have hrest : (∑ x ∈ B \ A, f x) ≤ (B \ A).card*(2*e-1) := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      exact Nat.le_sub_one_of_lt (lt_of_not_ge fun h => hn (hHA (mem_filter.mpr ⟨hx',h⟩)))
    have hw := card_sdiff_add_card_eq_card hAB
    have hsum : (∑ x ∈ B \ A, f x) + ∑ x ∈ A, f x = ∑ x ∈ B, f x :=
      sum_sdiff hAB
    have hcap := cap A hAB
    have hn := Nat.mul_le_mul_right (2*e-1) (show (B \ A).card ≤ g-1 by omega)
    exact impossible_sum (a := A.card) hk hg heb he' heg (by omega) (by omega)
  obtain ⟨D,hd,heD⟩ := exists_subset_card_eq hen
  exact ⟨hwidth,D,hd.trans (filter_subset _ _),heD,fun _ hx => (mem_filter.mp (hd hx)).2⟩

/-- In the independent set of original tails there are no edges.
    Each tail thus loses at most b-c neighbours to other incomplete
    rows and sees at least c universal rows. -/
theorem tail_neighbors (hs : CutBound G k) (hle : G ≤ F) (hc : CrossClosed F I)
    (heq : (Iᶜ).card = k+g) (hw : g+(bad F I).card ≤ k)
    (hC : C ⊆ bad F I) (hi : Stable F C) :
    ∀ x ∈ C, C.card ≤ ((Iᶜ \ bad F I).filter (F.Adj x)).card := by
  intro x hx
  let B := bad F I
  let U := Iᶜ \ B
  have hn : G.neighborFinset x ⊆ (U.filter (F.Adj x) ∪ (B \ C)) ∪ I.filter (F.Adj x) := by
    intro y hy
    have e := hle (Wow190.edge hy)
    by_cases h : y ∈ I
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    apply mem_union_left
    by_cases hb : y ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,fun hy' => hi x hx y hy' e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr h,hb⟩,e⟩)
  have h := (card_le_card hn).trans (card_union_le ..)
  rw [card_neighborFinset_eq_degree] at h
  have h' := card_union_le (U.filter (F.Adj x)) (B \ C)
  have hb : (B \ C).card + C.card = B.card := card_sdiff_add_card_eq_card hC
  have := small_row hc hs hle (hC hx)
  have := hs.degree x
  change g + B.card ≤ k at hw
  change C.card ≤ (U.filter (F.Adj x)).card
  omega

end Wow199.Six

end

/- OrderSixThird -/
section
open SimpleGraph Finset
namespace Wow199

namespace Six

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel F.Adj] {I : Finset V} {k g e : ℕ}

/-- In the excess case the remaining constrained ends are all among
    the independent tails chosen before the mergers. Reordering the
    paths keeps the demands on the connectors separate. -/
theorem third_excess (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hf : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hl : k+3 ≤ I.card) (heq : (Iᶜ).card = k+g) (hg : 4 ≤ g)
    (hk : 3*g ≤ k+4) (he : (Iᶜ).card+e+1 = (bad F I).card+I.card)
    (he' : 0 < e) : Trace F := by
  obtain ⟨hw,D,hD,hd,hdeg⟩ := third_rows hi hs ht hle hc hk hg hl heq he he'
  obtain ⟨hdis,hall⟩ := parts I
  have hb : bad F I ⊆ Iᶜ := bad_sub
  obtain ⟨C,hC,hstab,J,m,hj,hcard,hm⟩ := routed hf hmax (hdis.mono_left hb) hD
    (fun z hz => by rw [hd]; exact hdeg z hz)
  have hc' := card_le_card hC
  have hsize := card_sdiff_add_card_eq_card hD
  have hsum := card_sdiff_add_card_eq_card hb
  have hne := tail_neighbors hs hle hc heq hw (hC.trans sdiff_subset) hstab
  obtain ⟨x,_,y,hr⟩ := hj.arrange (by omega)
    (U := Iᶜ \ bad F I) (by omega)
    (disjoint_union_left.mpr ⟨disjoint_sdiff,hdis.symm.mono_right sdiff_subset⟩)
    (fun _ hx _ hu => (complete hu hx).symm)
    (fun z hz => hm.trans (hne z hz))
  rw [show bad F I ∪ I ∪ (Iᶜ \ bad F I) = (bad F I ∪ (Iᶜ \ bad F I)) ∪ I
    by ac_rfl, union_sdiff_of_subset hb,hall] at hr
  exact hr.trace

theorem third (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hf : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hl : k+3 ≤ I.card) (hk : 6 ≤ k) (heq : (Iᶜ).card = k+g)
    (hnum : 3*g ≤ k+4) : Trace F := by
  by_cases hg : 4 ≤ g
  · by_cases hb : (bad F I).card + I.card ≤ (Iᶜ).card + 1
    · exact small_bad hs hle hc hf hmax heq hl (by omega) hb
    exact third_excess (e := (bad F I).card + I.card - ((Iᶜ).card+1))
      hi hs ht hle hc hf hmax hl heq hg hnum (by omega) (by omega)
  have := Nat.mul_le_mul (show g-1 ≤ 2 by omega) (show g-1 ≤ 2 by omega)
  exact square hi hs ht hle hc hf hmax hl (by omega) heq (by omega)

end Six

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ}

/-- A counterexample must have order strictly greater than (7k+13)/3. -/
theorem trace_order_third (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : 3 * Fintype.card V ≤ 7*k+13) : Trace G := by
  classical
  rcases le_or_gt 6 k with hk6 | hk5
  · by_contra h
    obtain ⟨J,hj,hl,_⟩ := Six.large_set hc hk hs ht h
    obtain ⟨I,hi,hmax⟩ := Six.maximum G
    have hm := hl.trans (hmax J hj)
    obtain ⟨g,he⟩ := Nat.exists_eq_add_of_le (Six.complement_lower hi hs hm)
    have hsum := card_compl_add_card I
    obtain ⟨F,hle,hno,hf,hclosed⟩ := cross_closure hi h
    apply hno
    exact Six.third hi hs ht hle hclosed hf
      (fun A ha => hmax A (fun a h₁ b h₂ e => ha a h₁ b h₂ (hle e)))
      hm hk6 he (by omega)
  exact trace_through_six hc hk hs ht (by omega)

end Wow199

end

end

/- OrderSixLinear -/
section
/- Use e exceptional rows to merge e pairs of paths when the universal
   part is e vertices short. All other exceptional rows can be covered
   first, with independent roots matched into the column set. -/

open SimpleGraph Finset
namespace Wow199

namespace Six
variable {V : Type} [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
  {I B D : Finset V}

/-- After reserving D, cover the other incomplete rows and match the
    starts to I. The rooted cover then absorbs the reserved rows. -/
theorem compressed (hi : Stable F I) (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hd : Disjoint B I) (hsub : D ⊆ B)
    (hdeg : ∀ z ∈ D, 2*D.card ≤ (I.filter (F.Adj z)).card) :
    ∃ K, Pack F (B ∪ I) K ∧ K.card + D.card = I.card := by
  obtain ⟨J,hj,hstab⟩ := Pack.independent F (B \ D)
  have hdis := hd.mono_left (show B \ D ⊆ B from sdiff_subset)
  obtain ⟨f,hf,hm⟩ := match_heads hmax hi hstab (hdis.mono_left hj.sub)
  have hp := hj.anchor hdis f hf hm
  have hdu : Disjoint D (B \ D ∪ I) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff,hd.mono_left hsub⟩
  obtain ⟨K,hk,he⟩ := hp.merge_many hdu hdeg
  rw [← union_assoc,union_sdiff_of_subset hsub] at hk
  exact ⟨K,hk,he⟩

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k g e : ℕ}

theorem shared_degree (hs : CutBound G k) (hle : G ≤ F) (hc : CrossClosed F I)
    (heq : (Iᶜ).card = k+g) (hg : 0 < g)
    (hw : 3*g + 2*(bad F I).card ≤ k+2) :
    ∀ x ∈ bad F I ∪ I, ∀ y ∈ bad F I ∪ I, ((bad F I ∪ I) \ I).card ≤
      (shared F (Iᶜ \ bad F I) x y).card := by
  let B := bad F I
  let U := Iᶜ \ B
  have hsum : U.card+B.card = (Iᶜ).card := card_sdiff_add_card_eq_card bad_sub
  have hdegree : ∀ z ∈ B ∪ I, k+1 ≤ (U.filter (F.Adj z)).card + B.card + g := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact universal_degree hs hle hc heq h
    have eq : U.filter (F.Adj z) = U :=
      filter_eq_self.mpr fun _ h' => (complete h' h).symm
    rw [eq]
    omega
  intro x hx y hy
  have h₁ := hdegree x hx
  have h₂ := hdegree y hy
  have h₃ := shared_lower (F := F) (U := U) (x := x) (y := y)
  have h₄ := card_le_card (show (B ∪ I) \ I ⊆ B from
    fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2)
  change 3*g + 2*B.card ≤ k+2 at hw
  change ((B ∪ I) \ I).card ≤ (shared F U x y).card
  omega

/-- Each merger saves one universal connector. The final number of
    paths is exactly one more than the number of universal rows. -/
theorem merge_trace (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hf : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hl : k+3 ≤ I.card) (heq : (Iᶜ).card = k+g) (hg : 4 ≤ g)
    (hk : 11*g ≤ 2*k+12) (he : (Iᶜ).card+e+1 = (bad F I).card+I.card)
    (he' : 0 < e) : Trace F := by
  obtain ⟨D,hD,hd,hdeg⟩ := dense_rows hi hs ht hle hc (by omega) (by omega) hl heq he he'
  have hw := bad_width hi hs ht hle hc hk hg hl heq he
  obtain ⟨hdis,hall⟩ := parts I
  have hb : bad F I ⊆ Iᶜ := bad_sub
  obtain ⟨K,hk',hsize⟩ := compressed hf hmax (hdis.mono_left hb) hD
    (fun z hz => by rw [hd]; exact hdeg z hz)
  have hsum := card_sdiff_add_card_eq_card hb
  have hn : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,_,hthread⟩ := hk'.thread I hn
  obtain ⟨y,hr⟩ := hthread (Iᶜ \ bad F I) (by omega)
    (disjoint_union_left.mpr ⟨disjoint_sdiff,hdis.symm.mono_right sdiff_subset⟩)
    (fun _ _ hx _ hu => (complete hu hx).symm)
    (shared_degree hs hle hc heq (by omega) hw)
  rw [show bad F I ∪ I ∪ (Iᶜ \ bad F I) = (bad F I ∪ (Iᶜ \ bad F I)) ∪ I
    by ac_rfl, union_sdiff_of_subset hb,hall] at hr
  exact hr.trace

theorem linear (hi : Stable G I) (hs : CutBound G k) (ht : TreeBound G k)
    (hle : G ≤ F) (hc : CrossClosed F I) (hf : Stable F I)
    (hmax : ∀ A, Stable F A → A.card ≤ I.card)
    (hl : k+3 ≤ I.card) (hk : 4 ≤ k) (heq : (Iᶜ).card = k+g)
    (hnum : 11*g ≤ 2*k+12) : Trace F := by
  by_cases hg : 4 ≤ g
  · by_cases hb : (bad F I).card + I.card ≤ (Iᶜ).card + 1
    · exact small_bad hs hle hc hf hmax heq hl (by omega) hb
    exact merge_trace (e := (bad F I).card + I.card - ((Iᶜ).card+1))
      hi hs ht hle hc hf hmax hl heq hg hnum (by omega) (by omega)
  apply square hi hs ht hle hc hf hmax hl hk heq
  by_cases h : g ≤ 2
  · have := Nat.mul_le_mul (show g-1 ≤ 1 by omega) (show g-1 ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul (show g-1 ≤ 2 by omega) (show g-1 ≤ 2 by omega)
  omega

end Six

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k : ℕ}

/-- A linear order bound derived by merging rooted paths through high
    degree rows and joining the remaining paths through universal rows. -/
theorem trace_order_linear (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (hn : 11 * Fintype.card V ≤ 24*k+45) : Trace G := by
  classical
  rcases le_or_gt 4 k with hk4 | hk3
  · by_contra h
    obtain ⟨J,hj,hl,_⟩ := Six.large_set hc hk hs ht h
    obtain ⟨I,hi,hmax⟩ := Six.maximum G
    have hm := hl.trans (hmax J hj)
    obtain ⟨g,he⟩ := Nat.exists_eq_add_of_le (Six.complement_lower hi hs hm)
    have hsum := card_compl_add_card I
    obtain ⟨F,hle,hno,hf,hclosed⟩ := cross_closure hi h
    apply hno
    exact Six.linear hi hs ht hle hclosed hf
      (fun A ha => hmax A (fun a h₁ b h₂ e => ha a h₁ b h₂ (hle e)))
      hm hk4 he (by omega)
  exact small_connectivity hc hk hs ht (by omega)

end Wow199

end
