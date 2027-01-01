import PrescribedPaths.TwinFinish

/- DoubleStar -/
section
/- A double star in the original graph. No equality between the size of the
   separator and k is used. A class with a private representative can be
   counted even if the two centres meet the class at different vertices. -/
open SimpleGraph Finset WowRadius84
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {R S Y I Z : Finset V} {u c v : V} {k b : ℕ} {C : Fin b → Finset V}

/-- The edge u-c, its two prescribed leaves r and v, and one private leaf
    in each selected class. The only old separator in the tree is u. -/
structure DoubleStarTree (G : SimpleGraph V) (R S Z T : Finset V)
    (C : Fin b → Finset V) (J : Finset (Fin b)) (u c v r : V) : Prop where
  tree : Sprout G T
  order : T.card = J.card + 4
  old : T ∩ S = {u}
  outer : T ∩ R = {r}
  left : u ∈ T
  right : c ∈ T
  tip : v ∈ T
  leaf : r ∈ T
  edge : G.Adj u r
  support : T ⊆ insert r (insert u (insert c (insert v Z)))
  representatives : ∃ f : Fin b → V, Function.Injective f ∧ (∀ i, f i ∈ C i) ∧
    (∀ i ∈ J, (G.Adj u (f i) ∧ ¬G.Adj c (f i)) ∨ (G.Adj c (f i) ∧ ¬G.Adj u (f i))) ∧
    T = insert r (insert v ({u,c} ∪ J.image f))

/-- Select the prescribed representatives first, then attach v and a
    neighbour of u in R. This construction does not use a tree bound. -/
private theorem double_star_base (hit : Hits G u R) (split : Apart G Y R) (uy : u ∉ Y)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    {J : Finset (Fin b)}
    (pick : ∀ i ∈ J, ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x)) :
    ∃ (r : V) (f : Fin b → V),
      Sprout G (insert r (insert v (({u,c} : Finset V) ∪ J.image f))) ∧
      (insert r (insert v (({u,c} : Finset V) ∪ J.image f))).card = J.card + 4 ∧
      r ∈ R ∧ G.Adj u r ∧ Function.Injective f ∧ (∀ i, f i ∈ C i) ∧
      (∀ i ∈ J, (G.Adj u (f i) ∧ ¬G.Adj c (f i)) ∨ (G.Adj c (f i) ∧ ¬G.Adj u (f i))) ∧
      J.image f ⊆ Z ∧ (∀ x ∈ insert v (({u,c} : Finset V) ∪ J.image f), x = u ∨ x ∈ Y) := by
  classical
  obtain ⟨r,hr,ur⟩ := hit
  have chooseOne (i : Fin b) : ∃ x ∈ C i, i ∈ J →
      (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x) := by
    by_cases h : i ∈ J
    · obtain ⟨x,hx,e⟩ := pick i h
      exact ⟨x,hx,fun _ => e⟩
    obtain ⟨x,hx⟩ := classes.2.1 i
    exact ⟨x,hx,fun hi => (h hi).elim⟩
  choose f hf ha using chooseOne
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (classes.2.2 i j ne).1 (hf i) (e.symm ▸ hf j)
  let L := J.image f
  let B := ({u,c} : Finset V) ∪ L
  let T := insert r (insert v B)
  have sub : L ⊆ Z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact classes.1 i (hf i)
  have st : Stable G L := by
    intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (classes.2.2 i j (fun h => e.ne (congrArg f h))).2 _ (hf i) _ (hf j) e
  have dis : Disjoint ({u,c} : Finset V) L :=
    disjoint_insert_left.mpr ⟨fun h => uy (zY (sub h)),
      disjoint_singleton_left.mpr (fun h => cz (sub h))⟩
  have edge : Sprout G {u,c} :=
    .grow (.start c) u c (fun h => uc.ne (mem_singleton.mp h)) (mem_singleton_self _) uc
      (fun _ h _ => mem_singleton.mp h)
  have tb : Sprout G B := by
    apply add_leaves edge L dis st
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases ha i hi with ⟨e,n⟩ | ⟨e,n⟩
    · refine ⟨u,⟨mem_insert_self ..,e.symm⟩,?_⟩
      intro y h
      exact (mem_insert.mp h.1).resolve_right (fun h' => n ((mem_singleton.mp h') ▸ h.2.symm))
    refine ⟨c,⟨mem_insert_of_mem (mem_singleton_self _),e.symm⟩,?_⟩
    intro y h
    exact mem_singleton.mp ((mem_insert.mp h.1).resolve_left (fun h' => n (h' ▸ h.2.symm)))
  have bu : u ∈ B := mem_union_left _ (mem_insert_self ..)
  have bc : c ∈ B := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have vn : v ∉ B := by
    intro h
    rcases mem_union.mp h with a | a
    · rcases mem_insert.mp a with e | e
      · exact uy (e ▸ vy)
      exact cv.ne' (mem_singleton.mp e)
    exact vz (sub a)
  have tv : Sprout G (insert v B) := by
    apply Sprout.grow tb v c vn bc cv.symm
    intro x hx e
    rcases mem_union.mp hx with a | a
    · exact mem_singleton.mp ((mem_insert.mp a).resolve_left (fun h => uv (h ▸ e.symm)))
    exact (avoid ⟨x,sub a,e⟩).elim
  have inside : ∀ x ∈ insert v B, x = u ∨ x ∈ Y := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact .inr vy
    rcases mem_union.mp hx with a | a
    · rcases mem_insert.mp a with h | h
      · exact .inl h
      have e : x = c := mem_singleton.mp h
      exact .inr (e.symm ▸ cy)
    exact .inr (zY (sub a))
  have ry : r ∉ Y := Finset.disjoint_right.mp split.1 hr
  have rn : r ∉ insert v B := fun h => (inside r h).elim ur.ne' ry
  have tt : Sprout G T := by
    apply Sprout.grow tv r u rn (mem_insert_of_mem bu) ur.symm
    intro x hx e
    exact (inside _ hx).resolve_right (fun h => split.2 x h r hr e.symm)
  have sz : T.card = J.card + 4 := by
    unfold T B L
    rw [card_insert_of_notMem rn,card_insert_of_notMem vn,card_union_of_disjoint dis,
      card_image_of_injective _ inj,card_insert_of_notMem (fun h => uc.ne (mem_singleton.mp h)),
      card_singleton]
    omega
  exact ⟨r,f,tt,sz,hr,ur,inj,hf,ha,sub,inside⟩

/-- In a genuine separation the only marks on the two old sides are
    the centre u and its leaf r. -/
theorem double_star_witness (d : Sides G R S Y I)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    {J : Finset (Fin b)}
    (pick : ∀ i ∈ J, ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x)) :
    ∃ (T : Finset V) (r : V), DoubleStarTree G R S Z T C J u c v r := by
  obtain ⟨r,f,tt,sz,hr,ur,inj,hf,ha,sub,inside⟩ := double_star_base
    (d.hit u us) d.split (Finset.disjoint_right.mp d.left us) zY classes cy cz vy vz uc cv uv avoid pick
  let B := ({u,c} : Finset V) ∪ J.image f
  let T := insert r (insert v B)
  have bu : u ∈ B := mem_union_left _ (mem_insert_self ..)
  have bc : c ∈ B := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have tu : u ∈ T := mem_insert_of_mem (mem_insert_of_mem bu)
  have tr : r ∈ T := mem_insert_self ..
  refine ⟨T,r,tt,sz,?_,?_,tu,mem_insert_of_mem (mem_insert_of_mem bc),
    mem_insert_of_mem (mem_insert_self ..),tr,ur,?_,⟨f,inj,hf,ha,rfl⟩⟩
  · apply Finset.Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨tu,us⟩))
    intro x hx
    obtain ⟨h,s⟩ := mem_inter.mp hx
    rcases mem_insert.mp h with rfl | h
    · exact (Finset.disjoint_left.mp d.right hr s).elim
    exact mem_singleton.mpr ((inside _ h).resolve_right (Finset.disjoint_right.mp d.left s))
  · apply Finset.Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨tr,hr⟩))
    intro x hx
    obtain ⟨h,a⟩ := mem_inter.mp hx
    apply mem_singleton.mpr
    apply (mem_insert.mp h).resolve_right
    intro h'
    exact (inside _ h').elim (fun e => Finset.disjoint_right.mp d.right us (e ▸ a))
      (Finset.disjoint_right.mp d.split.1 a)
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_self ..
  apply mem_insert_of_mem
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
  rcases mem_union.mp hx with h | h
  · rcases mem_insert.mp h with rfl | h
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_insert.mpr (.inl (mem_singleton.mp h)))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (sub h)))

/-- Every selected class with a private representative costs one leaf.
    The other two leaves are r in R and the fixed vertex v. -/
theorem double_star_selection (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    {J : Finset (Fin b)}
    (pick : ∀ i ∈ J, ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x)) :
    J.card + 2 ≤ k := by
  obtain ⟨T,r,a⟩ := double_star_witness d zY classes us cy cz vy vz uc cv uv avoid pick
  have bound := ht T a.tree.tree
  rw [a.order] at bound
  omega

omit [DecidableEq V] in
private theorem select_private {K : Finset (Fin b)}
    (common : ∀ i, ∀ x ∈ C i, G.Adj u x → G.Adj c x → i ∈ K) :
    ∀ i ∈ (Budget.tags G C u ∪ Budget.tags G C c) \ K,
      ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x) := by
  intro i hi
  obtain ⟨h,out⟩ := mem_sdiff.mp hi
  rcases mem_union.mp h with a | a
  · obtain ⟨x,hx,e⟩ := Budget.mem_tags.mp a
    exact ⟨x,hx,.inl ⟨e,fun a => out (common i x hx e a)⟩⟩
  obtain ⟨x,hx,e⟩ := Budget.mem_tags.mp a
  exact ⟨x,hx,.inr ⟨e,fun a => out (common i x hx a e)⟩⟩

omit [DecidableEq V] in
private theorem select_exclusive (G : SimpleGraph V) (C : Fin b → Finset V) (u c : V) :
    ∀ i ∈ (Budget.tags G C u ∪ Budget.tags G C c) \ (Budget.tags G C u ∩ Budget.tags G C c),
      ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x) :=
  select_private (fun _ x hx a e =>
    mem_inter.mpr ⟨Budget.mem_tags.mpr ⟨x,hx,a⟩,Budget.mem_tags.mpr ⟨x,hx,e⟩⟩)

/-- The two auxiliary leaves alone suffice. In particular no separator,
    independent set, or bound on the number of classes is needed. -/
theorem double_star_leaves (ht : TreeBound G k) (hit : Hits G u R)
    (split : Apart G Y R) (uy : u ∉ Y) (zY : Z ⊆ Y) (classes : Budget.Classes G Z C)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    (few : (Budget.tags G C u ∩ Budget.tags G C c).card ≤ 1) :
    (Budget.tags G C u).card + (Budget.tags G C c).card ≤ k := by
  obtain ⟨r,f,tree,sz,_⟩ := double_star_base hit split uy zY classes cy cz vy vz uc cv uv avoid
    (select_exclusive G C u c)
  have bound := ht _ tree.tree
  rw [sz] at bound
  have sub : (Budget.tags G C u ∩ Budget.tags G C c) ⊆ (Budget.tags G C u ∪ Budget.tags G C c) :=
    fun _ h => mem_union_left _ (mem_inter.mp h).1
  have e := card_sdiff_add_card_eq_card sub
  have add := card_union_add_card_inter (Budget.tags G C u) (Budget.tags G C c)
  omega

/-- Only classes containing a common neighbour need to be omitted when
    counting the union. The same class may meet u and c separately. -/
theorem double_star_union (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    {K : Finset (Fin b)}
    (common : ∀ i, ∀ x ∈ C i, G.Adj u x → G.Adj c x → i ∈ K) :
    (Budget.tags G C u ∪ Budget.tags G C c).card + 2 ≤ k + K.card := by
  have h := double_star_selection d ht zY classes us cy cz vy vz uc cv uv avoid (select_private common)
  have e := card_sdiff_add_card_inter (Budget.tags G C u ∪ Budget.tags G C c) K
  have a : ((Budget.tags G C u ∪ Budget.tags G C c) ∩ K).card ≤ K.card :=
    card_le_card inter_subset_right
  omega

/-- The bound with the exact loss from overlapping labels. -/
theorem double_star_fine (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z) :
    (Budget.tags G C u).card + (Budget.tags G C c).card + 2 ≤
      k + 2 * (Budget.tags G C u ∩ Budget.tags G C c).card := by
  have bound := double_star_union d ht zY classes us cy cz vy vz uc cv uv avoid
    (K := (Budget.tags G C u ∩ Budget.tags G C c)) (fun _ x hx a e =>
      mem_inter.mpr ⟨Budget.mem_tags.mpr ⟨x,hx,a⟩,Budget.mem_tags.mpr ⟨x,hx,e⟩⟩)
  have add := card_union_add_card_inter (Budget.tags G C u) (Budget.tags G C c)
  omega

/-- At most one shared label absorbs at most two units. -/
theorem double_star (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    (few : (Budget.tags G C u ∩ Budget.tags G C c).card ≤ 1) :
    (Budget.tags G C u).card + (Budget.tags G C c).card ≤ k := by
  have bound := double_star_fine d ht zY classes us cy cz vy vz uc cv uv avoid
  omega

/-- A private representative in a shared class supplies an extra leaf. -/
theorem double_star_strict (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    (few : (Budget.tags G C u ∩ Budget.tags G C c).card ≤ 1)
    (bonus : ∃ i ∈ (Budget.tags G C u ∩ Budget.tags G C c),
      ∃ x ∈ C i, (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x)) :
    (Budget.tags G C u).card + (Budget.tags G C c).card < k := by
  obtain ⟨i,hi,hx⟩ := bonus
  let J := (Budget.tags G C u ∪ Budget.tags G C c) \ (Budget.tags G C u ∩ Budget.tags G C c)
  have pick : ∀ j ∈ insert i J, ∃ x ∈ C j,
      (G.Adj u x ∧ ¬G.Adj c x) ∨ (G.Adj c x ∧ ¬G.Adj u x) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hx
    exact select_exclusive G C u c j h
  have bound := double_star_selection d ht zY classes us cy cz vy vz uc cv uv avoid pick
  rw [card_insert_of_notMem (show i ∉ J from fun h => (mem_sdiff.mp h).2 hi)] at bound
  have sub : (Budget.tags G C u ∩ Budget.tags G C c) ⊆ (Budget.tags G C u ∪ Budget.tags G C c) :=
    fun _ h => mem_union_left _ (mem_inter.mp h).1
  have e : J.card + (Budget.tags G C u ∩ Budget.tags G C c).card = (Budget.tags G C u ∪ Budget.tags G C c).card :=
    card_sdiff_add_card_eq_card sub
  have add := card_union_add_card_inter (Budget.tags G C u) (Budget.tags G C c)
  omega

/-- Equality forces one common class, and the two centres see exactly
    the same vertices of that class. The witness records all root marks. -/
theorem double_star_tight (d : Sides G R S Y I) (ht : TreeBound G k)
    (zY : Z ⊆ Y) (classes : Budget.Classes G Z C) (us : u ∈ S)
    (cy : c ∈ Y) (cz : c ∉ Z) (vy : v ∈ Y) (vz : v ∉ Z)
    (uc : G.Adj u c) (cv : G.Adj c v) (uv : ¬G.Adj u v) (avoid : ¬Hits G v Z)
    (few : (Budget.tags G C u ∩ Budget.tags G C c).card ≤ 1)
    (eq : (Budget.tags G C u).card + (Budget.tags G C c).card = k) :
    (Budget.tags G C u ∩ Budget.tags G C c).card = 1 ∧
    (∀ i ∈ (Budget.tags G C u ∩ Budget.tags G C c), ∀ x ∈ C i, G.Adj u x ↔ G.Adj c x) ∧
    ∃ (T : Finset V) (r : V), DoubleStarTree G R S Z T C
      ((Budget.tags G C u ∪ Budget.tags G C c) \ (Budget.tags G C u ∩ Budget.tags G C c)) u c v r ∧
      T.card = k + 2 := by
  have bound := double_star_fine d ht zY classes us cy cz vy vz uc cv uv avoid
  have one : (Budget.tags G C u ∩ Budget.tags G C c).card = 1 := by omega
  refine ⟨one,?_,?_⟩
  · intro i hi x hx
    constructor
    · intro e
      by_contra n
      exact (Nat.ne_of_lt (double_star_strict d ht zY classes us cy cz vy vz uc cv uv avoid
        few ⟨i,hi,x,hx,.inl ⟨e,n⟩⟩)) eq
    intro e
    by_contra n
    exact (Nat.ne_of_lt (double_star_strict d ht zY classes us cy cz vy vz uc cv uv avoid
      few ⟨i,hi,x,hx,.inr ⟨e,n⟩⟩)) eq
  obtain ⟨T,r,t⟩ := double_star_witness d zY classes us cy cz vy vz uc cv uv avoid
    (select_exclusive G C u c)
  refine ⟨T,r,t,?_⟩
  have sub : (Budget.tags G C u ∩ Budget.tags G C c) ⊆ (Budget.tags G C u ∪ Budget.tags G C c) :=
    fun _ h => mem_union_left _ (mem_inter.mp h).1
  have e := card_sdiff_add_card_eq_card sub
  have add := card_union_add_card_inter (Budget.tags G C u) (Budget.tags G C c)
  rw [t.order]
  omega

end Wow199.Alpha.Road

end

/- TwinShared -/
section
/- Read the cells starting just after the exit u. If two classes see both
   u and c, expose a c-neighbour in the earlier class and a u-neighbour
   in the later one. They need not have a common neighbour in either
   class. Cutting also at u fixes the orientation through the second run. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

section OrderedCells
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {P W S : Finset V} {F : Finset (Fin b)} {a c : ℕ} {d h g : Fin b}

/-- Keep the support of each complete cell, so separate intervals of
    whole cells can be assembled without changing the exposed tips. -/
private theorem cell_path (l : Layout G P W S F) (i : Fin b) (t : ℕ) (ht : t ≤ l.d i) :
    ∃ T, Six.Route G T (l.start i t) (l.stop i 0) ∧
      ∀ z, z ∈ T ↔ ∃ a, a ≤ t ∧ z ∈ l.atom i a := by
  induction t with
  | zero => exact ⟨_,l.route i 0 ht,fun z => by simp⟩
  | succ t ih =>
    obtain ⟨T,path,mem⟩ := ih (Nat.le_of_succ_le ht)
    have dis : Disjoint (l.atom i (t+1)) T := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      obtain ⟨a,ha,hm⟩ := (mem z).mp h
      exact Finset.disjoint_left.mp (l.sep i (t+1) ht i a (by omega)
        (.inr (by omega))) hz hm
    refine ⟨_,(l.route i (t+1) ht).join path dis (l.edge i t ht),?_⟩
    intro z
    rw [mem_union,mem]
    constructor
    · rintro (h | ⟨a,ha,hm⟩)
      · exact ⟨_,le_rfl,h⟩
      exact ⟨a,by omega,hm⟩
    rintro ⟨a,ha,hm⟩
    rcases eq_or_lt_of_le ha with rfl | h
    · exact .inl hm
    exact .inr ⟨a,Nat.le_of_lt_succ h,hm⟩

private def offset (o i : Fin b) : ℕ := (i-o).val
private def index (o : Fin b) (t : ℕ) : Fin b := o + Fin.ofNat b t

private theorem index_offset (o i : Fin b) : index o (offset o i) = i := by
  rw [index,offset,Fin.ofNat_val_eq_self,add_comm,sub_add_cancel]

private theorem offset_index (o : Fin b) (hc : c < b) : offset o (index o c) = c := by
  rw [offset,index,add_comm,add_sub_cancel_right,Fin.val_ofNat,Nat.mod_eq_of_lt hc]

private theorem index_next (o : Fin b) (w : ℕ) : index o w + 1 = index o (w+1) := by
  have eq : Fin.ofNat b w + 1 = Fin.ofNat b (w+1) := by
    apply Fin.ext
    exact (Nat.add_mod w 1 b).symm
  rw [index,index,add_assoc,eq]

private theorem before_index (h : 0 < offset g d) :
    index g (offset g d - 1) = d - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [index_next,Nat.sub_add_cancel h,index_offset]

private theorem last_index (o : Fin b) : index o (b-1) = o - 1 := by
  apply eq_sub_iff_add_eq.mpr
  rw [index_next,Nat.sub_add_cancel (NeZero.pos b),index]
  have zero : Fin.ofNat b b = 0 := by ext; simp
  rw [zero,add_zero]

private def interval (l : Layout G P W S F) (g : Fin b) (a c : ℕ) (T : Finset V) : Prop :=
  ∀ z, z ∈ T ↔ ∃ i t, t ≤ l.d i ∧ a ≤ offset g i ∧ offset g i < c ∧ z ∈ l.atom i t

private theorem interval_path (l : Layout G P W S F) (g : Fin b)
    (hac : a < c) (hc : c ≤ b) (ok : ∀ i ∈ F, a < offset g i → offset g i < c → False) :
    ∃ T, Six.Route G T (l.tip (index g a)) (l.stop (index g (c-1)) 0) ∧
      interval l g a c T := by
  change a+1 ≤ c at hac
  induction c, hac using Nat.le_induction with
  | base =>
    rw [Nat.add_sub_cancel]
    obtain ⟨T,path,mem⟩ := cell_path l (index g a) _ le_rfl
    refine ⟨T,path,?_⟩
    intro z
    rw [mem]
    constructor
    · rintro ⟨t,ht,hz⟩
      exact ⟨_,t,ht,(offset_index g hc).ge,by rw [offset_index g hc]; omega,hz⟩
    rintro ⟨i,t,ht,hi,hi',hz⟩
    have he : index g a = i := by rw [show a = offset g i by omega,index_offset]
    rw [he]
    exact ⟨t,ht,hz⟩
  | succ c h ih =>
    obtain ⟨T,path,mem⟩ := ih (by omega) (fun i hi hl hr => ok i hi hl (by omega))
    obtain ⟨D,tail,md⟩ := cell_path l (index g c) _ le_rfl
    have step : index g (c-1)+1 = index g c := by
      rw [index_next,Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have pos := offset_index g (show c < b from hc)
    have adj := l.join (index g (c-1)) (by
      rw [step]
      exact fun hi => ok _ hi (by omega) (by omega))
    rw [step] at adj
    have dis : Disjoint T D := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,t,ht,_,hi,hm⟩ := (mem z).mp hz
      obtain ⟨u,hu,hn⟩ := (md z).mp hz'
      have ne : i ≠ index g c := fun he => hi.ne ((congrArg (offset g) he).trans pos)
      exact Finset.disjoint_left.mp (l.sep _ _ ht _ _ hu (.inl ne)) hm hn
    rw [Nat.add_sub_cancel]
    refine ⟨_,path.join tail dis adj,?_⟩
    intro z
    rw [mem_union,mem z,md]
    constructor
    · rintro (⟨i,t,ht,hi,hi',hz⟩ | ⟨t,ht,hz⟩)
      · exact ⟨i,t,ht,hi,by omega,hz⟩
      exact ⟨_,t,ht,by omega,by omega,hz⟩
    rintro ⟨i,t,ht,hi,hi',hz⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | he
    · exact .inl ⟨i,t,ht,hi,hlt,hz⟩
    rw [← he,index_offset]
    exact .inr ⟨t,ht,hz⟩

private theorem interval_disjoint {l : Layout G P W S F} {A B : Finset V} {u v : ℕ}
    (left : interval l g a c A) (right : interval l g u v B) (le : c ≤ u) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,t,ht,_,hi,hm⟩ := (left z).mp hz
  obtain ⟨j,w,hw,hj,_,hn⟩ := (right z).mp hz'
  have ne : i ≠ j := fun eq => hi.not_ge (le.trans (eq.symm ▸ hj))
  exact Finset.disjoint_left.mp (l.sep i t ht j w hw (.inl ne)) hm hn

private theorem three_intervals (l : Layout G P W S {d,h}) (hg : 0 < offset g d)
    (ord : offset g d < offset g h) :
    ∃ A B D, P ⊆ A ∪ B ∪ D ∧ A ∪ B ∪ D ⊆ W ∧
      Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
      Six.Route G A (l.tip g) (l.stop (d-1) 0) ∧
      Six.Route G B (l.tip d) (l.stop (h-1) 0) ∧
      Six.Route G D (l.tip h) (l.stop (g-1) 0) := by
  have last : offset g h < b := (h-g).isLt
  obtain ⟨A,ha,ma⟩ := interval_path l g hg (ord.trans last).le (by
    intro i hi _ hi'
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega)
  obtain ⟨B,hb,mb⟩ := interval_path l g ord last.le (by
    intro i hi h1 h2
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega)
  obtain ⟨D,hd,md⟩ := interval_path l g last le_rfl (by
    intro i hi h1 _
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega)
  rw [show index g 0 = g by simp [index],before_index hg] at ha
  rw [index_offset,before_index (hg.trans ord)] at hb
  rw [index_offset,last_index] at hd
  refine ⟨A,B,D,?_,?_,interval_disjoint ma mb le_rfl,interval_disjoint ma md ord.le,
    interval_disjoint mb md le_rfl,ha,hb,hd⟩
  · intro z hz
    obtain ⟨i,t,ht,hm⟩ := l.full z hz
    rcases lt_or_ge (offset g i) (offset g d) with lo | lo
    · exact mem_union_left _ (mem_union_left _ ((ma z).mpr ⟨i,t,ht,Nat.zero_le _,lo,hm⟩))
    rcases lt_or_ge (offset g i) (offset g h) with mid | mid
    · exact mem_union_left _ (mem_union_right _ ((mb z).mpr ⟨i,t,ht,lo,mid,hm⟩))
    exact mem_union_right _ ((md z).mpr ⟨i,t,ht,mid,(i-g).isLt,hm⟩)
  intro z hz
  rw [mem_union,mem_union,ma z,mb z,md z] at hz
  rcases hz with (⟨i,t,ht,_,_,hm⟩ | ⟨i,t,ht,_,_,hm⟩) | ⟨i,t,ht,_,_,hm⟩ <;>
    exact l.sub i t ht hm

end OrderedCells

/-- This version of the simultaneous exposure keeps the original tips
    at every other index. In particular the piece just after u starts
    outside the frozen run. -/
private theorem dual_tips {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {j h : Fin b} {x y : V} {l : Loom G H S b} {m : Fin b → ℕ}
    (p : Shift l m j x) (q : Shift l m h y)
    (hm : l.allows m) (hd : Separate l m) (ne : j ≠ h) (co : Compatible p q) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j,h}, (∀ i, u.stop i 0 = l.exit i) ∧
      u.tip j = x ∧ u.tip h = y ∧ ∀ i, i ≠ j → i ≠ h → u.tip i = l.first i := by
  have pick : ∀ k, ∃ z, ∃ r : Shift l m k z,
      (k = j → z = x ∧ r.bin = p.bin) ∧ (k = h → z = y ∧ r.bin = q.bin) ∧
      (k ≠ j → k ≠ h → z = l.first k ∧ r.free) := by
    intro k
    by_cases ej : k = j
    · subst k
      exact ⟨x,p,fun _ => ⟨rfl,rfl⟩,fun e => (ne e).elim,fun hn => (hn rfl).elim⟩
    by_cases eh : k = h
    · subst k
      exact ⟨y,q,fun e => (ne e.symm).elim,fun _ => ⟨rfl,rfl⟩,fun _ hn => (hn rfl).elim⟩
    obtain ⟨r,hr⟩ := l.stay hm k
    exact ⟨_,r,fun e => (ej e).elim,fun e => (eh e).elim,fun _ _ => ⟨rfl,hr⟩⟩
  choose X A hj hh hb using pick
  have source (i : Fin b) (a : ℕ) (k : Fin b) (hn : ((A k).bin i a).Nonempty) :
      (k = j ∧ (p.bin i a).Nonempty) ∨ (k = h ∧ (q.bin i a).Nonempty) := by
    by_cases ej : k = j
    · exact .inl ⟨ej,by rwa [(hj k ej).2] at hn⟩
    by_cases eh : k = h
    · exact .inr ⟨eh,by rwa [(hh k eh).2] at hn⟩
    rw [(hb k ej eh).2 i a] at hn
    exact (not_nonempty_empty hn).elim
  have t : Team l m {j,h} X A := by
    refine ⟨hm,?_,hd,?_⟩
    · intro k hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact (hb k hk.1 hk.2).1
    intro i a k s hk hs
    rcases source i a k hk with ⟨ek,hk'⟩ | ⟨ek,hk'⟩ <;>
      rcases source i a s hs with ⟨es,hs'⟩ | ⟨es,hs'⟩
    · exact ek.trans es.symm
    · exact (co i a hk' hs').elim
    · exact (co i a hs' hk').elim
    exact ek.trans es.symm
  obtain ⟨u,ends,_,ht,_,_⟩ := t.layout_with
  exact ⟨u,ends,(ht j).trans (hj j rfl).1,(ht h).trans (hh h rfl).1,
    fun i ij ih => (ht i).trans (hb i ij ih).1⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z s : V} {n r t j b : ℕ} {R S Y U : Finset V}
  {A B D : Finset (Option V)}

/-- In cyclic order the three pieces run from y to s, from v to z
    and from x to u. The run Q has to be in the last piece. -/
private theorem cross_three (a : Strike G w p q n r t j R S Y U)
    (cover : base q n ⊆ A ∪ B ∪ D)
    (allow : A ∪ B ∪ D ⊆ base q n ∪ (middle p q r t j Y U).image some)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hy : y ∈ middle p q r t j Y U) (hv : v ∈ middle p q r t j Y U)
    (hx : x ∈ middle p q r t j Y U) (hs : s ∈ S ∪ U) (hz : z ∈ S ∪ U)
    (ec : G.Adj (q (t-1)) v) (eu : G.Adj (q t) x)
    (ey : (shield G p q r t).Adj (some (q t)) (some y))
    (ha : Six.Route (shield G p q r t) A (some y) (some s))
    (hb : Six.Route (shield G p q r t) B (some v) (some z))
    (hd : Six.Route (shield G p q r t) D (some x) (some (q t))) : False := by
  have out {T : Finset (Option V)} {i k : V} (dis : Disjoint T D)
      (hi : i ∈ middle p q r t j Y U) (hk : k ∈ S ∪ U)
      (route : Six.Route (shield G p q r t) T (some i) (some k)) :
      Disjoint T ((run q t).image some) := by
    apply Finset.disjoint_left.mpr
    intro u hu hq
    have door := (split_mask (by simpa using (mem_region.mp hi).2.2)
      (by simpa using (a.roots_free (mem_insert_of_mem hk)).2) ⟨_,hq,hu⟩ route).1
    exact Finset.disjoint_left.mp dis door hd.last
  have away := disjoint_union_left.mpr ⟨out ad hy hs ha,out bd hv hz hb⟩
  have sub : (run q t).image some ⊆ D := fun _ h =>
    (mem_union.mp (cover (core_sub a.first h))).resolve_left (Finset.disjoint_right.mp away h)
  obtain ⟨L,H,left,right,ld,qd,lh,full⟩ := a.at_door hx sub hd
  have es : (shelter G p r).Adj (q t) x :=
    ⟨eu,fun h => (a.guard.run_not_root h a.first.sep).elim,
      fun h => ((notMem_union.mp (a.mid_out hx)).1 h).elim⟩
  have ev : (shelter G p r).Adj (q (t-1)) v :=
    ⟨ec,fun h => ((mem_sdiff.mp (a.run_sub a.first.last)).2 (mem_union_left _ h)).elim,
      fun h => ((notMem_union.mp (a.mid_out hv)).1 h).elim⟩
  have mid := (right.join left lh.symm es).join a.second_line
    (disjoint_union_left.mpr ⟨qd,ld⟩) (by trivial)
  have heq : H ∪ L ∪ (run q t).image some = D := by rw [← full]; ac_rfl
  rw [heq] at mid
  have path := ((unmask_route ha).back.join mid ad ey.1.symm).join (unmask_route hb)
    (disjoint_union_left.mpr ⟨ab,bd.symm⟩) ev
  rw [show A ∪ D ∪ B = A ∪ B ∪ D by ac_rfl] at path
  exact a.old_blocked cover allow (mem_insert_of_mem (mem_image_of_mem _ hs))
    (mem_insert_of_mem (mem_image_of_mem _ hz)) path

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

/-- With the entering order starting at u, a c-contact cannot precede
    a u-contact whose label is old. The two exposed representatives
    belong to distinct classes. -/
private theorem no_later (a : Strike G w p q n r t j R S Y U)
    (eq : l.P = base q n) (ready : Ready l m)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    {g d h : Fin b} (fg : f g = q t) (ord : offset g d < offset g h)
    (old : f h ∈ S ∪ U)
    (hv : v ∈ middle p q r t j Y U) (tv : some v ∈ l.top m d) (ec : G.Adj (q (t-1)) v)
    (hx : x ∈ middle p q r t j Y U) (tx : some x ∈ l.top m h) (eu : G.Adj (q t) x) :
    False := by
  have ne : d ≠ h := fun e => ord.ne (congrArg (offset g) e)
  obtain ⟨left,_⟩ := ready.expose tv
  obtain ⟨right,clear⟩ := ready.expose tx
  obtain ⟨layout,stop,td,th,others⟩ :=
    dual_tips left right ready.valid ready.apart ne (ready.compatible left clear ne)
  by_cases gd : g = d
  · subst d
    obtain ⟨B,D,cover,allow,dis,hb,hd⟩ := layout.two_routes ne
    rw [td,stop,(labels h).2.2] at hb
    rw [th,stop,(labels g).2.2,fg] at hd
    rw [eq] at cover allow
    exact a.cross_two cover allow dis hv hx old ec eu hb hd
  have first : 0 < offset g d := Nat.pos_of_ne_zero (by
    intro zero
    have he := index_offset g d
    rw [zero,show index g 0 = g by simp [index]] at he
    exact gd he)
  have gh : g ≠ h := by
    rintro rfl
    simp [offset] at ord
  obtain ⟨A,B,D,cover,allow,ab,ad,bd,ha,hb,hd⟩ := three_intervals layout first ord
  obtain ⟨y,hy,he⟩ := mem_image.mp (l.fst_sub g)
  have ey : (shield G p q r t).Adj (some (q t)) (some y) := by
    rw [he]
    have step := l.enter (g-1)
    rw [sub_add_cancel,(labels g).2.2,fg] at step
    exact step
  rw [others g gd gh,← he,stop,(labels d).2.2] at ha
  rw [td,stop,(labels h).2.2] at hb
  rw [th,stop,(labels g).2.2,fg] at hd
  rw [eq] at cover allow
  obtain ⟨_,_,o⟩ := a.rep_open eq ready labels ⟨g,fg⟩ hv tv
  have old' := a.conceal_old hv (labels d).1 o ec
  exact cross_three a cover allow ab ad bd hy hv hx old' old ec eu ey ha hb hd

/-- The two boundary vertices have at most one common class. Membership
    in the intersection does not require a single common vertex. -/
theorem shared (a : Strike G w p q n r t j R S Y U)
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (sub : ∀ d, C d ⊆ middle p q r t j Y U)
    (top : ∀ d, ∀ v ∈ C d, some v ∈ l.top m d) :
    (tags G C (q (t-1)) ∩ tags G C (q t)).card ≤ 1 := by
  obtain ⟨g,fg⟩ := door
  let I := tags G C (q (t-1)) ∩ tags G C (q t)
  have order : ∀ d ∈ I, ∀ h ∈ I, offset g d ≤ offset g h := by
    intro d hd h hh
    by_contra! inv
    obtain ⟨v,hv,ec⟩ := mem_tags.mp (mem_inter.mp hh).1
    obtain ⟨x,hx,eu⟩ := mem_tags.mp (mem_inter.mp hd).2
    obtain ⟨z,hz,ez⟩ := mem_tags.mp (mem_inter.mp hd).1
    obtain ⟨_,_,o⟩ := a.rep_open eq ready labels ⟨g,fg⟩ (sub d hz) (top d z hz)
    have old := a.conceal_old (sub d hz) (labels d).1 o ez
    exact no_later a eq ready labels fg inv old (sub h hv) (top h v hv) ec
      (sub d hx) (top d x hx) eu
  apply card_le_one.mpr
  intro d hd h hh
  have e := le_antisymm (order d hd h hh) (order h hh d hd)
  apply inj
  exact congrArg f (by rw [← index_offset g d,← index_offset g h,e])

end Wow199.Alpha.Road.Strike

end

/- WideRows -/
section
/- Count both frozen columns for arbitrary U. The row f may use c0
   with Z when it misses A. If it hits A, keep the extra contact that
   was erased from the lower bound for the first column. -/
open SimpleGraph Finset
open scoped Classical
namespace Wow199.Alpha.Road

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {R S Y I U A B Z : Finset V} {u y f c c0 : V} {k b bonus : ℕ}
  {C : Fin b → Finset V} {pay : V → ℕ}

/-- The three branch selections may be joined at x. When x is an old
    separator, a fourth branch consisting of one vertex of R is available. -/
private theorem ordinary_row (d : Sides G R S Y I) (ht : TreeBound G k)
    {x : V} (xa : x ∉ A) (xb : x ∉ B) (xz : x ∉ Z)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z) :
    capacity G x A + capacity G x B + capacity G x Z ≤
      k + (if x ∈ S then 0 else 1) := by
  have sep : Apart G (A ∪ B) Z := by
    refine ⟨disjoint_union_left.mpr ⟨az.1,bz.1⟩,?_⟩
    intro v hv w hw
    exact (mem_union.mp hv).elim (fun h => az.2 v h w hw) (fun h => bz.2 v h w hw)
  apply (Nat.add_le_add_right (ExtraRoots.apart_capacity ab x) _).trans
  apply (ExtraRoots.apart_capacity sep x).trans
  by_cases h : x ∈ S
  · rw [ite_eq_left h,Nat.add_zero]
    have bound := row_capacity ht {Y} (by simp) (by simp) d.split
      (Finset.disjoint_right.mp d.left h) (d.hit _ h)
    rw [sum_singleton] at bound
    exact (capacity_mono (union_subset (union_subset aY bY) zY)).trans bound
  rw [ite_eq_right h]
  have out : x ∉ A ∪ B ∪ Z := notMem_union.mpr ⟨notMem_union.mpr ⟨xa,xb⟩,xz⟩
  obtain ⟨T,sub,tree,eq⟩ := capacity_witness G x (A ∪ B ∪ Z)
  have bound := ht _ tree.tree
  rw [card_insert_of_notMem (fun h => out (sub h)),eq] at bound
  omega

/-- The contact at f and a strict improvement in the ledger each use
    one unit of the allowance for the new roots. -/
private theorem wide_bound (d : Sides G R S Y I) (ht : TreeBound G k) (_four : 4 ≤ k)
    (su : Disjoint S U) (hu : u ∈ S ∪ U) (hy : y ∉ S ∪ U) (hf : f ∈ S) (_fy : f ≠ u)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z)
    (aj : Disjoint A (insert y (S ∪ U))) (bj : Disjoint B (insert y (S ∪ U)))
    (zj : Disjoint Z (insert y (S ∪ U)))
    (aLow : k ≤ (piecesAt G A ((S ∪ U).erase f)).card + 1)
    (bLow : k ≤ (piecesAt G B ((insert y (S ∪ U)).erase u)).card + 1)
    (_cY : c ∈ Y) (_cj : c ∉ insert y (S ∪ U)) (_cz : c ∉ Z) (_co : c ∉ A) (_ca : ¬ Hits G c A)
    (_uc : G.Adj u c) (classes : Budget.Classes G Z C)
    (c0Y : c0 ∈ Y) (c0b : c0 ∉ B) (c0miss : ¬ Hits G c0 B)
    (pay_le : ∀ z ∈ (insert y (S ∪ U)).erase u, pay z ≤ capacity G z Z ∨
      (z = f ∧ ¬ Hits G f A ∧ pay z ≤ capacity G f (insert c0 Z)))
    (low : k*(S ∪ U).card + bonus ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, pay z) +
      (Budget.tags G C u).card + (Budget.tags G C c).card)
    (few : (Budget.tags G C c).Nonempty → (Budget.tags G C u).card +
      (Budget.tags G C c).card ≤ k ∧ (Hits G u A → u ∈ U)) :
    k + bonus + (if Hits G f A then 1 else 0) ≤ U.card + 3 := by
  let J := insert y (S ∪ U)
  let H := J.erase u
  let extra (z : V) : ℕ := if z ∈ S then 0 else 1
  let hit (z : V) : ℕ := if Hits G z A then 1 else 0
  have uj : u ∈ J := mem_insert_of_mem hu
  have size : H.card = (S ∪ U).card := by
    have h := card_erase_add_one uj
    rw [show J.card = (S ∪ U).card + 1 from card_insert_of_notMem hy] at h
    exact Nat.add_right_cancel h
  have extras : extra u + (∑ z ∈ H, extra z) = U.card + 1 := by
    rw [show H = J.erase u from rfl,add_sum_erase _ _ uj]
    have ys : y ∉ S := fun h => hy (mem_union_left _ h)
    have old : (∑ z ∈ S, extra z) = 0 := sum_eq_zero fun _ hz => ite_eq_left hz
    have new : (∑ z ∈ U, extra z) = U.card := by
      calc
        _ = ∑ _z ∈ U, 1 := sum_congr rfl fun _ hz => ite_eq_right (Finset.disjoint_right.mp su hz)
        _ = _ := by simp
    unfold J
    rw [sum_insert hy,sum_union su,old,new,show extra y = 1 from ite_eq_right ys]
    omega
  have hits (z : V) : hit z ≤ capacity G z A := by
    by_cases e : Hits G z A
    · rw [show hit z = 1 from ite_eq_left e]
      exact capacity_positive e
    rw [show hit z = 0 from ite_eq_right e]
    exact Nat.zero_le _
  have ordinary (z : V) (hz : z ∈ J) :
      hit z + capacity G z B + capacity G z Z ≤ k + extra z :=
    (Nat.add_le_add_right (Nat.add_le_add_right (hits z) _) _).trans
      (ordinary_row d ht (Finset.disjoint_right.mp aj hz) (Finset.disjoint_right.mp bj hz)
        (Finset.disjoint_right.mp zj hz) aY bY zY ab az bz)
  have paid (z : V) (hz : z ∈ H) :
      hit z + capacity G z B + pay z ≤ k + extra z := by
    rcases pay_le z hz with h | ⟨eq,miss,h⟩
    · exact (Nat.add_le_add_left h _).trans (ordinary z (mem_of_mem_erase hz))
    subst z
    have sep : Apart G B (insert c0 Z) := by
      refine ⟨disjoint_insert_right.mpr ⟨c0b,bz.1⟩,?_⟩
      intro v hv w hw e
      rcases mem_insert.mp hw with rfl | hw
      · exact c0miss ⟨v,hv,e.symm⟩
      exact bz.2 _ hv _ hw e
    rw [show hit f = 0 from ite_eq_right miss,Nat.zero_add,
      show extra f = 0 from ite_eq_left hf,Nat.add_zero]
    have bound := row_capacity ht {Y} (by simp) (by simp) d.split
      (Finset.disjoint_right.mp d.left hf) (d.hit _ hf)
    rw [sum_singleton] at bound
    exact (Nat.add_le_add_left h _).trans ((ExtraRoots.apart_capacity sep f).trans
      ((capacity_mono (union_subset bY (insert_subset c0Y zY))).trans bound))
  have rows := sum_le_sum (s := H) paid
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    size,Nat.mul_comm _ k] at rows
  -- Restore f first and then move the contribution of u to the terminal row.
  have acount : hit f + (piecesAt G A ((S ∪ U).erase f)).card ≤
      hit u + ∑ z ∈ H, hit z := by
    rw [show H = J.erase u from rfl,add_sum_erase _ _ uj]
    have restore : (∑ z ∈ (S ∪ U).erase f, hit z) =
        (piecesAt G A ((S ∪ U).erase f)).card := by
      simp [hit,sum_boole,piecesAt]
    rw [← restore,add_sum_erase _ _ (mem_union_left U hf : f ∈ S ∪ U)]
    exact sum_le_sum_of_subset (subset_insert _ _)
  have terminal : hit u + (Budget.tags G C u).card + (Budget.tags G C c).card ≤
      k + extra u := by
    by_cases marked : (Budget.tags G C c).Nonempty
    · obtain ⟨count,paidHit⟩ := few marked
      have hx : hit u ≤ extra u := by
        by_cases e : Hits G u A
        · rw [show hit u = 1 from ite_eq_left e,
            show extra u = 1 from ite_eq_right (Finset.disjoint_right.mp su (paidHit e))]
        rw [show hit u = 0 from ite_eq_right e]
        exact Nat.zero_le _
      omega
    rw [not_nonempty_iff_eq_empty.mp marked,card_empty,Nat.add_zero]
    have leaves : (Budget.tags G C u).card ≤ capacity G u Z :=
      classes.leaves (Finset.disjoint_right.mp zj uj)
    have row := ordinary u uj
    omega
  have b' := contact_load G B H
  unfold loadAt at b'
  change k ≤ (piecesAt G B H).card + 1 at bLow
  change k*(S ∪ U).card + bonus ≤ (∑ z ∈ H, pay z) + _ + _ at low
  change k + bonus + hit f ≤ U.card + 3
  omega

/-- With one extra payment the case of equality is excluded as well. -/
theorem wide_rows (d : Sides G R S Y I) (ht : TreeBound G k) (four : 4 ≤ k)
    (hk : U.card + 3 ≤ k)
    (su : Disjoint S U) (hu : u ∈ S ∪ U) (hy : y ∉ S ∪ U) (hf : f ∈ S) (fy : f ≠ u)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z)
    (aj : Disjoint A (insert y (S ∪ U))) (bj : Disjoint B (insert y (S ∪ U)))
    (zj : Disjoint Z (insert y (S ∪ U)))
    (aLow : k ≤ (piecesAt G A ((S ∪ U).erase f)).card + 1)
    (bLow : k ≤ (piecesAt G B ((insert y (S ∪ U)).erase u)).card + 1)
    (cY : c ∈ Y) (cj : c ∉ insert y (S ∪ U)) (cz : c ∉ Z) (co : c ∉ A) (ca : ¬ Hits G c A)
    (uc : G.Adj u c) (classes : Budget.Classes G Z C)
    (c0Y : c0 ∈ Y) (c0b : c0 ∉ B) (c0miss : ¬ Hits G c0 B)
    (pay_le : ∀ z ∈ (insert y (S ∪ U)).erase u, pay z ≤ capacity G z Z ∨
      (z = f ∧ ¬ Hits G f A ∧ pay z ≤ capacity G f (insert c0 Z)))
    (low : k*(S ∪ U).card + bonus ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, pay z) +
      (Budget.tags G C u).card + (Budget.tags G C c).card)
    (few : (Budget.tags G C c).Nonempty → (Budget.tags G C u).card +
      (Budget.tags G C c).card ≤ k ∧ (Hits G u A → u ∈ U))
    (save : Hits G f A ∨ 0 < bonus) : False := by
  have lim := wide_bound d ht four su hu hy hf fy aY bY zY ab az bz aj bj zj aLow bLow
    cY cj cz co ca uc classes c0Y c0b c0miss pay_le low few
  rcases save with h | h
  · rw [ite_eq_left h] at lim
    omega
  omega

/-- Without an extra payment one more unit of slack suffices. -/
theorem weak_rows (d : Sides G R S Y I) (ht : TreeBound G k) (four : 4 ≤ k)
    (hk : U.card + 4 ≤ k)
    (su : Disjoint S U) (hu : u ∈ S ∪ U) (hy : y ∉ S ∪ U) (hf : f ∈ S) (fy : f ≠ u)
    (aY : A ⊆ Y) (bY : B ⊆ Y) (zY : Z ⊆ Y)
    (ab : Apart G A B) (az : Apart G A Z) (bz : Apart G B Z)
    (aj : Disjoint A (insert y (S ∪ U))) (bj : Disjoint B (insert y (S ∪ U)))
    (zj : Disjoint Z (insert y (S ∪ U)))
    (aLow : k ≤ (piecesAt G A ((S ∪ U).erase f)).card + 1)
    (bLow : k ≤ (piecesAt G B ((insert y (S ∪ U)).erase u)).card + 1)
    (cY : c ∈ Y) (cj : c ∉ insert y (S ∪ U)) (cz : c ∉ Z) (co : c ∉ A) (ca : ¬ Hits G c A)
    (uc : G.Adj u c) (classes : Budget.Classes G Z C)
    (c0Y : c0 ∈ Y) (c0b : c0 ∉ B) (c0miss : ¬ Hits G c0 B)
    (pay_le : ∀ z ∈ (insert y (S ∪ U)).erase u, pay z ≤ capacity G z Z ∨
      (z = f ∧ ¬ Hits G f A ∧ pay z ≤ capacity G f (insert c0 Z)))
    (low : k*(S ∪ U).card + bonus ≤ (∑ z ∈ (insert y (S ∪ U)).erase u, pay z) +
      (Budget.tags G C u).card + (Budget.tags G C c).card)
    (few : (Budget.tags G C c).Nonempty → (Budget.tags G C u).card +
      (Budget.tags G C c).card ≤ k ∧ (Hits G u A → u ∈ U)) : False := by
  have lim := wide_bound d ht four su hu hy hf fy aY bY zY ab az bz aj bj zj aLow bLow
    cY cj cz co ca uc classes c0Y c0b c0miss pay_le low few
  omega

end Wow199.Alpha.Road

end

/- WideStars -/
section
/- No hypothesis about the number of old roots is needed at the
   last edge. A genuine old root gets its extra leaf in R. A promoted
   root instead gets a leaf among the movable points of the first run. -/
open SimpleGraph Finset Wow190 Wow199.Alpha.Cross Wow199.Budget
namespace Wow199.Alpha.Road.Strike

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p q : ℕ → V}
  {w x y v z : V} {n r t j b k : ℕ} {R S Y U : Finset V}

theorem distinct_roots (a : Strike G w p q n r t j R S Y U) : p r ≠ q t := by
  have door := (a.guard.end_block a.reach a.start).1
  exact fun eq => a.pathG.path.ne a.first.le (Nat.sub_le n r)
    (a.later.trans a.before).ne (eq.symm.trans door.symm)

omit [Fintype V] in
private theorem uncage {A : Finset (Option V)} {e h : Option V}
    (path : Six.Route (K3.plus (shelter G p r)) A e h) :
    Six.Route (K3.plus G) A e h := by
  have sub : K3.plus (shelter G p r) ≤ K3.plus G := by
    intro a b edge
    cases a <;> cases b
    · exact edge
    · trivial
    · trivial
    exact edge.1
  obtain ⟨l,hl,rfl,he⟩ := path
  exact ⟨l,⟨hl.1,hl.2.1,hl.2.2.imp (fun _ _ e => sub e)⟩,rfl,he⟩

variable [NeZero b]
  {l : Loom (shield G p q r t) ((middle p q r t j Y U).image some)
    ((insert (q j) (S ∪ U)).image some) b}
  {m : Fin b → ℕ} {f : Fin b → V} {C : Fin b → Finset V}

/-- Both centres and the chosen end of Q lie outside the active
    classes. Even a shared class containing two different witnesses
    can occur at most once. -/
theorem wide_few (a : Strike G w p q n r t j R S Y U)
    (ht : TreeBound G k) (cq : K3.Clique G (run q t))
    (orig : advance G p n Y r = U)
    (uni : advance (shelter G p r) q n (Y \ (run p r ∪ U)) t = {q j})
    (eq : l.P = base q n) (ready : Ready l m) (inj : Function.Injective f)
    (labels : ∀ i, f i ∈ insert (q j) (S ∪ U) ∧ f i ≠ p r ∧ l.exit (i-1) = some (f i))
    (door : ∃ h, f h = q t)
    (classes : Budget.Classes G (middle p q r t j Y U) C)
    (top : ∀ d, ∀ v ∈ C d, some v ∈ l.top m d)
    (hit : (tags G C (q (t-1))).Nonempty) :
    (tags G C (q t)).card + (tags G C (q (t-1))).card ≤ k ∧
      (Hits G (q t) (moving G p r) → q t ∈ U) := by
  let W := Y \ (run p r ∪ U)
  let Z := middle p q r t j Y U
  let B := moving (shelter G p r) q t
  obtain ⟨d,hd⟩ := hit
  obtain ⟨v,hv,ec⟩ := mem_tags.mp hd
  have zv := classes.1 d hv
  have few : (tags G C (q t) ∩ tags G C (q (t-1))).card ≤ 1 := by
    rw [inter_comm]
    exact a.shared eq ready inj labels door classes.1 top
  have bz : Apart G B Z := by
    unfold Z middle region
    rw [← singleton_union,union_comm {q j}]
    exact a.right_apart_rest uni
  have omitC : q (t-1) ∉ B := fun h => bz.2 _ h _ zv ec
  have qb : q 0 ∈ B := mem_moving.mpr ⟨_,.base,rfl⟩
  have q0 := a.right_sub qb
  have miss : ¬G.Adj (q t) (q 0) := fun e => a.right_root_miss omitC ⟨_,qb,e⟩
  have leaves : ¬Hits G (q 0) Z := fun ⟨_,hx,e⟩ => bz.2 _ qb _ hx e
  have edge := cq _ a.first.last _ q0 (fun h => omitC (h.symm ▸ qb))
  have dis : ∀ x ∈ run q t, x ∉ Z :=
    fun _ hx hz => (mem_region.mp hz).2.2 hx
  have outside : q t ∉ W := fun h => a.live_out h a.first.sep
  have count : ∀ {T}, Hits G (q t) T → Apart G W T →
      (tags G C (q t)).card + (tags G C (q (t-1))).card ≤ k :=
    fun h split => double_star_leaves ht h split outside sdiff_subset classes
      (a.run_sub a.first.last) (dis _ a.first.last) (a.run_sub q0) (dis _ q0)
      a.second_link.1.symm edge miss leaves few
  rcases mem_union.mp a.first.sep with old | extra
  · have d₀ := a.guard.road.sides
    have split : Apart G W R := ⟨d₀.split.1.mono_left sdiff_subset,
      fun _ hx _ hy => d₀.split.2 _ (mem_sdiff.mp hx).1 _ hy⟩
    refine ⟨count (d₀.hit _ old) split,?_⟩
    obtain ⟨L,H,o⟩ := a.rep_open eq ready labels door zv (top d v hv)
    have label := a.conceal_old zv (labels d).1 o ec
    have tail := uncage o.right
    have no := a.conceal_test zv (labels d).1 o ec tail.back old
    have hs := (mem_union.mp label).resolve_right (fun h => no (a.guard.hit _ h))
    exact fun h => (a.conceal_test zv (labels d).1 o ec tail hs h).elim
  have sep := a.left_apart_rest orig
  exact ⟨count (a.guard.hit _ extra)
    ⟨sep.1.symm,fun _ hx _ hy e => sep.2 _ hy _ hx e.symm⟩,fun _ => extra⟩

end Wow199.Alpha.Road.Strike

end
