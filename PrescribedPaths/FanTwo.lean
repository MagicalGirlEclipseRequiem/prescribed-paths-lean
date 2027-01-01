import PrescribedPaths.FanMarked

/- When the fan has exactly k tips, the two directions of the original
   path suffice. Each interior interval can be made a first interval
   with either of its two exits. A middle tip then receives a leaf
   from every interval, in addition to a neighbour outside the path. -/
open SimpleGraph Finset Wow190 Wow199.Alpha Wow199.Alpha.Road
namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {P Q T R S A M U L : Finset V} {x y u v g z s : V}
  {k n a b i j t : ℕ} {p : ℕ → V}

/-- Reading two joined paths in order, all vertices of the second
    part other than its first one occur strictly after the join. -/
theorem join_line (first : Six.Route G P x y) (tail : Six.Route G T g z)
    (dis : Disjoint P T) (edge : G.Adj y g) :
    ∃ p n, Line G p n ∧ p 0 = x ∧ (∀ v, On p n v ↔ v ∈ P ∪ T) ∧
      ∃ i, p i = g ∧ i ≤ n ∧ ∀ v ∈ T, v ≠ g → ∃ j, i < j ∧ j ≤ n ∧ p j = v := by
  obtain ⟨l,hl,rfl,head,last⟩ := first
  obtain ⟨r,hr,rfl,beg,_⟩ := tail
  have h := K3.pathList_append hl hr dis last beg edge
  obtain ⟨c,d,w,hw,hp⟩ := K3.pathList_to_walk h
  have eq : c = x := by
    have e : (l ++ r).head? = some x := by rw [List.head?_append,head]; rfl
    simpa [← hw,List.head?_eq_some_head] using e
  have line : Line G w.getVert w.length :=
    ⟨fun _ _ i j => hp.getVert_injOn i j,fun _ hi => w.adj_getVert_succ hi⟩
  have mem (v : V) : On w.getVert w.length v ↔ v ∈ l.toFinset ∪ r.toFinset := by
    rw [← List.toFinset_append,List.mem_toFinset,← hw,Walk.mem_support_iff_exists_getVert]
    simp only [On,and_comm]
  have atR (i : ℕ) (hi : i < r.length) :
      l.length+i ≤ w.length ∧ w.getVert (l.length+i) = r[i] := by
    have len := w.length_support
    rw [hw,List.length_append] at len
    have pos : l.length+i < w.support.length := by rw [hw,List.length_append]; omega
    refine ⟨by omega,?_⟩
    rw [← w.support_getElem_eq_getVert pos]
    simp only [hw,List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have nz := List.length_pos_iff.mpr hr.1
  have h0 : r[0] = g := by simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem nz,Option.some.injEq] using beg
  obtain ⟨le,e⟩ := atR 0 nz
  refine ⟨_,_,line,by rw [w.getVert_zero,eq],mem,l.length,e.trans h0,le,?_⟩
  intro v hv ne
  obtain ⟨i,hi,ev⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
  have n0 : i ≠ 0 := by rintro rfl; exact ne (ev.symm.trans h0)
  obtain ⟨lo,same⟩ := atR i hi
  exact ⟨_,by omega,lo,same.trans ev⟩

/-- No allowed route, read from its free end, can touch the
    reserved set or jump across a root to an ordinary point. -/
def Quiet (G : SimpleGraph V) (R S A : Finset V) (Z : Set V) : Prop :=
  ∀ {P T : Finset V} {x y g z : V}, Six.Route G P x y → Six.Route G T g z →
    Disjoint P T → G.Adj y g → g ∈ S → z ∈ Z →
    Disjoint (P ∪ T) R → S ∪ A ⊆ P ∪ T →
    ¬Hits G x R ∧ ∀ v ∈ T, v ∉ S → ¬G.Adj x v

variable [Fintype V]

theorem Block.quiet (d : Block G M u k R S A)
    (no : ∀ p n, MarkedOrder G p n R S A → ¬Crossing G p n S) :
    Quiet G R S A Set.univ := by
  intro P T x y g z first tail dis e gs _ safe all
  obtain ⟨p,n,h,h0,mem,i,ei,_,later⟩ := join_line first tail dis e
  obtain ⟨_,_,orig⟩ := d.witness
  have ord : MarkedOrder G p n R S A :=
    ⟨h,fun v hv => (mem v).mpr (all hv),
     fun v hv onPath => Finset.disjoint_left.mp safe ((mem v).mp onPath) hv,orig.forbid⟩
  rw [← h0]
  refine ⟨d.protected_head _ _ ord,?_⟩
  intro v hv ns f
  obtain ⟨j,ij,jn,rfl⟩ := later _ hv (fun eq => ns (eq.symm ▸ gs))
  exact no _ _ ord ⟨i,j,ij,jn,ei.symm ▸ gs,ns,f⟩

/-- Disjoint connected regions with one independent mark in each.
    The union need only be closed away from R and S. -/
structure Rooms (G : SimpleGraph V) (R S A : Finset V)
    (I : Finset ℕ) (D : ℕ → Finset V) : Prop where
  outside : ∀ i ∈ I, ∀ x ∈ D i, x ∉ R ∧ x ∉ S
  conn : ∀ i ∈ I, (G.induce (D i : Set V)).Connected
  separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)
  closed : ∀ i ∈ I, ∀ x ∈ D i, ∀ y, y ∉ R → y ∉ S → G.Adj x y → ∃ j ∈ I, y ∈ D j
  marks : ∃ f : ℕ → V, (∀ i ∈ I, f i ∈ D i ∩ A) ∧ Stable G (I.image f)

/-- A fixed continuation starting at g, disjoint from B.
    Any local route through the marks of B can be put in front of it. -/
structure Outlet (G : SimpleGraph V) (R S A : Finset V) (Z : Set V) (B : Finset V)
    (g : V) : Prop where
  root : g ∈ S
  ready : ∃ x, OpenEnd G B (B ∩ A) g x
  rest : ∃ T z, Six.Route G T g z ∧ z ∈ Z ∧ Disjoint B T ∧ Disjoint T R ∧
    S ∪ A ⊆ (B ∩ A) ∪ T

variable {I : Finset ℕ} {D : ℕ → Finset V} {Z : Set V}

namespace Rooms

omit [Fintype V] in
theorem mark (r : Rooms G R S A I D) (hi : i ∈ I) : (D i ∩ A).Nonempty := by
  obtain ⟨f,hf,_⟩ := r.marks
  exact ⟨_,hf _ hi⟩

omit [Fintype V] in
theorem fresh (r : Rooms G R S A I D) (hi : i ∈ I) : Disjoint (D i) R :=
  Finset.disjoint_left.mpr fun _ h => (r.outside _ hi _ h).1

omit [Fintype V] in
/-- In particular this excludes unused vertices of another region.
    To reach its used part, add the approach in reverse order. -/
theorem isolated (r : Rooms G R S A I D) (quiet : Quiet G R S A Z)
    (hi : i ∈ I) (out : Outlet G R S A Z (D i) g)
    (e : OpenEnd G (D i) (D i ∩ A) g x) :
    ¬Hits G x R ∧ ∀ j ∈ I, i ≠ j → ¬Hits G x (D j) := by
  obtain ⟨P,ps,marks,y,path,yg⟩ := e
  obtain ⟨T,z,tail,zz,dt,tr,cov⟩ := out.rest
  have pt := dt.mono_left ps
  have pr := (r.fresh hi).mono_left ps
  have done := quiet path tail pt yg out.root zz (disjoint_union_left.mpr ⟨pr,tr⟩)
    (cov.trans (union_subset_union marks (Subset.refl T)))
  refine ⟨done.1,?_⟩
  intro j hj ne touch
  have sep := r.separate i hi j hj ne
  have hit : (D j ∩ T).Nonempty := by
    obtain ⟨m,h⟩ := r.mark hj
    obtain ⟨md,ma⟩ := mem_inter.mp h
    exact ⟨m,mem_inter.mpr ⟨md,(mem_union.mp (cov (mem_union_right S ma))).resolve_left
      (fun hm => Finset.disjoint_left.mp sep (mem_inter.mp hm).1 md)⟩⟩
  obtain ⟨W,_,sub,b,c,q,hc,bc⟩ := towards G (r.conn _ hj) inter_subset_left hit touch
    (Finset.disjoint_left.mp sep (ps path.first))
  obtain ⟨cd,ct⟩ := mem_inter.mp hc
  have ns := (r.outside _ hj _ cd).2
  by_cases xb : x = b
  · subst b
    exact done.2 _ ct ns bc
  obtain ⟨v,xv,back⟩ := drop_first q xb
  have inc : W.erase x ⊆ D j \ (D j ∩ T) :=
    fun _ h => (mem_insert.mp (sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  have subJ := inc.trans sdiff_subset
  have free : Disjoint (W.erase x) T := Finset.disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp (inc h)).2 (mem_inter.mpr ⟨subJ h,t⟩)
  have lead := back.back.join path ((sep.symm.mono_left subJ).mono_right ps) xv.symm
  have safe := disjoint_union_left.mpr ⟨(r.fresh hj).mono_left subJ,pr⟩
  have both := quiet lead tail (disjoint_union_left.mpr ⟨free,pt⟩) yg out.root zz
    (disjoint_union_left.mpr ⟨safe,tr⟩)
    (cov.trans (union_subset_union (marks.trans subset_union_right) (Subset.refl T)))
  exact both.2 _ ct ns bc

omit [Fintype V] in
/-- A selection can be enlarged inside several different regions
    simultaneously if the selected vertices miss all other regions. -/
theorem pack (r : Rooms G R S A I D) (J : Finset ℕ) (sub : J ⊆ I)
    (B : ℕ → Finset V) (inc : ∀ i ∈ J, B i ⊆ D i ∩ A) (st : ∀ i ∈ J, Stable G (B i))
    (iso : ∀ i ∈ J, ∀ x ∈ B i, ∀ j ∈ I, i ≠ j → ¬Hits G x (D j)) :
    ∃ H ⊆ A, Stable G H ∧ H.card = (I \ J).card + ∑ i ∈ J, (B i).card := by
  classical
  obtain ⟨f,hf,base⟩ := r.marks
  let C := fun i => if i ∈ J then B i else ({f i} : Finset V)
  have inside (i) (hi : i ∈ I) : C i ⊆ D i ∩ A := by
    unfold C
    split
    · exact inc _ ‹_›
    exact singleton_subset_iff.mpr (hf _ hi)
  have apart : (I : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj ne
    exact ((r.separate i hi j hj ne).mono_left
      ((inside i hi).trans inter_subset_left)).mono_right ((inside j hj).trans inter_subset_left)
  refine ⟨I.biUnion C,biUnion_subset.mpr (fun i hi => (inside i hi).trans inter_subset_right),?_,?_⟩
  · intro x hx y hy e
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    have xd := (mem_inter.mp (inside _ hi hx)).1
    have yd := (mem_inter.mp (inside _ hj hy)).1
    by_cases a : i ∈ J
    · rw [show C i = B i by simp [C,a]] at hx
      by_cases eq : i = j
      · subst j
        rw [show C i = B i by simp [C,a]] at hy
        exact st i a _ hx _ hy e
      exact iso i a _ hx j hj eq ⟨_,yd,e⟩
    by_cases b : j ∈ J
    · rw [show C j = B j by simp [C,b]] at hy
      exact iso j b _ hy i hi (fun h => a (h ▸ b)) ⟨_,xd,e.symm⟩
    simp only [C,ite_eq_right a,ite_eq_right b,mem_singleton] at hx hy
    subst x y
    exact base _ (mem_image_of_mem f hi) _ (mem_image_of_mem f hj) e
  rw [card_biUnion apart,← sum_sdiff sub]
  congr 1
  · simp only [show (I \ J).card = ∑ _i ∈ I \ J, 1 by simp]
    exact sum_congr rfl fun i hi => by simp [C,(mem_sdiff.mp hi).2]
  exact sum_congr rfl fun i hi => by simp [C,hi]

omit [Fintype V] in
theorem only_one (r : Rooms G R S A I D)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ I.card) (hi : i ∈ I)
    (hx : x ∈ D i ∩ A) (ix : ∀ j ∈ I, i ≠ j → ¬Hits G x (D j))
    (hy : y ∈ D i ∩ A) (iy : ∀ j ∈ I, i ≠ j → ¬Hits G y (D j))
    (ne : x ≠ y) : G.Adj x y := by
  by_contra no
  have st : Stable G {x,y} := by
    intro a ha b hb e
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact e.ne rfl
    · exact no e
    · exact no e.symm
    exact e.ne rfl
  obtain ⟨H,sub,sb,size⟩ := r.pack {i} (singleton_subset_iff.mpr hi) (fun _ => {x,y})
    (by intro j hj; rw [mem_singleton.mp hj]; exact insert_subset hx (singleton_subset_iff.mpr hy))
    (fun _ _ => st) (by
      intro j hj v hv
      rw [mem_singleton.mp hj]
      rcases mem_insert.mp hv with rfl | h
      · exact ix
      rw [mem_singleton.mp h]
      exact iy)
  rw [sdiff_singleton_eq_erase,sum_singleton,card_pair ne] at size
  have := bound H sub sb
  have := card_erase_add_one hi
  omega

/-- The local cut may spend one point at or inside the current exit.
    All other boundary vertices are different roots. -/
theorem contacts (r : Rooms G R S A I D) (quiet : Quiet G R S A Z)
    (hs : CutBound G k) (ur : u ∈ R)
    (hi : i ∈ I) (out : Outlet G R S A Z (D i) g)
    (cl : ∀ x ∈ D i ∩ A, OpenEnd G (D i) (D i ∩ A) g x →
      ∀ y ∈ D i ∩ A, OpenEnd G (D i) (D i ∩ A) g y → x ≠ y → G.Adj x y) :
    ∃ B ⊆ S.erase g, k ≤ B.card + 1 ∧
      ∀ s ∈ B, ∃ x, OpenEnd G (D i) (D i ∩ A) g x ∧ G.Adj x s := by
  classical
  have ng : g ∉ D i := fun h => (r.outside _ hi _ h).2 out.root
  obtain ⟨L,sub,ne,ends,upper⟩ := marked_boundary G (r.mark hi) ng out.ready cl
  have avoid (x) (hx : x ∈ L) := r.isolated quiet hi out (ends _ hx)
  have far : u ∉ closedSet G L := by
    intro h
    rcases mem_closedSet.mp h with m | ⟨x,hx,e⟩
    · exact (r.outside _ hi _ (sub m)).1 ur
    exact (avoid x hx).1 ⟨_,ur,e⟩
  let B := fringe G L \ insert g (D i)
  have small : B ⊆ S.erase g := by
    intro s h
    obtain ⟨fr,ns⟩ := mem_sdiff.mp h
    obtain ⟨_,x,hx,e⟩ := mem_fringe.mp fr
    refine mem_erase.mpr ⟨fun eq => ns (mem_insert.mpr (.inl eq)),?_⟩
    by_contra n
    obtain ⟨j,hj,m⟩ := r.closed i hi _ (sub hx) s
      (fun h => (avoid _ hx).1 ⟨s,h,e⟩) n e
    exact (avoid _ hx).2 j hj (fun eq => ns (mem_insert_of_mem (eq.symm ▸ m))) ⟨_,m,e⟩
  refine ⟨B,small,?_,?_⟩
  · have count := card_sdiff_add_card_inter (fringe G L) (insert g (D i))
    have := fringe_lower hs ne far
    unfold B
    omega
  intro s h
  obtain ⟨_,x,hx,e⟩ := mem_fringe.mp (mem_sdiff.mp h).1
  exact ⟨_,ends x hx,e⟩

theorem any_other (r : Rooms G R S A I D) (quiet : Quiet G R S A Z)
    (hs : CutBound G k) (ur : u ∈ R) (size : S.card = k)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ I.card)
    (hi : i ∈ I) (out : Outlet G R S A Z (D i) g) (ss : s ∈ S) (ne : s ≠ g) :
    ∃ x, OpenEnd G (D i) (D i ∩ A) g x ∧ G.Adj x s := by
  obtain ⟨B,sub,lo,hit⟩ := r.contacts quiet hs ur hi out (fun x hx ex y hy ey =>
    r.only_one bound hi hx (r.isolated quiet hi out ex).2 hy (r.isolated quiet hi out ey).2)
  have := card_erase_add_one out.root
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact hit _ (eq.symm ▸ mem_erase.mpr ⟨ne,ss⟩)

/-- A root with a reserved neighbour cannot receive an independent
    leaf from each of k+1 different regions. -/
theorem capacity (r : Rooms G R S A I D) (quiet : Quiet G R S A Z)
    (ht : TreeBound G k) (tip : s ∈ fringe G R)
    (J : Finset ℕ) (sub : J ⊆ I)
    (touch : ∀ i ∈ J, ∃ g, Outlet G R S A Z (D i) g ∧
      ∃ x, OpenEnd G (D i) (D i ∩ A) g x ∧ G.Adj x s) : J.card ≤ k := by
  classical
  obtain ⟨_,v,hv,vs⟩ := mem_fringe.mp tip
  let : Nonempty V := ⟨s⟩
  choose! g out f fe fs using touch
  have fd (i) (hi : i ∈ J) : f i ∈ D i := by
    obtain ⟨_,ps,_,_,path,_⟩ := fe i hi
    exact ps path.first
  have sep (i) (hi : i ∈ J) := r.isolated quiet (sub hi) (out _ hi) (fe _ hi)
  have inj : Set.InjOn f (J : Set ℕ) := by
    intro i hi j hj eq
    by_contra ne
    exact Finset.disjoint_left.mp (r.separate _ (sub hi) _ (sub hj) ne) (fd i hi) (eq.symm ▸ fd j hj)
  have miss : v ∉ J.image f := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (r.outside _ (sub hi) _ (fd _ hi)).1 hv
  have stable : Stable G (insert v (J.image f)) := by
    intro a ma b mb e
    rcases mem_insert.mp ma with rfl | ha <;> rcases mem_insert.mp mb with rfl | hb
    · exact e.ne rfl
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact (sep _ hj).1 ⟨_,hv,e.symm⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (sep _ hi).1 ⟨_,hv,e⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (sep _ hi).2 _ (sub hj) (fun h => e.ne (congrArg f h)) ⟨_,fd _ hj,e⟩
  have leaves : ∀ x ∈ insert v (J.image f), G.Adj x s := by
    intro x h
    rcases mem_insert.mp h with rfl | h
    · exact vs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact fs i hi
  have ns : s ∉ insert v (J.image f) := fun h => (leaves _ h).ne rfl
  have := ht _ (star_of_stable ns stable leaves).tree
  rw [card_insert_of_notMem ns,card_insert_of_notMem miss,card_image_of_injOn inj] at this
  omega

end Rooms

/-- The index j of an interval is the root immediately to its right,
    or n+1 at the end. The leftmost position of the interval is a j. -/
structure Slots (p : ℕ → V) (n : ℕ) (S : Finset V)
    (B : Finset ℕ) (a : ℕ → ℕ) : Prop where
  root : ∀ i, i ∈ B ↔ i ≤ n ∧ p i ∈ S
  gap : ∀ j ∈ insert (n+1) B, a j < j
  left : ∀ j ∈ insert (n+1) B, a j = 0 ∨ ∃ i ∈ B, a j = i+1
  free : ∀ j ∈ insert (n+1) B, ∀ t, a j ≤ t → t < j → p t ∉ S

variable {B : Finset ℕ} {l : ℕ → ℕ}

namespace Slots
omit [Fintype V] [DecidableEq V]

theorem bound (w : Slots p n S B l) (hj : j ∈ insert (n+1) B) : j ≤ n+1 :=
  (mem_insert.mp hj).elim (fun h => h.le)
    (fun h => ((w.root _).mp h).1.trans (Nat.le_succ _))

theorem real (_w : Slots p n S B l) (hj : j ∈ insert (n+1) B) (jn : j ≤ n) : j ∈ B :=
  (mem_insert.mp hj).resolve_left (by omega)

theorem short (w : Slots p n S B l) (hj : j ∈ insert (n+1) B) :
    l j ≤ j-1 ∧ j-1 ≤ n := by
  have := w.bound hj
  have := w.gap _ hj
  omega

theorem earlier (w : Slots p n S B l) (hi : i ∈ B) (hj : j ∈ insert (n+1) B)
    (ij : i < j) : i < l j :=
  lt_of_not_ge (fun h => w.free _ hj i h ij ((w.root i).mp hi).2)

theorem before (w : Slots p n S B l) (hi : i ∈ insert (n+1) B)
    (hj : j ∈ insert (n+1) B) (ij : i < j) : i < l j :=
  w.earlier (w.real hi (by have := w.bound hj; omega)) hj ij

theorem loc (w : Slots p n S B l) (ht : t ≤ n) (ns : p t ∉ S) :
    ∃ j ∈ insert (n+1) B, l j ≤ t ∧ t < j := by
  let C := (insert (n+1) B).filter fun j => t < j
  have ne : n+1 ∈ C := mem_filter.mpr ⟨mem_insert_self ..,by omega⟩
  obtain ⟨j,hj,best⟩ := C.exists_min_image id ⟨_,ne⟩
  obtain ⟨hj,tj⟩ := mem_filter.mp hj
  refine ⟨j,hj,?_,tj⟩
  rcases w.left _ hj with e | ⟨i,hi,e⟩
  · omega
  have ne : t ≠ i := fun h => ns (h.symm ▸ ((w.root i).mp hi).2)
  by_contra h
  have low : j ≤ i := best i (mem_filter.mpr ⟨mem_insert_of_mem hi,by omega⟩)
  have := w.gap _ hj
  omega

end Slots

omit [Fintype V] in
theorem slots_of_order (h : MarkedOrder G p n R S A) (ne : S.Nonempty) :
    ∃ B l, Slots p n S B l ∧ B.card = S.card := by
  let B := (range (n+1)).filter fun j => p j ∈ S
  have idx (j) : j ∈ B ↔ j ≤ n ∧ p j ∈ S := by
    simp only [B,mem_filter,mem_range,Nat.lt_succ_iff]
  have im : B.image p = S := by
    ext v
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      exact ((idx i).mp hi).2
    intro m
    obtain ⟨i,hi,rfl⟩ := h.pass v (mem_union_left _ m)
    exact mem_image_of_mem p ((idx i).mpr ⟨hi,m⟩)
  have inj : Set.InjOn p (B : Set ℕ) :=
    fun i hi j hj => h.line.inj ((idx i).mp hi).1 ((idx j).mp hj).1
  have size : B.card = S.card := (card_image_of_injOn inj).symm.trans (congrArg _ im)
  have bn : B.Nonempty := card_pos.mp (size.symm ▸ card_pos.mpr ne)
  have spec (j : ℕ) (hj : j ∈ insert (n+1) B) :
      ∃ a, a < j ∧ (a = 0 ∨ ∃ i ∈ B, a = i+1) ∧ ∀ t, a ≤ t → t < j → p t ∉ S := by
    have bnd : j ≤ n+1 := (mem_insert.mp hj).elim (fun e => e.le)
      (fun m => ((idx j).mp m).1.trans (Nat.le_succ _))
    let F := B.filter fun i => i < j
    by_cases fn : F.Nonempty
    · obtain ⟨i,hi,best⟩ := F.exists_max_image id fn
      obtain ⟨hi,ij⟩ := mem_filter.mp hi
      obtain ⟨low,peg⟩ := (idx _).mp hi
      have gap : i+1 < j := by
        rcases mem_insert.mp hj with rfl | m
        · obtain ⟨_,a,b,_⟩ := h.plain_after low peg
          omega
        obtain ⟨_,a,b,_⟩ := h.plain_between ij ((idx _).mp m).1 peg ((idx _).mp m).2
        omega
      refine ⟨i+1,gap,.inr ⟨i,hi,rfl⟩,?_⟩
      intro t it tj ts
      exact Nat.not_lt_of_ge (show t ≤ i from best t
        (mem_filter.mpr ⟨(idx _).mpr ⟨by omega,ts⟩,tj⟩)) it
    have real : j ∈ B := by
      apply (mem_insert.mp hj).resolve_left
      rintro rfl
      obtain ⟨i,hi⟩ := bn
      exact fn ⟨i,mem_filter.mpr ⟨hi,Nat.lt_succ_of_le ((idx _).mp hi).1⟩⟩
    obtain ⟨_,low,_⟩ := h.plain_before ((idx _).mp real).1 ((idx _).mp real).2
    exact ⟨0,by omega,.inl rfl,fun t _ tj ts =>
      fn ⟨t,mem_filter.mpr ⟨(idx _).mpr ⟨by omega,ts⟩,tj⟩⟩⟩
  choose! l gap left free using spec
  exact ⟨B,l,⟨idx,gap,left,free⟩,size⟩

omit [Fintype V] in
theorem Slots.representatives (w : Slots p n S B l) (h : MarkedOrder G p n R S A)
    (ne : B.Nonempty) :
    ∃ f : ℕ → V, (∀ j ∈ insert (n+1) B, f j ∈ block p (l j) (j-1) ∩ A) ∧
      Stable G ((insert (n+1) B).image f) := by
  let I := insert (n+1) B
  have pick (j) (hj : j ∈ I) :
      ∃ t, l j ≤ t ∧ t < j ∧ p t ∈ A ∧ ∀ z, t < z → z < j → p z ∉ S ∪ A := by
    have someMark : ∃ t, l j ≤ t ∧ t < j ∧ p t ∈ S ∪ A := by
      rcases w.left _ hj with e | ⟨i,hi,e⟩
      · have real : j ∈ B := by
          apply (mem_insert.mp hj).resolve_left
          rintro rfl
          obtain ⟨i,hi⟩ := ne
          have := w.earlier hi hj (Nat.lt_succ_of_le ((w.root _).mp hi).1)
          omega
        obtain ⟨t,tj,m⟩ := h.plain_before ((w.root _).mp real).1 ((w.root _).mp real).2
        exact ⟨_,by omega,tj,m⟩
      obtain ⟨low,peg⟩ := (w.root _).mp hi
      have := w.gap _ hj
      rcases mem_insert.mp hj with rfl | m
      · obtain ⟨t,it,tn,mark⟩ := h.plain_after low peg
        exact ⟨t,by omega,by omega,mark⟩
      obtain ⟨t,it,tj,mark⟩ := h.plain_between (show i < j by omega) ((w.root _).mp m).1
        peg ((w.root _).mp m).2
      exact ⟨t,by omega,tj,mark⟩
    obtain ⟨t,a,b,m⟩ := someMark
    let F := (range j).filter fun v => p v ∈ S ∪ A
    have ht : t ∈ F := mem_filter.mpr ⟨mem_range.mpr b,m⟩
    obtain ⟨v,hv,best⟩ := F.exists_max_image id ⟨_,ht⟩
    have av : l j ≤ v := a.trans (best _ ht)
    obtain ⟨vj,ma⟩ := mem_filter.mp hv
    have lt := mem_range.mp vj
    exact ⟨v,av,lt,(mem_union.mp ma).resolve_left (w.free _ hj v av lt),
      fun z vz zj m => vz.not_ge (best z (mem_filter.mpr ⟨mem_range.mpr zj,m⟩))⟩
  choose! f low up ma last using pick
  have ord (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ij : i < j) :
      ¬G.Adj (p (f i)) (p (f j)) := by
    have jn := w.bound hj
    have si := ((w.root i).mp (w.real hi (by omega))).2
    exact h.plain_pair (up i hi) ((w.before hi hj ij).trans_le (low j hj)) (up j hj) jn
      si (fun m => ((w.root _).mp (w.real hj m)).2) (last i hi) (last j hj)
  refine ⟨fun j => p (f j),fun j hj =>
    mem_inter.mpr ⟨block_mem (low j hj) (by have := up j hj; omega),ma j hj⟩,?_⟩
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact ord i hi j hj lt e
  · exact e.ne rfl
  exact ord j hj i hi lt e.symm

/-- Keep the order of the initial path, but give each interval a
    connected region in which it is allowed to change its route. -/
structure Strip (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (R S A : Finset V)
    (B : Finset ℕ) (l : ℕ → ℕ) (D : ℕ → Finset V) : Prop where
  ord : MarkedOrder G p n R S A
  slots : Slots p n S B l
  rooms : Rooms G R S A (insert (n+1) B) D
  seed : ∀ j ∈ insert (n+1) B, block p (l j) (j-1) ⊆ D j

theorem make_strip (h : MarkedOrder G p n R S A) (ne : S.Nonempty) :
    ∃ B l D, Strip G p n R S A B l D ∧ B.card = S.card := by
  obtain ⟨B,l,w,size⟩ := slots_of_order h ne
  let I := insert (n+1) B
  let E := fun j => block p (l j) (j-1)
  let Y := (R ∪ S)ᶜ
  have sub (j) (hj : j ∈ I) : E j ⊆ Y := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨lt,tj⟩ := mem_Icc.mp ht
    have := w.gap _ hj
    have tn := tj.trans (w.short hj).2
    exact mem_compl.mpr (notMem_union.mpr
      ⟨fun m => h.avoid _ m ⟨t,tn,rfl⟩,w.free _ hj t lt (by omega)⟩)
  have conn (j) (hj : j ∈ I) : (G.induce (E j : Set V)).Connected :=
    route_conn (block_route h.line (w.short hj).1 (w.short hj).2)
  have sep (i) (hi : i ∈ I) (j) (hj : j ∈ I) (lt : i < j) : Disjoint (E i) (E j) :=
    MarkedOrder.dis h.line (lt_of_le_of_lt (Nat.sub_le i 1) (w.before hi hj lt))
      (w.short hi).2 (w.short hj).2
  obtain ⟨D,seed,inside,con,dis,cl⟩ := domains G I E Y sub conn
    (fun i hi j hj ne => (lt_or_gt_of_ne ne).elim (sep i hi j hj)
      (fun lt => (sep j hj i hi lt).symm))
  obtain ⟨f,hf,st⟩ := w.representatives h (card_pos.mp (size.symm ▸ card_pos.mpr ne))
  refine ⟨B,l,D,⟨h,w,⟨?_,con,dis,?_,f,?_,st⟩,seed⟩,size⟩
  · exact fun i hi x hx => notMem_union.mp (mem_compl.mp (inside i hi hx))
  · exact fun i hi x hx y nr ns => cl i hi x hx y (mem_compl.mpr (notMem_union.mpr ⟨nr,ns⟩))
  exact fun j hj => inter_subset_inter (seed j hj) (Subset.refl A) (hf j hj)

namespace Strip
omit [Fintype V]

theorem pos (d : Strip G p n R S A B l D) (hj : j ∈ insert (n+1) B)
    (tn : t ≤ n) : p t ∈ D j ↔ l j ≤ t ∧ t < j := by
  refine ⟨fun h => ?_,fun h => d.seed _ hj (block_mem h.1 (by omega))⟩
  obtain ⟨i,hi,lo,up⟩ := d.slots.loc tn (d.rooms.outside _ hj _ h).2
  by_cases eq : i = j
  · subst i
    exact ⟨lo,up⟩
  exact (Finset.disjoint_left.mp (d.rooms.separate _ hi _ hj eq)
    (d.seed _ hi (block_mem lo (by omega))) h).elim

theorem marks (d : Strip G p n R S A B l D) (hj : j ∈ insert (n+1) B) :
    D j ∩ A ⊆ block p (l j) (j-1) := by
  intro x hx
  obtain ⟨dx,ax⟩ := mem_inter.mp hx
  obtain ⟨t,tn,rfl⟩ := d.ord.pass _ (mem_union_right S ax)
  obtain ⟨lo,up⟩ := (d.pos hj tn).mp dx
  exact block_mem lo (by omega)

theorem avoid (d : Strip G p n R S A B l D) (bn : b ≤ n) :
    Disjoint (block p a b) R :=
  Finset.disjoint_left.mpr fun _ h m => d.ord.avoid _ m (block_on bn h)

theorem apart (d : Strip G p n R S A B l D) (hj : j ∈ insert (n+1) B)
    (bn : b ≤ n) (gap : b < l j ∨ j ≤ a) : Disjoint (D j) (block p a b) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx m
  obtain ⟨t,ht,rfl⟩ := mem_image.mp m
  obtain ⟨lo,up⟩ := mem_Icc.mp ht
  have := (d.pos hj (up.trans bn)).mp hx
  omega

theorem read_right (d : Strip G p n R S A B l D) (hj : j ∈ B) :
    ∃ x, OpenEnd G (D j) (D j ∩ A) (p j) x := by
  have m : j ∈ insert (n+1) B := mem_insert_of_mem hj
  obtain ⟨lo,up⟩ := d.slots.short m
  have := ((d.slots.root _).mp hj).1
  have := d.slots.gap _ m
  have edge := d.ord.line.adj (j-1) (by omega)
  rw [show j-1+1 = j by omega] at edge
  exact ⟨_,_,d.seed _ m,d.marks m,_,block_route d.ord.line lo up,edge⟩

theorem read_left (d : Strip G p n R S A B l D) (hj : j ∈ insert (n+1) B)
    (e : l j = i+1) : ∃ x, OpenEnd G (D j) (D j ∩ A) (p i) x := by
  obtain ⟨lo,up⟩ := d.slots.short hj
  have edge : G.Adj (p (l j)) (p i) := by rw [e]; exact (d.ord.line.adj _ (by omega)).symm
  exact ⟨_,_,d.seed _ hj,d.marks hj,_,(block_route d.ord.line lo up).back,edge⟩

theorem at_start (d : Strip G p n R S A B l D) (hi : i ∈ B) (e : l i = 0) :
    Outlet G R S A Set.univ (D i) (p i) := by
  obtain ⟨lo,si⟩ := (d.slots.root _).mp hi
  have m : i ∈ insert (n+1) B := mem_insert_of_mem hi
  refine ⟨si,d.read_right hi,_,_,block_route d.ord.line lo le_rfl,Set.mem_univ _,
    d.apart m le_rfl (.inr le_rfl),d.avoid le_rfl,?_⟩
  intro v hv
  obtain ⟨t,tn,rfl⟩ := d.ord.pass _ hv
  rcases le_or_gt i t with it | it
  · exact mem_union_right _ (block_mem it tn)
  have pos := (d.pos m tn).mpr ⟨by omega,it⟩
  exact mem_union_left _ (mem_inter.mpr
    ⟨pos,(mem_union.mp hv).resolve_left (d.rooms.outside _ m _ pos).2⟩)

theorem at_end (d : Strip G p n R S A B l D) (hi : i ∈ B) (e : l (n+1) = i+1) :
    Outlet G R S A Set.univ (D (n+1)) (p i) := by
  obtain ⟨lo,si⟩ := (d.slots.root _).mp hi
  have m : n+1 ∈ insert (n+1) B := mem_insert_self ..
  refine ⟨si,d.read_left m e,_,_,(block_route d.ord.line (Nat.zero_le i) lo).back,Set.mem_univ _,
    d.apart m lo (.inl (by omega)),d.avoid lo,?_⟩
  intro v hv
  obtain ⟨t,tn,rfl⟩ := d.ord.pass _ hv
  rcases le_or_gt t i with it | it
  · exact mem_union_right _ (block_mem (Nat.zero_le _) it)
  have pos := (d.pos m tn).mpr ⟨by omega,by omega⟩
  exact mem_union_left _ (mem_inter.mpr
    ⟨pos,(mem_union.mp hv).resolve_left (d.rooms.outside _ m _ pos).2⟩)

/-- Replace the first interval by a route with an edge to p j.
    Rotate there. The preceding interval now exits through p i. -/
theorem from_left {f : ℕ} (d : Strip G p n R S A B l D)
    (hf : f ∈ B) (zero : l f = 0) (hi : i ∈ B) (hj : j ∈ B) (e : l j = i+1)
    (turn : OpenEnd G (D f) (D f ∩ A) (p f) x) (edge : G.Adj x (p j)) :
    Outlet G R S A Set.univ (D j) (p i) := by
  obtain ⟨P,sub,pass,y,path,link⟩ := turn
  have fm : f ∈ insert (n+1) B := mem_insert_of_mem hf
  have jm : j ∈ insert (n+1) B := mem_insert_of_mem hj
  obtain ⟨jn,_⟩ := (d.slots.root _).mp hj
  obtain ⟨inn,si⟩ := (d.slots.root _).mp hi
  have gap := d.slots.gap _ jm
  have fi : f ≤ i := by
    by_contra! h
    have := d.slots.earlier hi fm h
    omega
  have fj : f < j := by omega
  have ep := (d.apart fm inn (a := f) (.inr le_rfl)).mono_left sub
  have eq := (d.apart fm (b := n) le_rfl (a := j) (.inr fj.le)).mono_left sub
  have sep := MarkedOrder.dis (i := f) (t := j) (j := n) d.ord.line
    (show i < j by omega) inn le_rfl
  have front := (block_route d.ord.line fi inn).back.join path.back ep.symm link.symm
  have tail := front.join (block_route d.ord.line jn le_rfl) (disjoint_union_left.mpr ⟨sep,eq⟩) edge
  have sepJ := (d.rooms.separate _ jm _ fm fj.ne.symm).mono_right sub
  refine ⟨si,d.read_left jm e,_,_,tail,Set.mem_univ _,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨d.apart jm inn (.inl (by omega)),sepJ⟩,
      d.apart jm le_rfl (.inr le_rfl)⟩,
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨d.avoid inn,(d.rooms.fresh fm).mono_left sub⟩,d.avoid le_rfl⟩,?_⟩
  intro v hv
  obtain ⟨t,tn,rfl⟩ := d.ord.pass _ hv
  by_cases tj : j ≤ t
  · exact mem_union_right _ (mem_union_right _ (block_mem tj tn))
  by_cases it : i < t
  · have m := (d.pos jm tn).mpr ⟨by omega,by omega⟩
    exact mem_union_left _ (mem_inter.mpr
      ⟨m,(mem_union.mp hv).resolve_left (d.rooms.outside _ jm _ m).2⟩)
  apply mem_union_right
  apply mem_union_left
  rcases le_or_gt f t with ft | ft
  · exact mem_union_left _ (block_mem ft (by omega))
  have m := (d.pos fm tn).mpr ⟨by omega,ft⟩
  exact mem_union_right _ (pass (mem_inter.mpr
    ⟨m,(mem_union.mp hv).resolve_left (d.rooms.outside _ fm _ m).2⟩))

/-- The rotation from the opposite end uses a different witness.
    It gives the same region with the other exit. -/
theorem from_right {b : ℕ} (d : Strip G p n R S A B l D)
    (hb : b ∈ B) (last : l (n+1) = b+1) (hi : i ∈ B) (hj : j ∈ B) (e : l j = i+1)
    (turn : OpenEnd G (D (n+1)) (D (n+1) ∩ A) (p b) x) (edge : G.Adj x (p i)) :
    Outlet G R S A Set.univ (D j) (p j) := by
  obtain ⟨P,sub,pass,y,path,link⟩ := turn
  have lm : n+1 ∈ insert (n+1) B := mem_insert_self ..
  have jm : j ∈ insert (n+1) B := mem_insert_of_mem hj
  obtain ⟨jn,sj⟩ := (d.slots.root _).mp hj
  obtain ⟨inn,_⟩ := (d.slots.root _).mp hi
  have bn := ((d.slots.root _).mp hb).1
  have gap := d.slots.gap _ jm
  have jl : j < n+1 := by omega
  have jl' := d.slots.earlier hj lm jl
  have jb : j ≤ b := by omega
  have ep := (d.apart lm bn (a := j) (.inl (by omega))).mono_left sub
  have eq := (d.apart lm inn (a := 0) (.inl (by omega))).mono_left sub
  have sep := MarkedOrder.dis (i := 0) (t := j) (j := b) d.ord.line
    (show i < j by omega) inn bn
  have front := (block_route d.ord.line jb bn).join path.back ep.symm link.symm
  have tail := front.join (block_route d.ord.line (Nat.zero_le i) inn).back
    (disjoint_union_left.mpr ⟨sep.symm,eq⟩) edge
  have sepJ := (d.rooms.separate _ jm _ lm jl.ne).mono_right sub
  refine ⟨sj,d.read_right hj,_,_,tail,Set.mem_univ _,
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨d.apart jm bn (.inr le_rfl),sepJ⟩,
      d.apart jm inn (.inl (by omega))⟩,
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨d.avoid bn,(d.rooms.fresh lm).mono_left sub⟩,d.avoid inn⟩,?_⟩
  intro v hv
  obtain ⟨t,tn,rfl⟩ := d.ord.pass _ hv
  by_cases ti : t ≤ i
  · exact mem_union_right _ (mem_union_right _ (block_mem (Nat.zero_le _) ti))
  by_cases tj : t < j
  · have m := (d.pos jm tn).mpr ⟨by omega,tj⟩
    exact mem_union_left _ (mem_inter.mpr
      ⟨m,(mem_union.mp hv).resolve_left (d.rooms.outside _ jm _ m).2⟩)
  apply mem_union_right
  apply mem_union_left
  rcases le_or_gt t b with tb | tb
  · exact mem_union_left _ (block_mem (by omega) tb)
  have m := (d.pos lm tn).mpr ⟨by omega,by omega⟩
  exact mem_union_right _ (pass (mem_inter.mpr
    ⟨m,(mem_union.mp hv).resolve_left (d.rooms.outside _ lm _ m).2⟩))

end Strip

omit [Fintype V] in
theorem Strip.ends (d : Strip G p n R S A B l D) (bn : B.Nonempty) :
    ∃ f ∈ B, l f = 0 ∧ (∀ j ∈ B, f ≤ j) ∧
      ∃ b ∈ B, l (n+1) = b+1 ∧ ∀ j ∈ B, j ≤ b := by
  obtain ⟨f,hf,lo⟩ := B.exists_min_image id bn
  have fm : f ∈ insert (n+1) B := mem_insert_of_mem hf
  have lm : n+1 ∈ insert (n+1) B := mem_insert_self ..
  refine ⟨f,hf,?_,lo,?_⟩
  · rcases d.slots.left _ fm with e | ⟨i,hi,e⟩
    · exact e
    have h : f ≤ i := lo i hi
    have := d.slots.gap _ fm
    omega
  rcases d.slots.left _ lm with e | ⟨b,hb,e⟩
  · have := d.slots.earlier hf lm (Nat.lt_succ_of_le ((d.slots.root _).mp hf).1)
    omega
  refine ⟨b,hb,e,?_⟩
  intro j hj
  have := d.slots.earlier hj lm (Nat.lt_succ_of_le ((d.slots.root _).mp hj).1)
  omega

/-- Even the two rotations involving the initial end regions force
    a crossing or an extra independent mark, when the fan is tight. -/
theorem Strip.middle (d : Strip G p n R S A B l D)
    (quiet : Quiet G R S A Set.univ) (hs : CutBound G k) (ht : TreeBound G k)
    (ur : u ∈ R) (tips : S ⊆ fringe G R) (hk : 3 ≤ k) (size : S.card = k)
    (sz : B.card = S.card)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ S.card+1) : False := by
  classical
  let I := insert (n+1) B
  have bn : B.Nonempty := card_pos.mp (by omega)
  have nn : n+1 ∉ B := fun h => Nat.not_succ_le_self n ((d.slots.root _).mp h).1
  have ni : I.card = S.card+1 := by unfold I; rw [card_insert_of_notMem nn,sz]
  have cap : ∀ H ⊆ A, Stable G H → H.card ≤ I.card := by rw [ni]; exact bound
  obtain ⟨f,hf,zero,lo,b,hb,last,up⟩ := d.ends bn
  have mid : ∃ s ∈ S, s ≠ p f ∧ s ≠ p b := by
    by_contra! h
    have sub : S ⊆ {p f,p b} := by
      intro x hx
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun ne => mem_singleton.mpr (h x hx ne)))
    have := card_le_card sub
    have := card_insert_le (p f) ({p b} : Finset V)
    rw [card_singleton] at this
    omega
  obtain ⟨s,ss,sf,sb⟩ := mid
  have fm : f ∈ I := mem_insert_of_mem hf
  have lm : n+1 ∈ I := mem_insert_self ..
  have front := d.at_start hf zero
  have rear := d.at_end hb last
  have expose (j) (hj : j ∈ I) : ∃ g, Outlet G R S A Set.univ (D j) g ∧ s ≠ g := by
    by_cases jf : j = f
    · subst j
      exact ⟨_,front,sf⟩
    by_cases endpt : j = n+1
    · subst j
      exact ⟨_,rear,sb⟩
    have real := (mem_insert.mp hj).resolve_left endpt
    have fj := lt_of_le_of_ne (lo _ real) (Ne.symm jf)
    have a := d.slots.earlier hf hj fj
    rcases d.slots.left _ hj with e | ⟨i,hi,e⟩
    · omega
    have gap := d.slots.gap _ hj
    obtain ⟨jn,sj⟩ := (d.slots.root _).mp real
    obtain ⟨inn,si⟩ := (d.slots.root _).mp hi
    by_cases eq : s = p i
    · have ib : i < b := by have := up _ real; omega
      have diff := line_ne d.ord.line inn ((d.slots.root _).mp hb).1 ib.ne
      obtain ⟨x,ex,edge⟩ := d.rooms.any_other quiet hs ur size cap lm rear si diff
      exact ⟨_,d.from_right hb last hi real e ex edge,
        eq.symm ▸ line_ne d.ord.line inn jn (by omega)⟩
    have diff := line_ne d.ord.line jn ((d.slots.root _).mp hf).1 jf
    obtain ⟨x,ex,edge⟩ := d.rooms.any_other quiet hs ur size cap fm front sj diff
    exact ⟨_,d.from_left hf zero hi real e ex edge,eq⟩
  have touch (i) (hi : i ∈ I) : ∃ g, Outlet G R S A Set.univ (D i) g ∧
      ∃ x, OpenEnd G (D i) (D i ∩ A) g x ∧ G.Adj x s := by
    obtain ⟨g,out,ne⟩ := expose i hi
    exact ⟨g,out,d.rooms.any_other quiet hs ur size cap hi out ss ne⟩
  have := d.rooms.capacity quiet ht (tips ss) I (Subset.refl I) touch
  omega

/-- No first crossing and exactly k fan tips already give at least
    k+2 independent ordinary marks, with no global stability bound. -/
theorem Block.tight_gain (d : Block G M u k R S A) (hk : 3 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) (size : S.card = k)
    (no : ∀ p n, MarkedOrder G p n R S A → ¬Crossing G p n S) :
    ∃ H ⊆ A, Stable G H ∧ S.card+2 ≤ H.card := by
  by_contra! small
  obtain ⟨p,n,ord⟩ := d.witness
  obtain ⟨B,l,D,w,sz⟩ := make_strip ord (card_pos.mp (by omega))
  exact w.middle (d.quiet no) hs ht d.centre d.tips hk size sz
    (fun H sub st => Nat.le_of_lt_succ (small H sub st))

theorem Block.gain (d : Block G M u k R S A) (hk : 3 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ k+3 ≤ I.card := by
  by_contra! small
  obtain ⟨size,bound,no⟩ := d.no_cross (by omega)
    (fun I sub hu st => Nat.le_of_lt_succ (small I sub hu st))
  obtain ⟨H,sub,st,lo⟩ := d.tight_gain hk hs ht size no
  have := bound _ sub st
  omega

theorem terminal_three (hk : 3 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (no : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ I ⊆ M, u ∈ I ∧ Stable G I ∧ k+3 ≤ I.card := by
  obtain ⟨R,S,A,d⟩ := blocked (by omega : 2 ≤ k) hs no one
  exact d.gain hk hs ht

/-- Extension from a prescribed set N. Every large independent
    subset of M must lie entirely inside N. Intermediate paths
    may be changed, so there is no restriction on their support. -/
theorem extend_marks {N : Finset V} (hk : 3 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (base : Passes G N) (cover : ∀ H ⊆ M, Stable G H → k+3 ≤ H.card → H ⊆ N) :
    Passes G M := by
  classical
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases sub : M ⊆ N
    · exact base.mono sub
    obtain ⟨x,hx,nx⟩ := not_subset.mp sub
    have one := ih (M.erase x) (erase_ssubset hx)
      (fun H inc => cover H (inc.trans (erase_subset ..)))
    by_contra no
    obtain ⟨H,inc,mem,st,lo⟩ := terminal_three hk hs ht no one
    exact nx (cover H inc st lo mem)

/-- Arbitrary prescribed sets of independence at most k+2.
    No assumption on the independence of the entire graph. -/
theorem passes_two (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (small : ∀ H ⊆ M, Stable G H → H.card ≤ k+2) :
    Passes G M := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  by_cases three : 3 ≤ k
  · apply extend_marks three hs ht (Passes.point G x)
    intro H sub st lo
    have := small H sub st
    omega
  have tr := small_connectivity hc hk hs ht (by omega)
  obtain ⟨p,n,hp⟩ := Long.exists_path G x
  exact ⟨p,n,hp.toLine,fun v _ => long_spans tr hp v⟩

/-- Any one path covering the union of the large independent sets
    suffices. The path in the conclusion may have different edges. -/
theorem trace_iff_large_marks (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (cover : ∀ H : Finset V, Stable G H → k+3 ≤ H.card → H ⊆ M) :
    Trace G ↔ Passes G M := by
  classical
  constructor
  · intro tr
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨p,n,hp⟩ := Long.exists_path G x
    exact ⟨p,n,hp.toLine,fun v _ => long_spans tr hp v⟩
  intro base
  by_cases three : 3 ≤ k
  · obtain ⟨p,n,h,all⟩ := extend_marks (M := univ) three hs ht base (fun H _ => cover H)
    exact h.ham (fun v => all v (mem_univ _))
  exact small_connectivity hc hk hs ht (by omega)

end Wow199.Fan
