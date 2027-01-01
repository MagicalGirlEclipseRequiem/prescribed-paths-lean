import PrescribedPaths.OneResult
import PrescribedPaths.WideCross

/- SegmentTags -/
section
/- A run is identified by the set of later separators. The choice of
   label does not depend on which endpoints have been exposed. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
    {n i j t m : ℕ} {S R Y A : Finset V} {x z a b w : V}

noncomputable def runTag (p : ℕ → V) (n : ℕ) (S : Finset V) (v : V) : Finset ℕ := by
  classical
  exact (range (n+1)).filter fun t => p t ∈ S ∧ Before p t v

theorem mem_runTag : t ∈ runTag p n S a ↔ t ≤ n ∧ p t ∈ S ∧ Before p t a := by
  classical
  simp only [runTag,mem_filter,mem_range,Nat.lt_succ_iff]

theorem tag_at (l : Line G p n) (hi : i ≤ n) :
    t ∈ runTag p n S (p i) ↔ t ≤ n ∧ p t ∈ S ∧ i < t := by
  rw [mem_runTag]
  exact ⟨fun h => ⟨h.1,h.2.1,(before_at l h.1 hi).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,⟨_,h.2.2,rfl⟩⟩⟩

theorem tag_ne (l : Line G p n) (hit : i < t) (htj : t ≤ j) (hj : j ≤ n) (hs : p t ∈ S) :
    runTag p n S (p i) ≠ runTag p n S (p j) := by
  intro h
  have hh := (tag_at (S := S) l (by omega : i ≤ n)).mpr ⟨htj.trans hj,hs,hit⟩
  rw [h] at hh
  exact htj.not_gt ((tag_at l hj).mp hh).2.2

theorem tag_eq (l : Line G p n) (hij : i ≤ j) (hj : j ≤ n)
    (off : ∀ t, i < t → t ≤ j → p t ∉ S) :
    runTag p n S (p i) = runTag p n S (p j) := by
  ext t
  rw [tag_at l (hij.trans hj),tag_at l hj]
  exact ⟨fun h => ⟨h.1,h.2.1,lt_of_not_ge fun he => off t h.2.2 he h.2.1⟩,
    fun h => ⟨h.1,h.2.1,hij.trans_lt h.2.2⟩⟩


variable [Fintype V]

theorem Board.tag_inj (d : Board G w p n m R S Y) :
    Set.InjOn (runTag p n S) (Plus p n S : Set V) := by
  have l := d.path.toLine
  have next {i : ℕ} (hi : i < n) (si : p i ∈ S) :
      runTag p n S (p 0) ≠ runTag p n S (p (i+1)) :=
    tag_ne l (Nat.pos_of_ne_zero (by rintro rfl; exact d.first si)) (Nat.le_succ _) hi si
  intro a ha b hb eq
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · rfl
    obtain ⟨i,hi,hsi,rfl⟩ := ahead.mp hb
    exact (next hi hsi eq).elim
  obtain ⟨i,hi,si,rfl⟩ := ahead.mp ha
  rcases mem_insert.mp hb with rfl | hb
  · exact (next hi si eq.symm).elim
  obtain ⟨j,hj,sj,rfl⟩ := ahead.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (tag_ne l (show i+1 < j from (d.pair h hj.le si sj).1) (Nat.le_succ _) hj sj eq).elim
  · rfl
  exact (tag_ne l (show j+1 < i from (d.pair h hi.le sj si).1) (Nat.le_succ _) hi si eq.symm).elim

namespace Quiet
theorem tag_follows (d : Quiet G w p n m R S Y x z)
    (ha : a ∈ ends G p n) (hb : b ∉ S) (e : G.Adj a b) :
    runTag p n S a = runTag p n S b := by
  ext t
  rw [mem_runTag,mem_runTag]
  have he (ht : t ≤ n) (hs : p t ∈ S) :=
    (d.follows .base ha hb e (before_band d.board.path.toLine ht hs)).2
  exact ⟨fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(he h.1 h.2.1).mpr h.2.2⟩⟩

theorem tag_same (d : Quiet G w p n m R S Y x z) :
    ∀ a ∈ ends G p n, ∀ b ∈ ends G p n, G.Adj a b → runTag p n S a = runTag p n S b :=
  fun _ ha _ hb e => d.tag_follows ha (d.end_info .base hb).2.2 e

theorem tag_leaves (d : Quiet G w p n m R S Y x z) : runTag p n S x = runTag p n S z := by
  obtain ⟨y,hy,xy,yz⟩ := d.link
  exact (d.tag_same _ d.left _ hy xy).trans (d.tag_same _ hy _ d.right yz)

end Quiet
end Wow199.Alpha


namespace Wow199.Alpha.Quiet
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ → V}
    {n m : ℕ} {S R Y A : Finset V} {x z a b w : V} {c : Finset ℕ}

/-- Replace run starts by an independent set of exposed endpoints,
    retaining the start of every run not visited by the set. -/
theorem complete_tags (d : Quiet G w p n m R S Y x z)
    (sub : A ⊆ ends G p n) (hi : Stable G A) :
    ∃ B ⊆ Y, Stable G B ∧ A.card + (m+1) ≤ B.card + (labels A (runTag p n S)).card := by
  let L := labels A (runTag p n S)
  let U := Plus p n S
  let J := U.filter fun v => runTag p n S v ∉ L
  have hJ : J ⊆ U := filter_subset _ _
  have off {v : V} (hv : v ∈ J) := (mem_filter.mp hv).2
  have ap : Apart G A J := by
    refine ⟨Finset.disjoint_left.mpr (fun _ ha hj => off hj (mem_image_of_mem _ ha)),?_⟩
    intro v hv t ht e
    have hS := Finset.disjoint_left.mp d.board.sides.left (d.board.sides.inner (hJ ht))
    exact off ht (mem_image.mpr ⟨v,hv,d.tag_follows (sub hv) hS e⟩)
  have sj : Stable G J := fun _ hv _ ht => d.board.sides.stable _ (hJ hv) _ (hJ ht)
  refine ⟨A ∪ J,union_subset (fun _ hv => (d.end_info .base (sub hv)).2.1)
    (hJ.trans d.board.sides.inner),ap.join_stable hi sj,?_⟩
  have bound : (U \ J).card ≤ L.card := by
    have h : (U \ J).image (runTag p n S) ⊆ L := by
      intro l hl
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
      obtain ⟨hu,hj⟩ := mem_sdiff.mp hv
      exact Classical.byContradiction (fun hn => hj (mem_filter.mpr ⟨hu,hn⟩))
    rw [← card_image_of_injOn (f := runTag p n S)
      (s := U \ J) (fun _ ha _ hb => d.board.tag_inj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1)]
    exact card_le_card h
  rw [card_union_of_disjoint ap.1]
  have eq : U.card = m+1 := d.board.sides.size.trans (congrArg (·+1) d.board.size)
  rw [card_sdiff_of_subset hJ,eq] at bound
  change _ ≤ _ + L.card
  omega

theorem tag_bound (d : Quiet G w p n m R S Y x z)
    (sub : A ⊆ ends G p n) (hi : Stable G A) :
    A.card ≤ (labels A (runTag p n S)).card + 1 := by
  obtain ⟨B,hB,h,sz⟩ := d.complete_tags sub hi
  have := d.board.bound B hB h
  omega

omit [Fintype V] in
private theorem pair_independent (h : ¬G.Adj a b) : Stable G {a,b} := by
  intro v hv u hu e
  simp only [mem_insert,mem_singleton] at hv hu
  rcases hv with rfl | rfl <;> rcases hu with rfl | rfl
  · exact e.ne rfl
  · exact h e
  · exact h e.symm
  exact e.ne rfl

/-- There is only one possible nonclique label. -/
theorem tag_clique (d : Quiet G w p n m R S Y x z) (ne : c ≠ runTag p n S x) :
    ∀ a, Part (ends G p n) (runTag p n S) c a → ∀ b,
      Part (ends G p n) (runTag p n S) c b → a ≠ b → G.Adj a b := by
  intro a ha b hb diff
  by_contra no
  have hx : ({x,z} : Finset V) ⊆ ends G p n :=
    insert_subset d.left (singleton_subset_iff.mpr d.right)
  have hy : ({a,b} : Finset V) ⊆ ends G p n :=
    insert_subset ha.1 (singleton_subset_iff.mpr hb.1)
  have tx : ∀ v ∈ ({x,z} : Finset V), runTag p n S v = runTag p n S x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · rfl
    rw [mem_singleton.mp h,d.tag_leaves]
  have ty : ∀ v ∈ ({a,b} : Finset V), runTag p n S v = c := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ha.2
    rw [mem_singleton.mp h,hb.2]
  have ap : Apart G {a,b} {x,z} := by
    refine ⟨Finset.disjoint_left.mpr (fun v h g => ne ((ty v h).symm.trans (tx v g))),?_⟩
    intro v h u g e
    exact ne ((ty v h).symm.trans ((d.tag_same _ (hy h) _ (hx g) e).trans (tx u g)))
  have upper := d.tag_bound (union_subset hy hx)
    (ap.join_stable (pair_independent no) (pair_independent d.miss))
  rw [card_union_of_disjoint ap.1,card_pair diff,card_pair d.diff] at upper
  have sm : labels ({a,b} ∪ {x,z} : Finset V) (runTag p n S) ⊆ {c,runTag p n S x} := by
    intro l hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    rcases mem_union.mp hv with h | h
    · exact mem_insert.mpr (.inl (ty v h))
    exact mem_insert_of_mem (mem_singleton.mpr (tx v h))
  have := card_le_card sm
  rw [card_pair ne] at this
  omega

end Wow199.Alpha.Quiet

end

/- LabelGap -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

/-- Take a representative only for labels actually present in the
    contact set. Distinct labels have no edge between their representatives.
    No adjacency within a single label is needed. -/
private theorem stable_representatives {V I : Type} [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {f : V → I} (w : V) (C : Finset V)
    (same : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → f x = f y) :
    ∃ L ⊆ C, Stable G L ∧ L.card = (C.image f).card := by
  have pick : ∀ i : I, ∃ x : V, i ∈ C.image f → x ∈ C ∧ f x = i := by
    intro i
    by_cases hi : i ∈ C.image f
    · obtain ⟨x,hx,e⟩ := mem_image.mp hi
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    exact ⟨w,fun h => (hi h).elim⟩
  choose rep right using pick
  refine ⟨(C.image f).image rep,?_,?_,card_image_of_injOn ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (right i hi).1
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨u,ui⟩ := right i hi
    obtain ⟨v,vj⟩ := right j hj
    exact e.ne (congrArg rep (ui.symm.trans ((same _ u _ v e).trans vj)))
  intro i hi j hj e
  exact (right i hi).2.symm.trans ((congrArg f e).trans (right j hj).2)

/-- Every gap containing a separator has at most k incident labels.
    A nontrivial spine pays for two vertices besides the marked leaves.
    For a singleton spine an exterior neighbor supplies the second vertex. -/
theorem Gap.local_mark_bound {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V}
    {R S Y J : Finset V} {w : V} {f : V → I} {b : ℕ × ℕ}
    (h : Gap p n (ends G p n) b) (hp : Long G w p n) (hm : ∀ z ∈ R, ¬On p n z)
    (d : Sides G R S Y J) (hin : ends G p n ⊆ Y) (ht : TreeBound G k)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (hs : ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S) :
    (marks G p (ends G p n) f b).card ≤ k := by
  obtain ⟨L,sub,stable,count⟩ := stable_representatives w (contacts G p (ends G p n) b)
    (fun x hx y hy => hcl x (contacts_sub hx) y (contacts_sub hy))
  change L.card = (marks G p (ends G p n) f b).card at count
  have hl : L ⊆ ends G p n := sub.trans contacts_sub
  obtain ⟨Q,hQ,inside,left,right⟩ := h.spine hp.toLine
  have dis := h.off_block.mono inside hl
  have tree : Sprout G (Q ∪ L) := by
    apply add_leaves hQ L dis stable
    intro z hz
    obtain ⟨u,hu,e⟩ : ∃ u ∈ Q, G.Adj z u := by
      rcases (mem_contacts.mp (sub hz)).2 with e | e
      · exact ⟨_,left,e⟩
      exact ⟨_,right,e⟩
    refine ⟨u,⟨hu,e⟩,?_⟩
    rintro v ⟨hv,e'⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (inside hv)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (inside hu)
    exact congrArg p (h.unique_contact hp.toLine (hl hz) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 e' e)
  rw [← count]
  by_cases he : b.1 = b.2
  · obtain ⟨i,li,ri,si⟩ := hs
    have ie : i = b.1 := by omega
    subst i
    obtain ⟨z,hz,edge⟩ := d.hit _ si
    have fresh : z ∉ Q ∪ L := by
      intro mem
      rcases mem_union.mp mem with hq | hL
      · exact hm z hz (block_on h.lt.le (inside hq))
      exact Finset.disjoint_left.mp d.split.1 (hin (hl hL)) hz
    have only : ∀ x ∈ Q ∪ L, G.Adj z x → x = p b.1 := by
      intro x hx e
      rcases mem_union.mp hx with hq | hL
      · have hb := inside hq
        simpa [block,← he] using hb
      exact (d.split.2 _ (hin (hl hL)) z hz e.symm).elim
    have bound := ht _ (tree.grow z _ fresh (mem_union_left _ left) edge.symm only).tree
    rw [card_insert_of_notMem fresh,card_union_of_disjoint dis] at bound
    have := card_pos.mpr hQ.inhabited
    omega
  have ne := hp.ne (h.ord.trans h.lt.le) h.lt.le he
  have two := card_le_card (insert_subset left (singleton_subset_iff.mpr right))
  rw [card_pair ne] at two
  have bound := ht _ tree.tree
  rw [card_union_of_disjoint dis] at bound
  omega

end Wow199

end

/- LocalDegree -/
section
/- One endpoint label at a time. Adjacent endpoints have equal labels.
   Only the specified label c is required to be a clique. -/
open SimpleGraph Finset Wow190
namespace Wow199

private structure LabelCell {V I : Type} (G : SimpleGraph V) (X : Finset V)
    (f : V → I) (c : I) : Prop where
  closed : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x = f y
  clique : ∀ x, Part X f c x → ∀ y, Part X f c y → x ≠ y → G.Adj x y

namespace LabelCell
variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {f : V → I} {c : I}
    {p q : ℕ → V} {n k j : ℕ} {x y u : V}

private theorem across (a : LabelCell G X f c) (hx : Part X f c x) (hy : y ∈ X)
    (e : G.Adj x y) : Part X f c y :=
  ⟨hy,(a.closed x hx.1 y hy e).symm.trans hx.2⟩

variable [Fintype V]

/-- From any member of the initial clique, rotating one place at a
    time shows that every preceding vertex belongs to that clique. -/
private theorem initial (a : LabelCell G (ends G p n) f c) (l : Line G p n)
    (h : Reach G p n q) (h0 : Part (ends G p n) f c (q 0)) :
    Run (ends G p n) f c q n := by
  intro i j m _ hjm hm _ hlast
  have hq := h.line l
  induction m, hjm using Nat.le_induction with
  | base => exact hlast
  | succ m _ ih =>
    have e := a.clique _ h0 _ hlast (line_ne hq (Nat.zero_le _) hm (by omega))
    have prev : q m ∈ ends G p n := h.prev_mem hm e
    exact ih (by omega) (a.across hlast prev (hq.adj m hm).symm)

/-- Transport a single run back to the original ordering. If two members
    straddle a turn, the pivot belongs to the class in the turned order,
    hence its old first vertex belongs to the class too. -/
private theorem back (a : LabelCell G (ends G p n) f c) (l : Line G p n)
    (h : Reach G p n q) : Run (ends G p n) f c q n → Run (ends G p n) f c p n := by
  induction h with
  | base => exact id
  | @flip q h ih =>
    intro hr
    apply ih
    intro i j m hij hjm hmn hi hm
    have eq (t : ℕ) (ht : t ≤ n) : rev q n (n-t) = q t := by
      rw [rev,Nat.sub_sub_self ht]
    rw [← eq j (by omega)]
    exact hr (n-m) (n-j) (n-i) (by omega) (by omega) (by omega)
      (by rwa [eq m hmn]) (by rwa [eq i (by omega)])
  | @rotate q h t ht e ih =>
    intro hr
    apply ih
    intro i j m hij hjm hmn hi hm
    have early (s : ℕ) (hs : s < t) : turn q t (t-1-s) = q s := by
      rw [turn,ite_eq_left (by omega),show t-1-(t-1-s) = s by omega]
    have late (s : ℕ) (hs : t ≤ s) : turn q t s = q s := by
      rw [turn,ite_eq_right hs.not_gt]
    by_cases hmt : m < t
    · rw [← early j (by omega)]
      exact hr (t-1-m) (t-1-j) (t-1-i) (by omega) (by omega) (by omega)
        (by rwa [early m hmt]) (by rwa [early i (by omega)])
    by_cases hit : t ≤ i
    · rw [← late j (by omega)]
      exact hr i j m hij hjm hmn (by rwa [late i hit]) (by rwa [late m (by omega)])
    have pivot := hr (t-1-i) t m (by omega) (by omega) hmn
      (by rwa [early i (by omega)]) (by rwa [late m (by omega)])
    rw [late t le_rfl] at pivot
    exact a.initial l h (a.across pivot h.first e.symm) i j m hij hjm hmn hi hm

private theorem head (a : LabelCell G (ends G p n) f (f (q 0))) (hc : G.Connected)
    (hp : Sealed G p n) (ho : ¬On p n u) (hq : Reach G p n q) :
    ∃ j, HeadRun G p q n f j := by
  classical
  have first : Part (ends G p n) f (f (q 0)) (q 0) := ⟨hq.first,rfl⟩
  let J := (range (n+1)).filter (fun i => Part (ends G p n) f (f (q 0)) (q i))
  obtain ⟨j,hj,maximal⟩ := J.exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),first⟩⟩
  obtain ⟨hjn,last⟩ := mem_filter.mp hj
  have le := Nat.le_of_lt_succ (mem_range.mp hjn)
  have lt : j < n := by
    apply lt_of_le_of_ne le
    rintro rfl
    exact hq.separate hc hp ho (a.clique _ first _ last
      (line_ne (hq.line hp.toLine) (Nat.zero_le _) le_rfl (hp.pos hc ho).ne))
  have cover (i : ℕ) (hi : i ≤ n) : Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j :=
    ⟨fun h => maximal i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩),
      fun h => a.initial hp.toLine hq first 0 i j (Nat.zero_le _) h le first last⟩
  refine ⟨j,lt,cover,fun h => ?_⟩
  have := (cover _ lt).mp (a.across last h ((hq.line hp.toLine).adj _ lt))
  omega

variable [DecidableEq V] [DecidableEq I]

/-- Use only rotations fixing the suffix from j+1 onwards. All the
    vertices before j can be exposed. If j cannot be exposed, the cut
    uses q j in place of the nearest pivot. -/
private theorem pivot_count (a : LabelCell G (ends G p n) f (f (q 0)))
    (hp : Sealed G p n) (ho : ¬On p n u) (hs : CutBound G k) (hq : Reach G p n q)
    (h : HeadRun G p q n f j) : k ≤ (pivots G p q n f).card := by
  classical
  let J := moving G q (j+1)
  let target := fun i => if i = j+1 ∧ q j ∉ J then q j else q i
  let C := (pivots G p q n f).image target
  have line := hq.line hp.toLine
  have front : J ⊆ ShortHead.front q (j+1) :=
    ShortHead.moving_front (ShortHead.line_part line h.lt) (Nat.zero_lt_succ _)
  have sub (x : V) (hx : x ∈ J) : Part (ends G p n) f (f (q 0)) x := by
    obtain ⟨i,hi,rfl⟩ := ShortHead.mem_front.mp (front hx)
    exact (h.cover i (hi.le.trans h.lt)).mpr (Nat.le_of_lt_succ hi)
  have first : q 0 ∈ J := LeftReach.first .base
  have early (i : ℕ) (hi : i < j) : LeftReach G q (j+1) (turn q (i+1)) := by
    have lim : i+1 ≤ n := hi.trans_le h.lt.le
    exact .rotate .base (by omega) (a.clique _ (sub _ first) _ ((h.cover _ lim).mpr hi)
      (line_ne line (Nat.zero_le _) lim (by omega)))
  have near := mem_pivots.mpr (h.near hp.toLine hq)
  have outside (i : ℕ) (hi : i ∈ pivots G p q n f) :
      target i ∉ J ∧ On p n (target i) := by
    have piv := mem_pivots.mp hi
    unfold target
    split
    next h' => exact ⟨h'.2,hq.same.mp ⟨_,h.lt.le,rfl⟩⟩
    next => exact ⟨fun he => piv.off (sub _ he).1,hq.same.mp ⟨_,piv.le,rfl⟩⟩
  have out : u ∉ J := fun hu => ho (end_on (sub _ hu).1)
  have nu : u ∉ C := by
    intro hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact ho (outside i hi).2
  have nf : q 0 ∉ C := by
    intro hf
    obtain ⟨i,hi,he⟩ := mem_image.mp hf
    exact (outside i hi).1 (he.symm ▸ first)
  refine le_trans (hs C (closed_cut first out nf nu ?_)) card_image_le
  intro x hx y e
  have px := sub x hx
  obtain ⟨v,hv,h0⟩ := mem_moving.mp hx
  have ex : Expose G q n j x :=
    ⟨v,hv.extend h.lt .base,h0,fun _ ht => hv.fixed ht⟩
  have on : On p n y := (hv.extend h.lt .base |>.reach hq).stays hp (h0.symm ▸ e)
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr on
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact .inl (by simpa [turn] using (early i hij).first)
  · by_cases hj : q i ∈ J
    · exact .inl hj
    exact .inr (mem_image.mpr ⟨_,near,by simp [target,hj]⟩)
  have off : q i ∉ ends G p n := fun hi' =>
    hji.not_ge ((h.cover i hi).mp (a.across px hi' e))
  by_cases step : i = j+1
  · subst i
    have last : q j ∈ J := by
      obtain ⟨t,ht,rfl⟩ := ShortHead.mem_front.mp (front hx)
      rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl | lt
      · exact hx
      have edge : G.Adj (turn q (t+1) 0) (turn q (t+1) (j+1)) := by
        simpa [turn,show ¬j+1 < t+1 by omega] using e
      have hm := ((early t lt).rotate le_rfl edge).first
      simpa [turn,show ¬j < t+1 by omega] using hm
    exact .inr (mem_image.mpr ⟨_,near,by simp [target,last]⟩)
  exact .inr (mem_image.mpr ⟨i,mem_pivots.mpr (h.pivot hq px ex (by omega) hi off e),
    by simp [target,step]⟩)

end LabelCell

/-- A clique label occupies a single interval of the initial path. -/
theorem local_label_run {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {f : V → I} {c : I}
    (l : Line G p n)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f c x → ∀ y,
      Part (ends G p n) f c y → x ≠ y → G.Adj x y) : Run (ends G p n) f c p n := by
  have a : LabelCell G (ends G p n) f c := ⟨hcl,clique⟩
  intro i j m hij hjm hmn hi hm
  obtain ⟨q,hq,he⟩ := mem_ends.mp hi.1
  have first : Part (ends G p n) f c (q 0) := he.symm ▸ hi
  exact a.back l hq (a.initial l hq first) i j m hij hjm hmn hi hm

/-- A single clique label touches at least k different gaps. -/
theorem local_label_degree {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V}
    {u : V} {f : V → I} {c : I} (hc : G.Connected) (hp : Sealed G p n)
    (ho : ¬On p n u) (hs : CutBound G k)
    (hcl : ∀ x ∈ ends G p n, ∀ y ∈ ends G p n, G.Adj x y → f x = f y)
    (clique : ∀ x, Part (ends G p n) f c x → ∀ y,
      Part (ends G p n) f c y → x ≠ y → G.Adj x y)
    (mem : c ∈ labels (ends G p n) f) :
    k ≤ ((gaps p n (ends G p n)).filter
      (fun b => c ∈ marks G p (ends G p n) f b)).card := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp mem
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  have a : LabelCell G (ends G p n) f (f (q 0)) := ⟨hcl,clique⟩
  obtain ⟨j,hj⟩ := a.head hc hp ho hq
  apply (a.pivot_count hp ho hs hq hj).trans
  choose! first last view using fun b (hb : b ∈ gaps p n (ends G p n)) =>
    (mem_gaps.mp hb).orientation hq
  apply card_le_card_of_surjOn first
  intro i hi
  have pivot := mem_pivots.mp hi
  obtain ⟨x,hx,e⟩ := pivot.hit
  obtain ⟨b,hb,port⟩ := at_port hp hx.1 e pivot.off
  have h := mem_portals.mp port
  refine ⟨b,mem_filter.mpr ⟨hb,mem_marks.mpr ⟨x,hx,?_⟩⟩,
    pivot.starts hp.toLine hq (view b hb) h⟩
  rcases h with he | he
  · exact .inl (he ▸ e)
  exact .inr (he ▸ e)

end Wow199

end

/- RootGaps -/
section
/- Only gaps containing a separator need to be charged. They are
   fewer than the active runs even if a run itself has many gaps. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha
variable {V : Type} [DecidableEq V] {p : ℕ → V} {n m k : ℕ}
    {S R Y X : Finset V} {b : ℕ × ℕ} {G : SimpleGraph V}

noncomputable def rootGaps (p : ℕ → V) (n : ℕ) (X S : Finset V) : Finset (ℕ × ℕ) := by
  classical
  exact (gaps p n X).filter fun b => ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S

omit [DecidableEq V] in
theorem mem_rootGaps : b ∈ rootGaps p n X S ↔
    Gap p n X b ∧ ∃ i, b.1 ≤ i ∧ i ≤ b.2 ∧ p i ∈ S := by
  classical
  rw [rootGaps,mem_filter,mem_gaps]

theorem rootGaps_lt (l : Line G p n) (hn : p n ∈ X) :
    (rootGaps p n X S).card < (labels X (runTag p n S)).card := by
  let f := runTag p n S
  have last : f (p n) ∈ labels X f := mem_labels.mpr ⟨_,hn,rfl⟩
  have distinct {b : ℕ × ℕ} (hb : b ∈ rootGaps p n X S) {j : ℕ}
      (h : b.2 < j) (hj : j ≤ n) : f (p (b.1-1)) ≠ f (p j) := by
    obtain ⟨g,i,hi,hi',hs⟩ := mem_rootGaps.mp hb
    have := g.pos
    exact tag_ne l (by omega : b.1-1 < i) (by omega) hj hs
  have inj : Set.InjOn (fun b : ℕ × ℕ => f (p (b.1-1))) (rootGaps p n X S : Set (ℕ × ℕ)) := by
    intro a ha b hb eq
    have g := (mem_rootGaps.mp ha).1
    have h := (mem_rootGaps.mp hb).1
    have ga := g.ord
    have gb := h.ord
    have la := g.lt
    have lb := h.lt
    have pa := g.pos
    have pb := h.pos
    rcases lt_trichotomy a.1 b.1 with he | he | he
    · have lt : a.2 < b.1-1 := lt_of_not_ge fun le => g.off _ (by omega) le h.prev
      exact (distinct ha lt (by omega) eq).elim
    · exact g.eq_of_meet h le_rfl ga he.ge (he.le.trans gb)
    have lt : b.2 < a.1-1 := lt_of_not_ge fun le => h.off _ (by omega) le g.prev
    exact (distinct hb lt (by omega) eq.symm).elim
  have le : (rootGaps p n X S).card ≤ ((labels X f).erase (f (p n))).card := by
    rw [← card_image_of_injOn inj]
    apply card_le_card
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    have g := (mem_rootGaps.mp ha).1
    exact mem_erase.mpr ⟨distinct ha g.lt le_rfl,mem_labels.mpr ⟨_,g.prev,rfl⟩⟩
  exact le.trans_lt (card_erase_lt_of_mem last)

namespace Quiet
variable [Fintype V] {w x z : V} {c : Finset ℕ}

theorem tag_flanks (d : Quiet G w p n m R S Y x z) (g : Gap p n (ends G p n) b)
    (no : b ∉ rootGaps p n (ends G p n) S) :
    ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ S ∧
      runTag p n S (p (b.1-1)) = runTag p n S (p j) := by
  have a := g.pos
  have noS : ∀ j, b.1-1 ≤ j → j ≤ b.2+1 → p j ∉ S := by
    intro j hj hj'
    by_cases e : j = b.1-1
    · rw [e]
      exact (d.end_info .base g.prev).2.2
    by_cases f : j = b.2+1
    · rw [f]
      exact (d.end_info .base g.next).2.2
    exact fun h => no (mem_rootGaps.mpr ⟨g,j,by omega,by omega,h⟩)
  intro j hj hj'
  exact ⟨noS j hj hj',tag_eq d.board.path.toLine hj (hj'.trans g.lt)
    (fun i hi hi' => noS _ hi.le (hi'.trans hj'))⟩

variable [DecidableRel G.Adj]

theorem tag_degree (d : Quiet G w p n m R S Y x z) (hc : G.Connected) (hs : CutBound G k)
    (mem : c ∈ labels (ends G p n) (runTag p n S)) (ne : c ≠ runTag p n S x) :
    k ≤ ((rootGaps p n (ends G p n) S).filter
      (fun b => c ∈ marks G p (ends G p n) (runTag p n S) b)).card := by
  obtain ⟨u,hu⟩ := d.board.sides.exterior
  have run := local_label_run d.board.path.toLine d.tag_same (d.tag_clique ne)
  apply (local_label_degree hc (Sealed.ofLong d.board.path) (d.board.missed _ hu)
    hs d.tag_same (d.tag_clique ne) mem).trans
  apply card_le_card
  intro b hb
  obtain ⟨hg,hm⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨?_,hm⟩
  by_contra no
  have g := mem_gaps.mp hg
  have all := d.tag_flanks g no
  have pos := g.pos
  have ord := g.ord
  have at_edge (j : ℕ) (hj : b.1 ≤ j) (hj' : j ≤ b.2)
      {a : V} (ha : Part (ends G p n) (runTag p n S) c a)
      (e : G.Adj a (p j)) : runTag p n S (p (b.1-1)) = c := by
    obtain ⟨out,eq⟩ := all j (by omega) (by omega)
    exact eq.trans ((d.tag_follows ha.1 out e).symm.trans ha.2)
  obtain ⟨a,ha,e⟩ := mem_marks.mp hm
  have left : runTag p n S (p (b.1-1)) = c :=
    e.elim (at_edge _ le_rfl ord ha) (at_edge _ ord le_rfl ha)
  have right := (all (b.2+1) (by omega) le_rfl).2.symm.trans left
  exact g.off _ le_rfl ord (run _ b.1 _ (by omega : b.1-1 ≤ b.1)
    (by omega : b.1 ≤ b.2+1) g.lt ⟨g.prev,left⟩ ⟨g.next,right⟩).1

/-- Even an arbitrary exceptional label occurs at a gap with a separator. -/
theorem tag_incident (d : Quiet G w p n m R S Y x z)
    (mem : c ∈ labels (ends G p n) (runTag p n S)) :
    ∃ b ∈ rootGaps p n (ends G p n) S,
      c ∈ marks G p (ends G p n) (runTag p n S) b := by
  have home : Reach G p n p := .base
  have l := d.board.path.toLine
  by_cases hc : c = runTag p n S (p n)
  · obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by rw [d.board.size]; have := d.board.four; omega)
    obtain ⟨i,hi,rfl⟩ := d.board.onPath _ hs
    let J := (range (n+1)).filter fun j => p j ∈ S
    obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩⟩
    obtain ⟨hj,hsj⟩ := mem_filter.mp hj
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    have off : p j ∉ ends G p n := fun h => (d.end_info .base h).2.2 hsj
    obtain ⟨b,hb,lo,hi⟩ := index_gap home.first home.last hjn off
    have g := mem_gaps.mp hb
    have eq : runTag p n S (p (b.2+1)) = c := by
      rw [hc]
      apply tag_eq l g.lt le_rfl
      intro t ht ht' hst
      have : t ≤ j := hmax t (mem_filter.mpr ⟨mem_range.mpr (by omega),hst⟩)
      omega
    exact ⟨b,mem_rootGaps.mpr ⟨g,j,lo,hi,hsj⟩,
      mem_marks.mpr ⟨_,⟨g.next,eq⟩,.inr (l.adj b.2 g.lt).symm⟩⟩
  obtain ⟨a,ha,ea⟩ := mem_labels.mp mem
  obtain ⟨i,hi,rfl⟩ := end_on ha
  let J := (range (n+1)).filter fun j => p j ∈ ends G p n ∧ runTag p n S (p j) = c
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),ha,ea⟩⟩
  obtain ⟨hj,hE,eq⟩ := mem_filter.mp hj
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have lt : j < n := lt_of_le_of_ne hjn (by rintro rfl; exact hc eq.symm)
  have off : p (j+1) ∉ ends G p n := by
    intro h
    have e := (d.tag_same _ hE _ h (l.adj j lt)).symm.trans eq
    have : j+1 ≤ j := hmax (j+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),h,e⟩)
    omega
  obtain ⟨b,hb,lo,hi⟩ := index_gap home.first home.last lt off
  have g := mem_gaps.mp hb
  have le : b.1 = j+1 := by
    by_contra ne
    exact g.off j (by omega) (by omega) hE
  refine ⟨b,?_,mem_marks.mpr ⟨_,⟨hE,eq⟩,.inl (by rw [le]; exact l.adj j lt)⟩⟩
  by_contra no
  have e := (d.tag_flanks g no (b.2+1) (by omega) le_rfl).2
  rw [le,Nat.add_sub_cancel,eq] at e
  have := g.lt
  have : b.2+1 ≤ j := hmax (b.2+1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),g.next,e.symm⟩)
  omega

end Quiet
end Wow199.Alpha
namespace Wow199.Alpha

/-- Every label with one possible exception pays at least k.
    The one extra incidence contradicts the gap budget. -/
theorem tag_comparison {I B : Type} [DecidableEq I] (X : Finset I)
    (F : Finset B) (M : B → Finset I) (k : ℕ) {e : I}
    (size : F.card < X.card) (mem : e ∈ X) (hit : ∃ b ∈ F, e ∈ M b)
    (deg : ∀ c ∈ X, c ≠ e → k ≤ (F.filter fun b => c ∈ M b).card)
    (cap : ∀ b ∈ F, (M b).card ≤ k) : False := by
  let u := fun c => (F.filter fun b => c ∈ M b).card
  have lower : (X.erase e).card * k ≤ ∑ c ∈ X.erase e, u c := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun c hc => deg c (mem_erase.mp hc).2 (mem_erase.mp hc).1
  have upper : ∑ c ∈ X, u c ≤ F.card * k := by
    calc
      ∑ c ∈ X, u c = ∑ b ∈ F, (X.filter fun c => c ∈ M b).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun c b => c ∈ M b)
          (s := X) (t := F)
      _ ≤ ∑ _b ∈ F, k := by
        apply sum_le_sum
        intro b hb
        rw [filter_mem_eq_inter]
        exact (card_le_card inter_subset_right).trans (cap b hb)
      _ = F.card * k := by rw [sum_const,Nat.nsmul_eq_mul]
  obtain ⟨b,hb,h⟩ := hit
  have pos : 0 < u e := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
  have eq := card_erase_add_one mem
  have le : F.card * k ≤ (X.erase e).card * k := Nat.mul_le_mul_right _ (by omega)
  rw [← sum_erase_add _ _ mem] at upper
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ → V} {n m k : ℕ}
    {w x z u : V} {S R Y I H : Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Quiet.impossible_all (d : Quiet G w p n m R S Y x z)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k) : False := by
  let f := runTag p n S
  have mem : f x ∈ labels (ends G p n) f := mem_labels.mpr ⟨_,d.left,rfl⟩
  refine tag_comparison (labels (ends G p n) f) (rootGaps p n (ends G p n) S)
    (marks G p (ends G p n) f) k
    (rootGaps_lt d.board.path.toLine (Reach.last .base)) mem
    (d.tag_incident mem) (fun _ h ne => d.tag_degree hc hs h ne) ?_
  intro b hb
  obtain ⟨g,marked⟩ := mem_rootGaps.mp hb
  exact g.local_mark_bound d.board.path d.board.missed d.board.sides
    (fun _ h => (d.end_info .base h).2.1) ht d.tag_same marked

theorem Board.impossible_all (d : Board G w p n m R S Y)
    (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) : False := by
  obtain ⟨u,hu⟩ := d.sides.exterior
  obtain ⟨x,hx,y,hy,z,hz,e,e',diff,miss⟩ :=
    sealed_three hc (by omega) hs ht (Sealed.ofLong d.path) (d.missed u hu)
  have quiet : Quiet G w p n m R S Y x z :=
    ⟨d,fun _ h => (d.reach h).no_cross hk hs ht,hx,hz,diff,miss,y,hy,e,e'⟩
  exact quiet.impossible_all hc hs ht

end Wow199.Alpha

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ → V} {n k : ℕ}
    {w u : V} {S R Y I H : Finset V} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For every missed connected component, deleting the component and
    all of its neighbors leaves at least three independent vertices
    beyond the actual number of those neighbors. -/
theorem Configuration.gain_all (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ A ⊆ Y, Stable G A ∧ S.card+3 ≤ A.card := by
  by_contra! fail
  have b : Alpha.Board G w p n S.card R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath,rfl,hk.trans d.wide,
      fun _ h hi => Nat.le_of_lt_succ (fail _ h hi)⟩
  exact b.impossible_all hc hk hs ht

theorem Configuration.gain_with_omitted (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    S.card + 3 + K3.independenceNumber G R ≤ K3.independenceNumber G univ := by
  obtain ⟨A,hA,hi,sz⟩ := d.gain_all hp hc hk hs ht
  obtain ⟨B,hB,hb,eq⟩ := maximum_stable G R
  have ap : Apart G A B := ⟨d.split.1.mono hA hB,fun _ a _ b => d.split.2 _ (hA a) _ (hB b)⟩
  have h := stable_le_independence (subset_univ _) (ap.join_stable hi hb)
  rw [card_union_of_disjoint ap.1,eq] at h
  omega

end Wow199


namespace Wow199

theorem trace_of_fringe_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (h : ∀ R : Finset V, (G.induce (R : Set V)).Connected →
      ∀ A, Apart G A R → Stable G A → A.card ≤ (fringe G R).card+2) : Trace G := by
  by_contra no
  have four : 4 ≤ k := by
    by_contra! small
    exact no (small_connectivity hc hk hs ht (by omega))
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,u,b⟩ := barrier_at hc hk hs ht no w
  obtain ⟨R,S,Y,I,H,d⟩ := necessary_piece b.path b.outside hk hs ht
  obtain ⟨A,sub,hi,sz⟩ := d.gain_all b.path hc four hs ht
  have ap : Apart G A R := ⟨d.split.1.mono_left sub,fun _ ha => d.split.2 _ (sub ha)⟩
  have := h R d.connected A ap hi
  rw [← d.real] at this
  omega

def GapCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    Surplus G I H → ∀ T, Firm G k S Y I T →
    (∀ x ∈ T, On p n x →
       Exposed (K3.plus G) (rise p) (n+1) (insert none (S.image some)) (T.image some) (some x) ∨
       ∃ J ⊆ T \ {x}, Stable G J ∧ (I ∩ T).card + 2 ≤ J.card) →
    (ExtraTwo G I T ∨ ∀ x ∈ T, (I ∩ T).card ≤ (missedBy G x T).card + 1) →
    (∃ J ⊆ Y, Stable G J ∧ S.card+3 ≤ J.card) →
    (S.card+3+K3.independenceNumber G R ≤ K3.independenceNumber G univ) →
    (k ≤ K3.independenceNumber G (moving G p n)) →
    (K3.independenceNumber G (moving G p n)+1+
      K3.independenceNumber G (univ \ block p 0 n) ≤ K3.independenceNumber G univ) →
    ((∀ J, Stable G J → J.card ≤ k+4) →
     K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+3 ∧
     K3.independenceNumber G univ = k+4 ∧ K3.independenceNumber G (univ \ block p 0 n) ≤ 3) →
    False

theorem to_gap_case (h : Frozen) : GapCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x _ _ _ _ _ _
  exact to_raised h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x

theorem of_gap_case (h : GapCase) : Frozen := by
  apply of_raised
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f a T t x
    (t.alternative c d.path (by omega) hk hs ht)
    (c.gain_all d.path hc hk hs ht) (c.gain_with_omitted d.path hc hk hs ht)
    (moving_independence d.path d.outside hs) ((Sealed.ofLong d.path).moving_total hc d.outside)
    (c.tight_at_four d.path hc hk hs ht)

theorem gap_case_iff : Frozen ↔ GapCase := ⟨to_gap_case,of_gap_case⟩

end Wow199

end
