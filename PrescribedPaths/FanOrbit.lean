import PrescribedPaths.FanTwo

/- Alternating arrangements of regions and roots. The inside of each
   region is allowed to change. A single rotation changes just one
   incidence, and each changed incidence is witnessed by a real leaf. -/
open SimpleGraph Finset Wow190
namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S A R P T : Finset V} {Z : Set V} {D : ℕ → Finset V} {I : Finset ℕ}
    {m q i j t h k : ℕ} {a c : ℕ → ℕ} {b d : ℕ → V} {x y s v z : V}

/-- Regions are numbered by a 0,...,a m. The root b t immediately
    follows a t for t < q. There may be a final prescribed root. -/
structure Weave (G : SimpleGraph V) (S A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) : Prop where
  count : m ≤ q
  limit : q ≤ m+1
  full : 0 < q
  reg : ∀ i, i ≤ m → a i ∈ I
  distinct : ∀ i j, i ≤ m → j ≤ m → a i = a j → i = j
  list : ∀ u ∈ I, ∃ i, i ≤ m ∧ a i = u
  root : ∀ i, i < q → b i ∈ S
  diff : ∀ i j, i < q → j < q → b i = b j → i = j
  all : ∀ v ∈ S, ∃ i, i < q ∧ b i = v
  stop : m < q → b m ∈ Z
  free : m = q → ∀ x, x ∈ Z
  localPath : ∀ i, i ≤ m → ∃ P ⊆ D (a i), D (a i) ∩ A ⊆ P ∧
    ∃ x y, Six.Route G P x y ∧ (0 < i → G.Adj x (b (i-1))) ∧ (i < q → G.Adj y (b i))

def flipIndex (t i : ℕ) : ℕ := if i ≤ t then t-i else i
def flipRoot (t i : ℕ) : ℕ := if i < t then t-1-i else i

theorem flip_invol (t i : ℕ) : flipIndex t (flipIndex t i) = i := by
  unfold flipIndex
  split_ifs <;> omega

theorem flip_root_invol (t i : ℕ) : flipRoot t (flipRoot t i) = i := by
  unfold flipRoot
  split_ifs <;> omega

theorem flip_bound (tm : t ≤ m) (im : i ≤ m) : flipIndex t i ≤ m := by
  unfold flipIndex
  split <;> omega

theorem flip_root_bound (tq : t ≤ q) (iq : i < q) : flipRoot t i < q := by
  unfold flipRoot
  split <;> omega

namespace Weave

theorem first (w : Weave G S A I D Z m q a b) :
    ∃ x, OpenEnd G (D (a 0)) (D (a 0) ∩ A) (b 0) x := by
  obtain ⟨P,sub,hit,x,y,r,_,next⟩ := w.localPath 0 (Nat.zero_le _)
  exact ⟨x,P,sub,hit,y,r,next w.full⟩

/-- A rotation cuts after region t. At t=m and m=q it reverses
    the full path. There is no such free operation for a fixed root. -/
theorem rotate (w : Weave G S A I D Z m q a b) (tm : t ≤ m)
    (lead : OpenEnd G (D (a 0)) (D (a 0) ∩ A) (b 0) x)
    (e : t < q → G.Adj x (b t)) :
    Weave G S A I D Z m q (a ∘ flipIndex t) (b ∘ flipRoot t) := by
  have tq := tm.trans w.count
  refine ⟨w.count,w.limit,w.full,fun i hi => w.reg _ (flip_bound tm hi),?_,?_,
    fun i hi => w.root _ (flip_root_bound tq hi),?_,?_,?_,w.free,?_⟩
  · intro i j hi hj eq
    have same := w.distinct _ _ (flip_bound tm hi) (flip_bound tm hj) eq
    exact Function.LeftInverse.injective (flip_invol t) same
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := w.list _ hu
    exact ⟨_,flip_bound tm hi,by simp [flip_invol]⟩
  · intro i j hi hj eq
    have same := w.diff _ _ (flip_root_bound tq hi) (flip_root_bound tq hj) eq
    exact Function.LeftInverse.injective (flip_root_invol t) same
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := w.all _ hv
    exact ⟨_,flip_root_bound tq hi,by simp [flip_root_invol]⟩
  · intro mq
    simpa [flipRoot,not_lt.mpr tm] using w.stop mq
  intro i hi
  simp only [Function.comp_apply]
  rcases lt_trichotomy i t with it | rfl | ti
  · have u : flipIndex t i = t-i := by simp [flipIndex,it.le]
    rw [u]
    obtain ⟨P,sub,mark,v,z,path,pr,nx⟩ := w.localPath (t-i) (by omega)
    refine ⟨P,sub,mark,z,v,path.back,?_,?_⟩
    · intro pos
      rw [show flipRoot t (i-1) = t-i by unfold flipRoot; split <;> omega]
      exact nx (by omega)
    intro _
    rw [show flipRoot t i = t-i-1 by unfold flipRoot; split <;> omega]
    exact pr (by omega)
  · rw [show flipIndex i i = 0 by simp [flipIndex]]
    obtain ⟨P,sub,mark,y,path,yg⟩ := lead
    refine ⟨P,sub,mark,y,x,path.back,?_,?_⟩
    · intro pos
      rw [show flipRoot i (i-1) = 0 by unfold flipRoot; split <;> omega]
      exact yg
    simpa [flipRoot] using e
  rw [show flipIndex t i = i by simp [flipIndex,ti.not_ge],
    show flipRoot t (i-1) = i-1 by unfold flipRoot; split <;> omega,
    show flipRoot t i = i by simp [flipRoot,ti.not_gt]]
  exact w.localPath _ hi

/-- The newly exposed end is incident with the old pivot. -/
theorem exposed (w : Weave G S A I D Z m q a b) (tm : t ≤ m) (tq : t < q)
    (lead : OpenEnd G (D (a 0)) (D (a 0) ∩ A) (b 0) x)
    (e : G.Adj x (b t)) :
    ∃ v, OpenEnd G (D (a t)) (D (a t) ∩ A) (b (flipRoot t 0)) v ∧ G.Adj v (b t) := by
  by_cases p : t = 0
  · subst t
    exact ⟨x,lead,e⟩
  obtain ⟨P,sub,mark,u,v,path,pr,nx⟩ := w.localPath t tm
  rw [show flipRoot t 0 = t-1 by unfold flipRoot; split <;> omega]
  exact ⟨v,⟨P,sub,mark,u,path.back,pr (by omega)⟩,nx tq⟩

/-- Realise a suffix starting at a root. In particular all earlier
    regions are avoided, including any unused vertices they own. -/
theorem suffix (w : Weave G S A I D Z m q a b) (r : Rooms G R S A I D)
    (sr : Disjoint S R) (iq : i < q) :
    ∃ T z, Six.Route G T (b i) z ∧ z ∈ Z ∧ Disjoint T R ∧
      (∀ j, j ≤ i → Disjoint (D (a j)) T) ∧
      (∀ j, j < i → b j ∉ T) ∧ (∀ j, i < j → j ≤ m → D (a j) ∩ A ⊆ T) ∧
      (∀ j, i ≤ j → j < q → b j ∈ T) := by
  have lim := w.limit
  have cnt := w.count
  generalize h : q - i = hlen
  induction hlen using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have miss : b i ∉ R := Finset.disjoint_left.mp sr (w.root i iq)
    have fresh (j) (hj : j ≤ i) : b i ∉ D (a j) :=
      fun hv => (r.outside _ (w.reg _ (by omega : j ≤ m)) _ hv).2 (w.root i iq)
    have diff (j) (hj : j < i) : b j ≠ b i := fun e => hj.ne (w.diff _ _ (by omega) iq e)
    by_cases top : i = m
    · subst i
      refine ⟨_,_,.one _ _,w.stop iq,disjoint_singleton_left.mpr miss,
        fun j hj => disjoint_singleton_right.mpr (fresh j hj),
        fun j hj g => diff j hj (mem_singleton.mp g),fun j hj lo => (by omega),?_⟩
      intro j le lt
      exact mem_singleton.mpr (congrArg b (by omega))
    have next : i+1 ≤ m := by omega
    obtain ⟨P,sub,mark,x,y,path,prev,after⟩ := w.localPath (i+1) next
    have reg := w.reg _ next
    have noB (j) (hj : j < q) : b j ∉ P :=
      fun hv => (r.outside _ reg _ (sub hv)).2 (w.root j hj)
    have edge : G.Adj (b i) x := (prev (Nat.succ_pos _)).symm
    have now := path.before (noB i iq) edge
    have noR := disjoint_insert_left.mpr ⟨miss,(r.fresh reg).mono_left sub⟩
    have sep (j) (hj : j ≤ i) : Disjoint (D (a j)) (insert (b i) P) := by
      have jm : j ≤ m := by omega
      exact disjoint_insert_right.mpr ⟨fresh _ hj,(r.separate _ (w.reg j jm) _ reg
        (fun eq => (show j ≠ i+1 by omega) (w.distinct j _ jm next eq))).mono_right sub⟩
    have avoid (j) (hj : j < i) : b j ∉ insert (b i) P := fun g =>
      (mem_insert.mp g).elim (diff _ hj) (noB _ (hj.trans iq))
    by_cases endpt : i+1 = q
    · refine ⟨_,_,now,w.free (by omega) _,noR,sep,avoid,?_,?_⟩
      · intro j ij jm
        rw [show j = i+1 by omega]
        exact mark.trans (subset_insert ..)
      intro j le lt
      rw [show j = i by omega]
      exact mem_insert_self ..
    have lt : i+1 < q := by omega
    obtain ⟨U,z,suf,zz,ur,regions,roots,marks,all⟩ := ih (q-(i+1)) (by omega) lt rfl
    have dis := disjoint_insert_left.mpr
      ⟨roots i (Nat.lt_succ_self _),(regions _ le_rfl).mono_left sub⟩
    refine ⟨_,_,now.join suf dis (after lt),zz,disjoint_union_left.mpr ⟨noR,ur⟩,
      fun j hj => disjoint_union_right.mpr ⟨sep j hj,regions j (by omega)⟩,
      fun j hj => notMem_union.mpr ⟨avoid j hj,roots j (by omega)⟩,?_,?_⟩
    · intro j ij jm
      rcases eq_or_ne j (i+1) with rfl | ne
      · exact (mark.trans (subset_insert ..)).trans subset_union_left
      exact (marks j (by omega) jm).trans subset_union_right
    intro j ij jq
    rcases ij.eq_or_lt with rfl | lt
    · exact mem_union_left _ (mem_insert_self ..)
    exact mem_union_right _ (all _ lt jq)

theorem outlet (w : Weave G S A I D Z m q a b) (r : Rooms G R S A I D)
    (sr : Disjoint S R) (all : ∀ v ∈ A, ∃ i ∈ I, v ∈ D i) :
    Outlet G R S A Z (D (a 0)) (b 0) := by
  obtain ⟨T,z,path,zz,tr,sep,_,mark,roots⟩ := w.suffix r sr w.full
  refine ⟨w.root _ w.full,w.first,T,z,path,zz,sep 0 le_rfl,tr,?_⟩
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨j,hj,rfl⟩ := w.all _ h
    exact mem_union_right _ (roots j (Nat.zero_le _) hj)
  obtain ⟨i,hi,mv⟩ := all _ h
  obtain ⟨j,hj,rfl⟩ := w.list i hi
  rcases Nat.eq_zero_or_pos j with rfl | lt
  · exact mem_union_left _ (mem_inter.mpr ⟨mv,h⟩)
  exact mem_union_right _ (mark j lt hj (mem_inter.mpr ⟨mv,h⟩))

end Weave

/-- An unoriented region-root incidence. -/
def Linked (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) (i : ℕ) (s : V) : Prop :=
  ∃ j, j < q ∧ b j = s ∧ (a j = i ∨ j < m ∧ a (j+1) = i)

theorem linked_at (w : Weave G S A I D Z m q a b) (jq : j < q) :
    Linked m q a b i (b j) ↔ a j = i ∨ j < m ∧ a (j+1) = i := by
  refine ⟨?_,fun h => ⟨j,jq,rfl,h⟩⟩
  rintro ⟨l,hl,eq,h⟩
  rwa [w.diff _ _ hl jq eq] at h

omit [DecidableEq V] in
/-- Only links to the pivot can change. -/
theorem linked_change (tm : t ≤ m) (tq : t ≤ q)
    (before : s = b t → t < q → a 0 ≠ i)
    (after : s = b t → t < q → a t ≠ i) :
    Linked m q a b i s ↔ Linked m q (a ∘ flipIndex t) (b ∘ flipRoot t) i s := by
  have atRoot (j) (jq : j < q) (eq : b j = s) :
      (a j = i ∨ j < m ∧ a (j+1) = i) ↔
        (a (flipIndex t (flipRoot t j)) = i ∨
          flipRoot t j < m ∧ a (flipIndex t (flipRoot t j + 1)) = i) := by
    rcases lt_trichotomy j t with lt | rfl | lt
    · rw [show flipIndex t (flipRoot t j) = j+1 by unfold flipIndex flipRoot; split_ifs <;> omega,
        show flipIndex t (flipRoot t j+1) = j by unfold flipIndex flipRoot; split_ifs <;> omega]
      have p : flipRoot t j < m := by unfold flipRoot; split <;> omega
      simp only [p,lt.trans_le tm,true_and,or_comm]
    · have r0 := before eq.symm jq
      have rt := after eq.symm jq
      simp [flipRoot,flipIndex,r0,rt]
    simp [flipRoot,flipIndex,lt.not_ge,lt.not_gt,show ¬ j+1 ≤ t by omega]
  constructor
  · rintro ⟨j,jq,eq,hj⟩
    exact ⟨_,flip_root_bound tq jq,by simp [flip_root_invol,eq],(atRoot j jq eq).mp hj⟩
  rintro ⟨j,jq,eq,hj⟩
  have j' := flip_root_bound tq jq
  refine ⟨_,j',eq,(atRoot _ j' eq).mpr ?_⟩
  rwa [flip_root_invol]

inductive Orbit (G : SimpleGraph V) (S A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) :
    (ℕ → ℕ) → (ℕ → V) → Prop
  | start (w : Weave G S A I D Z m q a b) : Orbit G S A I D Z m q a b a b
  | step {c : ℕ → ℕ} {d : ℕ → V} {t : ℕ} {x : V}
      (prev : Orbit G S A I D Z m q a b c d) (tm : t ≤ m)
      (lead : OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x)
      (edge : t < q → G.Adj x (d t)) :
      Orbit G S A I D Z m q a b (c ∘ flipIndex t) (d ∘ flipRoot t)

theorem Orbit.weave (o : Orbit G S A I D Z m q a b c d) : Weave G S A I D Z m q c d := by
  induction o with
  | start w => exact w
  | step _ tm lead e ih => exact ih.rotate tm lead e

/-- The quantifier over orders belongs inside the definition. -/
def Active (G : SimpleGraph V) (S A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) (i : ℕ) : Prop :=
  ∃ c d, Orbit G S A I D Z m q a b c d ∧ c 0 = i

def LeafAt (G : SimpleGraph V) (S A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) (i : ℕ) (s : V) : Prop :=
  ∃ c d, Orbit G S A I D Z m q a b c d ∧ c 0 = i ∧
    ∃ x, OpenEnd G (D i) (D i ∩ A) (d 0) x ∧ G.Adj x s

theorem LeafAt.active (h : LeafAt G S A I D Z m q a b i s) :
    Active G S A I D Z m q a b i := by
  obtain ⟨c,d,o,e,_⟩ := h
  exact ⟨c,d,o,e⟩

theorem Orbit.pivot (o : Orbit G S A I D Z m q a b c d) (tq : t < q)
    (lead : OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x) (e : G.Adj x (d t)) :
    LeafAt G S A I D Z m q a b (c t) (d t) := by
  have tm : t ≤ m := by have := o.weave.limit; omega
  exact ⟨_,_,o.step tm lead (fun _ => e),by simp [flipIndex],o.weave.exposed tm tq lead e⟩

theorem Orbit.fixed (o : Orbit G S A I D Z m q a b c d)
    (absent : ¬LeafAt G S A I D Z m q a b i s) :
    Linked m q a b i s ↔ Linked m q c d i s := by
  induction o with
  | start _ => exact Iff.rfl
  | @step c d t x prev tm lead edge ih =>
    apply ih.trans
    refine linked_change tm (tm.trans prev.weave.count) ?_ ?_
    · rintro rfl tq rfl
      exact absent ⟨c,d,prev,rfl,_,lead,edge tq⟩
    rintro rfl tq rfl
    exact absent (prev.pivot tq lead (edge tq))

theorem Orbit.last_active (o : Orbit G S A I D Z m q a b c d) (free : m = q) :
    Active G S A I D Z m q a b (c m) := by
  obtain ⟨x,lead⟩ := o.weave.first
  exact ⟨_,_,o.step (t := m) le_rfl lead (fun h => by omega),by simp [flipIndex]⟩

theorem Orbit.final_root (o : Orbit G S A I D Z m q a b c d) : d m = b m := by
  induction o with
  | start _ => rfl
  | step _ tm _ _ ih => simpa [flipRoot,tm.not_gt] using ih

/-- A region in which the isolated marked starts need not form a clique. -/
def Exceptional (G : SimpleGraph V) (A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (i : ℕ) : Prop :=
  ∃ B ⊆ D i ∩ A, Stable G B ∧ B.card = 2 ∧
    ∀ x ∈ B, ∀ j ∈ I, i ≠ j → ¬Hits G x (D j)

theorem exceptional_count (r : Rooms G R S A I D) (J : Finset ℕ)
    (sub : J ⊆ I) (bad : ∀ i ∈ J, Exceptional G A I D i) :
    ∃ H ⊆ A, Stable G H ∧ H.card = I.card + J.card := by
  classical
  choose! B inc st sz iso using bad
  obtain ⟨H,h,s,e⟩ := r.pack J sub B inc st iso
  refine ⟨H,h,s,?_⟩
  have eq : (∑ i ∈ J, (B i).card) = J.card * 2 := by
    rw [sum_congr rfl sz,sum_const,Nat.nsmul_eq_mul]
  rw [eq] at e
  have := card_sdiff_add_card_eq_card sub
  omega

theorem not_exceptional (r : Rooms G R S A I D)
    (quiet : Quiet G R S A Z) (hi : i ∈ I) (out : Outlet G R S A Z (D i) s)
    (ok : ¬Exceptional G A I D i) (hx : x ∈ D i ∩ A)
    (ex : OpenEnd G (D i) (D i ∩ A) s x) (hy : y ∈ D i ∩ A)
    (ey : OpenEnd G (D i) (D i ∩ A) s y) (ne : x ≠ y) : G.Adj x y := by
  by_contra no
  refine ok ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,card_pair ne,?_⟩
  · intro a ha b hb e
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact e.ne rfl
    · exact no e
    · exact no e.symm
    exact e.ne rfl
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact (r.isolated quiet hi out ex).2
  rw [mem_singleton.mp h]
  exact (r.isolated quiet hi out ey).2

variable [Fintype V]

structure Table (G : SimpleGraph V) (k : ℕ) (R S A : Finset V) (I : Finset ℕ)
    (D : ℕ → Finset V) (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) : Prop where
  orig : Weave G S A I D Z m q a b
  rooms : Rooms G R S A I D
  marks : ∀ v ∈ A, ∃ i ∈ I, v ∈ D i
  tips : S ⊆ fringe G R
  reserve : R.Nonempty
  quiet : Quiet G R S A Z
  cut : CutBound G k
  tree : TreeBound G k
  four : 4 ≤ k

namespace Table

theorem away (p : Table G k R S A I D Z m q a b) : Disjoint S R :=
  Finset.disjoint_left.mpr (fun _ h => (mem_fringe.mp (p.tips h)).1)

theorem size (p : Table G k R S A I D Z m q a b) : I.card = m+1 ∧ S.card = q := by
  have ei : (range (m+1)).image a = I := by
    ext u
    simp only [mem_image,mem_range,Nat.lt_succ_iff]
    exact ⟨by rintro ⟨i,h,rfl⟩; exact p.orig.reg i h,p.orig.list u⟩
  have es : (range q).image b = S := by
    ext u
    simp only [mem_image,mem_range]
    exact ⟨by rintro ⟨i,h,rfl⟩; exact p.orig.root i h,p.orig.all u⟩
  rw [← ei,← es,card_image_of_injOn,card_image_of_injOn,card_range,card_range]
  · exact ⟨rfl,rfl⟩
  · exact fun i hi j hj => p.orig.diff _ _ (mem_range.mp hi) (mem_range.mp hj)
  exact fun i hi j hj => p.orig.distinct _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj))

theorem outlet (p : Table G k R S A I D Z m q a b)
    (o : Orbit G S A I D Z m q a b c d) : Outlet G R S A Z (D (c 0)) (d 0) :=
  o.weave.outlet p.rooms p.away p.marks

theorem contacts (p : Table G k R S A I D Z m q a b)
    (o : Orbit G S A I D Z m q a b c d) (good : ¬Exceptional G A I D (c 0)) :
    ∃ B ⊆ S.erase (d 0), k ≤ B.card+1 ∧
      ∀ s ∈ B, ∃ x, OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x ∧ G.Adj x s := by
  obtain ⟨u,hu⟩ := p.reserve
  have reg := o.weave.reg 0 (Nat.zero_le _)
  exact p.rooms.contacts p.quiet p.cut hu reg (p.outlet o)
    (fun _ => fun hx ex _ => not_exceptional p.rooms p.quiet reg (p.outlet o) good hx ex)

theorem obtain_leaf (p : Table G k R S A I D Z m q a b)
    (h : LeafAt G S A I D Z m q a b i s) :
    ∃ g, Outlet G R S A Z (D i) g ∧
      ∃ x, OpenEnd G (D i) (D i ∩ A) g x ∧ G.Adj x s := by
  obtain ⟨c,d,o,rfl,x,e,xs⟩ := h
  exact ⟨_,p.outlet o,x,e,xs⟩

theorem live (p : Table G k R S A I D Z m q a b)
    (h : Active G S A I D Z m q a b i) :
    ∃ x ∈ D i, ¬Hits G x R ∧ ∀ j ∈ I, i ≠ j → ¬Hits G x (D j) := by
  obtain ⟨c,d,o,rfl⟩ := h
  obtain ⟨x,e⟩ := o.weave.first
  have iso := p.rooms.isolated p.quiet (o.weave.reg _ (Nat.zero_le _)) (p.outlet o) e
  obtain ⟨T,sub,_,_,path,_⟩ := e
  exact ⟨_,sub path.first,iso⟩

theorem linked_hit (p : Table G k R S A I D Z m q a b) (l : Linked m q a b i s) :
    Hits G s (D i) := by
  obtain ⟨t,tq,rfl,e⟩ := l
  rcases e with rfl | ⟨tm,rfl⟩
  · obtain ⟨_,sub,_,_,y,h,_,n⟩ := p.orig.localPath t (by have := p.orig.limit; omega)
    exact ⟨y,sub h.last,(n tq).symm⟩
  obtain ⟨_,sub,_,x,_,h,n,_⟩ := p.orig.localPath (t+1) tm
  exact ⟨x,sub h.first,(n (Nat.succ_pos _)).symm⟩

/-- Attach genuine leaves to a common root along with an extra branch.
    The branch is allowed to come from outside the reserved set. -/
theorem strict {J : Finset ℕ} {H : Finset V} (p : Table G k R S A I D Z m q a b)
    (sub : J ⊆ I) (touch : ∀ i ∈ J, LeafAt G S A I D Z m q a b i s)
    (out : s ∉ H) (big : 2 ≤ capacity G s H)
    (away : ∀ c d, Orbit G S A I D Z m q a b c d → c 0 ∈ J →
      ∀ x, OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x → G.Adj x s →
        x ∉ H ∧ ¬Hits G x H) : J.card < k := by
  classical
  let : Nonempty V := ⟨s⟩
  have pick (i) (hi : i ∈ J) : ∃ x ∈ D i, G.Adj x s ∧ x ∉ H ∧ ¬Hits G x H ∧
      ∀ j ∈ I, i ≠ j → ¬Hits G x (D j) := by
    obtain ⟨c,d,o,rfl,x,e,xs⟩ := touch _ hi
    obtain ⟨nh,no⟩ := away c d o hi x e xs
    have iso := p.rooms.isolated p.quiet (sub hi) (p.outlet o) e
    obtain ⟨T,inc,_,_,r,_⟩ := e
    exact ⟨x,inc r.first,xs,nh,no,iso.2⟩
  choose! f fd fs fresh no iso using pick
  have inj : Set.InjOn f (J : Set ℕ) := by
    intro i hi j hj eq
    by_contra ne
    exact Finset.disjoint_left.mp (p.rooms.separate _ (sub hi) _ (sub hj) ne)
      (fd i hi) (eq.symm ▸ fd j hj)
  have st : Stable G (J.image f) := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact iso i hi j (sub hj) (fun eq => e.ne (congrArg f eq)) ⟨_,fd j hj,e⟩
  have adj : ∀ x ∈ J.image f, G.Adj x s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact fs i hi
  have free : s ∉ J.image f := fun h => (adj s h).ne rfl
  obtain ⟨B,inc,tree,sz⟩ := capacity_witness G s H
  have ap : Apart G (J.image f) B := by
    constructor
    · refine Finset.disjoint_left.mpr ?_
      intro x hx m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact fresh _ hi (inc m)
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact no _ hi ⟨_,inc hy,e⟩
  have bound := p.tree _ (joint_sprout (star_of_stable free st adj) tree ap).tree
  have ns : s ∉ J.image f ∪ B := notMem_union.mpr ⟨free,fun h => out (inc h)⟩
  rw [card_insert_of_notMem ns,card_union_of_disjoint ap.1,card_image_of_injOn inj] at bound
  omega

omit [Fintype V] in
/-- A genuine leaf at s forces every missing incidence of s to
    occupy its far side. There can be at most one such region. -/
theorem far_link (o : Orbit G S A I D Z m q a b c d) (tq : t < q)
    (e : OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x) (xs : G.Adj x (d t))
    (link : Linked m q a b i (d t)) (absent : ¬LeafAt G S A I D Z m q a b i (d t)) :
    t < m ∧ c (t+1) = i := by
  refine ((linked_at o.weave tq).mp ((o.fixed absent).mp link)).resolve_left ?_
  rintro rfl
  exact absent (o.pivot tq e xs)

theorem missing_cost {J : Finset ℕ} (p : Table G k R S A I D Z m q a b)
    (sub : J ⊆ I) (touch : ∀ j ∈ J, LeafAt G S A I D Z m q a b j s)
    (ss : s ∈ S) (hi : i ∈ I) (active : Active G S A I D Z m q a b i)
    (link : Linked m q a b i s) (absent : ¬LeafAt G S A I D Z m q a b i s) :
    J.card < k := by
  have out : s ∉ D i := fun h => (p.rooms.outside i hi s h).2 ss
  have big : 2 ≤ capacity G s (D i) := by
    by_contra! low
    obtain ⟨c,d,o,rfl⟩ := active
    obtain ⟨x,e⟩ := o.weave.first
    have m : x ∈ D (c 0) := by
      obtain ⟨_,inc,_,_,r,_⟩ := e
      exact inc r.first
    have adj := capacity_one_adj (p.rooms.conn _ hi) out (p.linked_hit link) (by omega) m
    exact absent ⟨_,_,o,rfl,x,e,adj.symm⟩
  apply p.strict sub touch out big
  intro c d o hj x e _
  have ne : c 0 ≠ i := fun eq => absent (eq ▸ touch _ hj)
  have outx : x ∈ D (c 0) := by
    obtain ⟨_,inc,_,_,path,_⟩ := e
    exact inc path.first
  exact ⟨Finset.disjoint_left.mp (p.rooms.separate _ (sub hj) _ hi ne) outx,
    (p.rooms.isolated p.quiet (sub hj) (p.outlet o) e).2 _ hi ne⟩

end Table

def Owed (G : SimpleGraph V) (S A : Finset V) (I : Finset ℕ) (D : ℕ → Finset V)
    (Z : Set V) (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → V) (i : ℕ) (s : V) : Prop :=
  LeafAt G S A I D Z m q a b i s ∨ Linked m q a b i s

namespace Table

theorem row (p : Table G k R S A I D Z m q a b)
    [DecidableRel (Owed G S A I D Z m q a b)]
    (live : ∀ i ∈ I, Active G S A I D Z m q a b i) (ss : s ∈ S) :
    (I.filter fun i => Owed G S A I D Z m q a b i s).card ≤ k := by
  classical
  let J := I.filter fun i => LeafAt G S A I D Z m q a b i s
  let F := I.filter fun i => Owed G S A I D Z m q a b i s
  have paid (i) (hi : i ∈ J) := (mem_filter.mp hi).2
  have sub : J ⊆ I := filter_subset ..
  by_cases ne : J.Nonempty
  · obtain ⟨j,hj⟩ := ne
    obtain ⟨c,d,o,rfl,x,e,xs⟩ := paid _ hj
    obtain ⟨t,tq,rfl⟩ := o.weave.all s ss
    by_cases all : F ⊆ J
    · exact (card_le_card all).trans (p.rooms.capacity p.quiet p.tree (p.tips ss)
        J sub (fun i h => p.obtain_leaf (paid i h)))
    obtain ⟨i,fi,miss⟩ := not_subset.mp all
    have info (u) (fu : u ∈ F) (mu : u ∉ J) :
        u ∈ I ∧ Linked m q a b u (d t) ∧ ¬LeafAt G S A I D Z m q a b u (d t) ∧
          c (t+1) = u := by
      obtain ⟨hi,owed⟩ := mem_filter.mp fu
      have no : ¬LeafAt G S A I D Z m q a b u (d t) := fun h => mu (mem_filter.mpr ⟨hi,h⟩)
      have link := owed.resolve_left no
      exact ⟨hi,link,no,(far_link o tq e xs link no).2⟩
    obtain ⟨hi,link,no,eq⟩ := info i fi miss
    have low := p.missing_cost sub paid ss hi (live i hi) link no
    have inc : F ⊆ insert i J := by
      intro u h
      by_cases m : u ∈ J
      · exact mem_insert_of_mem m
      exact mem_insert.mpr (.inl ((info u h m).2.2.2.symm.trans eq))
    exact (card_le_card inc).trans ((card_insert_le ..).trans low)
  obtain ⟨t,tq,rfl⟩ := p.orig.all s ss
  have inc : F ⊆ {a t,a (t+1)} := by
    intro i hi
    obtain ⟨hi,owed⟩ := mem_filter.mp hi
    have link := owed.resolve_left (fun h => ne ⟨_,mem_filter.mpr ⟨hi,h⟩⟩)
    rcases (linked_at p.orig tq).mp link with e | ⟨_,e⟩
    · exact mem_insert.mpr (.inl e.symm)
    exact mem_insert_of_mem (mem_singleton.mpr e.symm)
  have := p.four
  exact (card_le_card inc).trans ((card_insert_le ..).trans (by rw [card_singleton]; omega))

omit [Fintype V] in
theorem head_link (o : Orbit G S A I D Z m q a b c d) :
    Owed G S A I D Z m q a b (c 0) (d 0) := by
  by_cases h : LeafAt G S A I D Z m q a b (c 0) (d 0)
  · exact .inl h
  exact .inr ((o.fixed h).mpr ⟨0,o.weave.full,rfl,.inl rfl⟩)

theorem column (p : Table G k R S A I D Z m q a b)
    [DecidableRel (Owed G S A I D Z m q a b)]
    (active : Active G S A I D Z m q a b i) :
    1 ≤ (S.filter (Owed G S A I D Z m q a b i)).card ∧
    (¬Exceptional G A I D i → k ≤ (S.filter (Owed G S A I D Z m q a b i)).card) := by
  obtain ⟨c,d,o,rfl⟩ := active
  have head := o.weave.root 0 o.weave.full
  have h : d 0 ∈ S.filter (Owed G S A I D Z m q a b (c 0)) := mem_filter.mpr ⟨head,head_link o⟩
  refine ⟨card_pos.mpr ⟨_,h⟩,?_⟩
  intro good
  obtain ⟨B,sub,lo,touch⟩ := p.contacts o good
  have miss : d 0 ∉ B := fun m => notMem_erase _ _ (sub m)
  rw [← card_insert_of_notMem miss] at lo
  refine lo.trans (card_le_card (insert_subset h ?_))
  intro s hs
  exact mem_filter.mpr ⟨(mem_erase.mp (sub hs)).2,.inl ⟨_,_,o,rfl,touch _ hs⟩⟩

theorem final_row (p : Table G k R S A I D Z m q a b)
    [DecidableRel (Owed G S A I D Z m q a b)] (mq : m < q)
    (heavy : 2 ≤ capacity G (b m) R) :
    (I.filter fun i => Owed G S A I D Z m q a b i (b m)).card < k := by
  classical
  let F := I.filter fun i => Owed G S A I D Z m q a b i (b m)
  have sub : F ⊆ I := filter_subset ..
  by_cases someLeaf : ∃ j, LeafAt G S A I D Z m q a b j (b m)
  · obtain ⟨j,c,d,o,rfl,x,e,xs⟩ := someLeaf
    have all (i) (hi : i ∈ F) : LeafAt G S A I D Z m q a b i (b m) := by
      by_contra no
      have link := (mem_filter.mp hi).2.resolve_left no
      rw [← o.final_root] at xs no link
      exact (Nat.lt_irrefl m) (far_link o mq e xs link no).1
    apply p.strict sub all (Finset.disjoint_left.mp p.away (p.orig.root _ mq)) heavy
    intro c d o hj x e _
    have avoid := (p.rooms.isolated p.quiet (sub hj) (p.outlet o) e).1
    obtain ⟨_,inc,_,_,path,_⟩ := e
    exact ⟨(p.rooms.outside _ (sub hj) _ (inc path.first)).1,avoid⟩
  have inc : F ⊆ {a m} := by
    intro i hi
    have link := (mem_filter.mp hi).2.resolve_left (fun h => someLeaf ⟨_,h⟩)
    exact mem_singleton.mpr (((linked_at p.orig mq).mp link).resolve_right
      (fun h => (Nat.lt_irrefl m) h.1)).symm
  exact (card_le_card inc).trans_lt (by rw [card_singleton]; have := p.four; omega)

/-- Summing the incidence bounds when every region can be exposed.
    In the free case even one exceptional region is insufficient.
    In the fixed case the last root pays a strictly smaller amount. -/
theorem full_impossible (p : Table G k R S A I D Z m q a b)
    (live : ∀ i ∈ I, Active G S A I D Z m q a b i)
    (small : ∀ H ⊆ A, Stable G H → H.card ≤ k+2)
    (large : k ≤ m) (heavy : m < q → 2 ≤ capacity G (b m) R)
    (fixed : m < q → ∀ H ⊆ A, Stable G H → H.card ≤ k+1) : False := by
  classical
  let E := I.filter (Exceptional G A I D)
  have sub : E ⊆ I := filter_subset ..
  obtain ⟨H,inc,st,sz⟩ := exceptional_count p.rooms E sub (fun _ h => (mem_filter.mp h).2)
  let rel := Owed G S A I D Z m q a b
  let L := fun i => (S.filter (rel i)).card
  let U := fun s => (I.filter fun i => rel i s).card
  have balance : ∑ i ∈ I, L i = ∑ s ∈ S, U s :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel (s := I) (t := S)
  have up (s) (ss : s ∈ S) : U s ≤ k := p.row live ss
  have lower : (I \ E).card * k + E.card ≤ ∑ i ∈ I, L i := by
    rw [← sum_sdiff sub]
    apply Nat.add_le_add
    · rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨m,n⟩ := mem_sdiff.mp hi
      exact (p.column (live _ m)).2 (fun h => n (mem_filter.mpr ⟨m,h⟩))
    rw [show E.card = ∑ _i ∈ E, 1 by simp]
    exact sum_le_sum (fun i hi => (p.column (live i (sub hi))).1)
  obtain ⟨ni,ns⟩ := p.size
  have count := card_sdiff_add_card_eq_card sub
  rw [balance] at lower
  rcases p.orig.count.eq_or_lt with eq | lt
  · have upper := sum_le_sum up
    rw [sum_const,Nat.nsmul_eq_mul] at upper
    have := small H inc st
    have e : E.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos E.card with ez | ep
    · have same : (I \ E).card = S.card+1 := by omega
      rw [same,Nat.add_mul,one_mul] at lower
      have := p.four
      omega
    have same : (I \ E).card = S.card := by omega
    rw [same] at lower
    omega
  have upper : ∑ s ∈ S, U s < ∑ _s ∈ S, k :=
    sum_lt_sum up ⟨b m,p.orig.root _ lt,p.final_row lt (heavy lt)⟩
  rw [sum_const,Nat.nsmul_eq_mul] at upper
  have := fixed lt H inc st
  have lim := p.orig.limit
  have same : (I \ E).card = S.card := by omega
  rw [same] at lower
  omega

end Table

omit [Fintype V] in
theorem Orbit.back (o : Orbit G S A I D Z m q a b c d) (free : m = q) :
    Orbit G S A I D Z m q a b (c ∘ flipIndex m) (d ∘ flipRoot m) := by
  obtain ⟨_,lead⟩ := o.weave.first
  exact o.step le_rfl lead (fun h => by omega)

namespace Table

theorem good_start (p : Table G k R S A I D Z m q a b)
    (ex : ∀ J ⊆ I, (∀ i ∈ J, Exceptional G A I D i) → m + 1 + J.card ≤ k+2)
    (large : k ≤ m) (fixed : m < q → ∀ i ∈ I, ¬Exceptional G A I D i) :
    ∃ c d, Orbit G S A I D Z m q a b c d ∧ ¬Exceptional G A I D (c 0) := by
  have first := p.orig.reg 0 (Nat.zero_le _)
  have last := p.orig.reg m le_rfl
  have o := Orbit.start p.orig
  by_cases h : Exceptional G A I D (a 0)
  · have eq := p.orig.count.eq_or_lt.resolve_right (fun mq => fixed mq _ first h)
    have ne : a 0 ≠ a m := by
      intro e
      have := p.orig.distinct 0 m (Nat.zero_le _) le_rfl e
      have := p.four
      omega
    refine ⟨_,_,o.back eq,?_⟩
    simp only [Function.comp_apply,flipIndex, Nat.zero_le, ite_true, Nat.sub_zero]
    intro bad
    have low := ex {a 0,a m} (insert_subset first (singleton_subset_iff.mpr last)) (by
      intro i hi
      rcases mem_insert.mp hi with rfl | e
      · exact h
      rw [mem_singleton.mp e]
      exact bad)
    rw [card_pair ne] at low
    omega
  exact ⟨_,_,o,h⟩

/-- The root right after a permanently inactive region is
    unavailable. This uses up all the slack of a good first region. -/
theorem forced (p : Table G k R S A I D Z m q a b)
    (o : Orbit G S A I D Z m q a b c d) (good : ¬Exceptional G A I D (c 0))
    (hi : i ∈ I) (idle : ¬Active G S A I D Z m q a b i) :
    k+1 ≤ q ∧ (q ≤ k+1 → ∀ t, 0 < t → t < q → c t ≠ i →
      ∃ x, OpenEnd G (D (c 0)) (D (c 0) ∩ A) (d 0) x ∧ G.Adj x (d t)) := by
  obtain ⟨j,jm,rfl⟩ := o.weave.list i hi
  have pos : j ≠ 0 := by rintro rfl; exact idle ⟨_,_,o,rfl⟩
  have jq : j < q := by
    have cnt := o.weave.count
    by_contra! le
    have last := o.last_active (by omega)
    exact idle ((show m = j by omega) ▸ last)
  obtain ⟨B,sub,lo,hit⟩ := p.contacts o good
  have nj : d j ∉ B := by
    intro mem
    obtain ⟨x,e,xs⟩ := hit _ mem
    exact idle (o.pivot jq e xs).active
  have nf : d 0 ∉ B := fun h => notMem_erase _ _ (sub h)
  have ne : d j ≠ d 0 := fun h => pos (o.weave.diff _ _ jq o.weave.full h)
  have fresh : d j ∉ insert (d 0) B := by simp [ne,nj]
  have inc : insert (d j) (insert (d 0) B) ⊆ S := insert_subset (o.weave.root _ jq)
    (insert_subset (o.weave.root _ o.weave.full) (sub.trans (erase_subset ..)))
  have count := card_le_card inc
  rw [card_insert_of_notMem fresh,card_insert_of_notMem nf,p.size.2] at count
  refine ⟨by omega,?_⟩
  intro le t pt tq diff
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_insert_of_notMem fresh,card_insert_of_notMem nf,p.size.2]; omega)
  have m := o.weave.root _ tq
  rw [← eq] at m
  exact hit _ ((mem_insert.mp ((mem_insert.mp m).resolve_left
    (fun h => diff (congrArg c (o.weave.diff _ _ tq jq h))))).resolve_left
    (fun h => pt.ne' (o.weave.diff _ _ tq o.weave.full h)))

theorem expose_free (p : Table G k R S A I D Z m q a b)
    (hi : i ∈ I) (idle : ¬Active G S A I D Z m q a b i)
    (good : ∀ j ∈ I, ¬Exceptional G A I D j) (le : q ≤ k+1) (free : m = q)
    (sf : s ≠ b 0) (sl : s ≠ b (m-1)) (hj : j ∈ I) (ne : j ≠ i) :
    ∃ c d, Orbit G S A I D Z m q a b c d ∧ c 0 = j ∧ s ≠ d 0 := by
  have o := Orbit.start p.orig
  have rev := o.back free
  obtain ⟨t,tm,rfl⟩ := p.orig.list _ hj
  by_cases tz : t = 0
  · subst t
    exact ⟨_,_,o,rfl,sf⟩
  by_cases last : t = m
  · subst t
    exact ⟨_,_,rev,by simp [flipIndex],by simp [flipRoot,show 0 < m by omega,sl]⟩
  by_cases eq : s = b (t-1)
  · have pos : 0 < m-t := by omega
    have lt : m-t < q := by omega
    have im : (a ∘ flipIndex m) (m-t) = a t := by
      rw [Function.comp_apply,show flipIndex m (m-t) = t by unfold flipIndex; split <;> omega]
    obtain ⟨x,e,xs⟩ := (p.forced rev (good _ (rev.weave.reg _ (Nat.zero_le _))) hi idle).2
      le _ pos lt (im.symm ▸ ne)
    refine ⟨_,_,rev.step (t := m-t) (by omega) e (fun _ => xs),?_,?_⟩
    · rw [Function.comp_apply,show flipIndex (m-t) 0 = m-t by simp [flipIndex]]
      exact im
    simp only [Function.comp_apply]
    rw [show flipRoot m (flipRoot (m-t) 0) = t by unfold flipRoot; split_ifs <;> omega,eq]
    intro h
    have := p.orig.diff (t-1) t (by omega) (by omega) h
    omega
  obtain ⟨x,e,xs⟩ := (p.forced o (good _ (p.orig.reg _ (Nat.zero_le _))) hi idle).2
    le t (by omega) (by omega) ne
  exact ⟨_,_,o.step tm e (fun _ => xs),by simp [flipIndex],by simp [flipRoot,show 0 < t by omega,eq]⟩

theorem idle_free (p : Table G k R S A I D Z m q a b)
    (hi : i ∈ I) (idle : ¬Active G S A I D Z m q a b i)
    (good : ∀ j ∈ I, ¬Exceptional G A I D j) (len : q = k+1) (free : m = q) : False := by
  classical
  obtain ⟨h,hm,rfl⟩ := p.orig.list _ hi
  have many := p.four
  have ns := p.size.2
  let X := insert (b 0) (insert (b (m-1)) (insert (b h) ({b (h-1)} : Finset V)))
  have notall : ¬S ⊆ X := by
    intro sub
    have a1 := card_insert_le (b h) ({b (h-1)} : Finset V)
    rw [card_singleton] at a1
    have a2 := card_insert_le (b (m-1)) (insert (b h) ({b (h-1)} : Finset V))
    have a3 := card_insert_le (b 0) (insert (b (m-1)) (insert (b h) ({b (h-1)} : Finset V)))
    unfold X at sub
    have subcard := card_le_card sub
    omega
  obtain ⟨s,ss,avoid⟩ := not_subset.mp notall
  simp only [X,mem_insert,mem_singleton,not_or] at avoid
  have apart : ¬Linked m q a b (a h) s := by
    rintro ⟨t,tq,rfl,e⟩
    rcases e with e | ⟨tm,e⟩
    · exact avoid.2.2.1 (congrArg b (p.orig.distinct _ _ (by omega) hm e))
    have := p.orig.distinct _ _ tm hm e
    exact avoid.2.2.2 (congrArg b (by omega))
  have paid (j) (hj : j ∈ I.erase (a h)) : LeafAt G S A I D Z m q a b j s := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨c,d,o,rfl,neq⟩ := p.expose_free hi idle good len.le free avoid.1 avoid.2.1 hj ne
    obtain ⟨t,tq,rfl⟩ := o.weave.all _ ss
    have pos : t ≠ 0 := fun e => neq (congrArg d e)
    have diff : c t ≠ a h := fun e => apart
      ((o.fixed (fun leaf => idle leaf.active)).mpr ⟨_,tq,rfl,.inl e⟩)
    exact ⟨_,_,o,rfl,(p.forced o (good _ hj) hi idle).2 len.le t (by omega) tq diff⟩
  have upper := p.rooms.capacity p.quiet p.tree (p.tips ss) (I.erase (a h)) (erase_subset ..)
    (fun j hj => p.obtain_leaf (paid j hj))
  have := p.size.1
  have := card_erase_add_one hi
  omega

theorem reserve_strict {J : Finset ℕ} (p : Table G k R S A I D Z m q a b)
    (ss : s ∈ S) (sub : J ⊆ I) (touch : ∀ j ∈ J, LeafAt G S A I D Z m q a b j s)
    (heavy : 2 ≤ capacity G s R) : J.card < k := by
  apply p.strict sub touch (Finset.disjoint_left.mp p.away ss) heavy
  intro c d o hj x e _
  have no := (p.rooms.isolated p.quiet (sub hj) (p.outlet o) e).1
  obtain ⟨_,inc,_,_,path,_⟩ := e
  exact ⟨(p.rooms.outside _ (sub hj) _ (inc path.first)).1,no⟩

/-- When the last region is inactive, it joins the previous root
    to the reserved branch at the terminal root. -/
theorem bridge_strict (p : Table G k R S A I D Z m q a b)
    (mq : m < q) (heavy : 2 ≤ capacity G (b m) R)
    (idle : ¬Active G S A I D Z m q a b (a m))
    (ss : s ∈ S) (diff : s ≠ b m) (link : Linked m q a b (a m) s)
    (touch : ∀ j ∈ I.erase (a m), LeafAt G S A I D Z m q a b j s) :
    (I.erase (a m)).card < k := by
  obtain ⟨B,sub,tree,sz⟩ := capacity_witness G (b m) R
  have reg := p.orig.reg m le_rfl
  have root := p.orig.root m mq
  have nf : b m ∉ B := fun h => Finset.disjoint_left.mp p.away root (sub h)
  let H := insert (b m) B ∪ D (a m)
  have hs : s ∉ H := notMem_union.mpr
    ⟨fun h => (mem_insert.mp h).elim diff (fun m => Finset.disjoint_left.mp p.away ss (sub m)),
    fun h => (p.rooms.outside _ reg _ h).2 ss⟩
  have conn : (G.induce (H : Set V)).Connected := by
    obtain ⟨x,hx,e⟩ := p.linked_hit (i := a m) (s := b m) ⟨m,mq,rfl,.inl rfl⟩
    have h := connected_induce_union tree.connected.preconnected (p.rooms.conn _ reg).preconnected
      (show b m ∈ (↑(insert (b m) B) : Set V) from mem_insert_self ..)
      (show x ∈ (D (a m) : Set V) from hx) e
    rwa [← Finset.coe_union] at h
  have hit : Hits G s H := by
    obtain ⟨x,hx,e⟩ := p.linked_hit link
    exact ⟨x,mem_union_right _ hx,e⟩
  have big : 2 ≤ capacity G s H := by
    have := half_capacity conn hs hit subset_union_left tree
    rw [card_insert_of_notMem nf] at this
    omega
  apply p.strict (erase_subset ..) touch hs big
  intro c d o hj x e _
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  have out := p.rooms.isolated p.quiet hj (p.outlet o) e
  have dx : x ∈ D (c 0) := by
    obtain ⟨_,inc,_,_,path,_⟩ := e
    exact inc path.first
  have ⟨nr,ns⟩ := p.rooms.outside _ hj _ dx
  refine ⟨notMem_union.mpr ⟨fun h => (mem_insert.mp h).elim
    (fun eq => ns (eq.symm ▸ root)) (fun h => nr (sub h)),
    Finset.disjoint_left.mp (p.rooms.separate _ hj _ reg ne) dx⟩,?_⟩
  rintro ⟨v,hv,xv⟩
  rcases mem_union.mp hv with h | h
  · rcases mem_insert.mp h with rfl | h
    · rw [← o.final_root] at xv
      have act := (o.pivot mq e xv).active
      have fix := (o.fixed (s := b m) (fun leaf => idle leaf.active)).mp ⟨m,mq,rfl,.inl rfl⟩
      rw [← o.final_root] at fix
      have eq := ((linked_at o.weave mq).mp fix).resolve_right (fun h => (Nat.lt_irrefl _) h.1)
      exact idle (eq ▸ act)
    exact out.1 ⟨_,sub h,xv⟩
  exact out.2 _ reg ne ⟨_,h,xv⟩

theorem idle_fixed (p : Table G k R S A I D Z m q a b)
    (hi : i ∈ I) (idle : ¬Active G S A I D Z m q a b i)
    (good : ∀ j ∈ I, ¬Exceptional G A I D j)
    (len : q = k+1) (mq : m < q) (heavy : 2 ≤ capacity G (b m) R) : False := by
  have lim := p.orig.limit
  have many := p.four
  have num := p.size.1
  have card := card_erase_add_one hi
  have o := Orbit.start p.orig
  have others (j) (hj : j ∈ I.erase i) : Active G S A I D Z m q a b j := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨t,tm,rfl⟩ := p.orig.list _ hj
    by_cases tz : t = 0
    · subst t
      exact ⟨_,_,o,rfl⟩
    obtain ⟨x,e,xs⟩ := (p.forced o (good _ (p.orig.reg _ (Nat.zero_le _))) hi idle).2
      len.le t (by omega) (by omega) ne
    exact (o.pivot (tm.trans_lt mq) e xs).active
  have terminal (c d) (r : Orbit G S A I D Z m q a b c d) : c m = i ↔ a m = i := by
    have fix := r.fixed (s := b m) (fun leaf => idle leaf.active)
    rw [linked_at p.orig mq] at fix
    have eq : Linked m q c d i (b m) ↔ c m = i := by
      rw [← r.final_root,linked_at r.weave mq]
      simp
    rw [eq] at fix
    simpa using fix.symm
  by_cases last : a m = i
  · subst i
    let s := b (m-1)
    have sq : m-1 < q := by omega
    have ns : s ≠ b m := fun h => (show m-1 ≠ m by omega) (p.orig.diff _ _ sq mq h)
    have link : Linked m q a b (a m) s :=
      ⟨m-1,sq,rfl,.inr ⟨by omega,congrArg a (by omega)⟩⟩
    have paid (j) (hj : j ∈ I.erase (a m)) : LeafAt G S A I D Z m q a b j s := by
      obtain ⟨c,d,r,rfl⟩ := others _ hj
      obtain ⟨t,tq,eq⟩ := r.weave.all _ (p.orig.root _ sq)
      change d t = s at eq
      have tm : t ≠ m := fun e => ns (eq.symm.trans ((congrArg d e).trans r.final_root))
      have fix := (r.fixed (fun leaf => idle leaf.active)).mp link
      rw [← eq] at fix
      have ct := (terminal _ _ r).mpr rfl
      have diff : c t ≠ a m := fun e => tm (r.weave.distinct t m (by omega) le_rfl (e.trans ct.symm))
      obtain ⟨lt,ct'⟩ := ((linked_at r.weave tq).mp fix).resolve_left diff
      have idx := r.weave.distinct _ _ lt le_rfl (ct'.trans ct.symm)
      rw [← eq]
      exact ⟨_,_,r,rfl,(p.forced r (good _ (mem_erase.mp hj).2) hi idle).2 len.le t
        (by omega) tq diff⟩
    have := p.bridge_strict mq heavy idle (p.orig.root _ sq) ns link paid
    omega
  have paid (j) (hj : j ∈ I.erase i) : LeafAt G S A I D Z m q a b j (b m) := by
    obtain ⟨c,d,r,rfl⟩ := others _ hj
    rw [← r.final_root]
    exact ⟨_,_,r,rfl,(p.forced r (good _ (mem_erase.mp hj).2) hi idle).2 len.le m
      (by omega) mq (mt (terminal _ _ r).mp last)⟩
  have := p.reserve_strict (p.orig.root _ mq) (erase_subset ..) paid heavy
  omega

end Table

/-- The same counting argument handles a free second end and a
    fixed second end. In the latter model the last root must support
    two units of attached tree in R. -/
theorem Table.impossible (p : Table G k R S A I D Z m q a b)
    (large : k ≤ m) (heavy : m < q → 2 ≤ capacity G (b m) R)
    (small : ∀ H ⊆ A, Stable G H → H.card ≤ k+2)
    (fixed : m < q → ∀ H ⊆ A, Stable G H → H.card ≤ k+1) : False := by
  classical
  by_cases live : ∀ i ∈ I, Active G S A I D Z m q a b i
  · exact p.full_impossible live small large heavy fixed
  push Not at live
  obtain ⟨i,hi,idle⟩ := live
  have bound (J) (sub : J ⊆ I) (bad : ∀ j ∈ J, Exceptional G A I D j) :
      m+1+J.card ≤ k+2 ∧ (m < q → m+1+J.card ≤ k+1) := by
    obtain ⟨H,inc,st,eq⟩ := exceptional_count p.rooms J sub bad
    rw [p.size.1] at eq
    rw [← eq]
    exact ⟨small _ inc st,fun lt => fixed lt _ inc st⟩
  have simple (j) (hj : j ∈ I) (bad : Exceptional G A I D j) :
      m+2 ≤ k+2 ∧ (m < q → m+2 ≤ k+1) := by
    have h := bound {j} (singleton_subset_iff.mpr hj)
      (fun u hu => (mem_singleton.mp hu).symm ▸ bad)
    rw [card_singleton] at h
    exact h
  have fix (lt : m < q) (j) (hj : j ∈ I) (bad : Exceptional G A I D j) : False := by
    have := (simple j hj bad).2 lt
    omega
  obtain ⟨c,d,o,ok⟩ := p.good_start (fun J sub bad => (bound J sub bad).1) large fix
  have low := (p.forced o ok hi idle).1
  have sz := (bound ∅ (empty_subset _) (by simp))
  rw [card_empty] at sz
  rcases p.orig.count.eq_or_lt with eq | lt
  · have good (j) (hj : j ∈ I) (bad : Exceptional G A I D j) : False := by
      have := (simple j hj bad).1
      omega
    exact p.idle_free hi idle good (by omega) eq
  have := sz.2 lt
  have := p.orig.limit
  exact p.idle_fixed hi idle (fix lt) (by omega) lt (heavy lt)

/-- An increasing enumeration with elementary natural number indices. -/
theorem rank_list (I : Finset ℕ) (m : ℕ) (sz : I.card = m+1) :
    ∃ a : ℕ → ℕ, (∀ i, i ≤ m → a i ∈ I) ∧
      (∀ i j, i ≤ m → j ≤ m → (a i < a j ↔ i < j)) ∧
      ∀ j ∈ I, ∃ i, i ≤ m ∧ a i = j := by
  let a := fun i => if h : i < m+1 then I.orderEmbOfFin sz ⟨i,h⟩ else 0
  have val (i) (hi : i ≤ m) : a i = I.orderEmbOfFin sz ⟨i,Nat.lt_succ_of_le hi⟩ := by
    simp [a,hi]
  refine ⟨a,fun i hi => ?_,?_,?_⟩
  · rw [val i hi]
    exact I.orderEmbOfFin_mem sz _
  · intro i j hi hj
    rw [val _ hi,val _ hj]
    exact (I.orderEmbOfFin sz).lt_iff_lt
  intro j hj
  have mem : j ∈ Set.range (I.orderEmbOfFin sz) := by
    rw [I.range_orderEmbOfFin sz]; exact hj
  obtain ⟨⟨i,hi⟩,rfl⟩ := mem
  exact ⟨i,Nat.le_of_lt_succ hi,val i (Nat.le_of_lt_succ hi)⟩

variable {n : ℕ} {B : Finset ℕ} {l : ℕ → ℕ} {p : ℕ → V}

structure Numbering (n : ℕ) (B : Finset ℕ) (l a : ℕ → ℕ) (m : ℕ) : Prop where
  reg : ∀ i, i ≤ m → a i ∈ insert (n+1) B
  index : ∀ i j, i ≤ m → j ≤ m → a i = a j → i = j
  onto : ∀ j ∈ insert (n+1) B, ∃ i, i ≤ m ∧ a i = j
  last : a m = n+1
  cut : ∀ i, i < m → a i ∈ B
  first : l (a 0) = 0
  next : ∀ i, 0 < i → i ≤ m → l (a i) = a (i-1)+1

omit [Fintype V] [DecidableEq V] in
theorem Slots.number (w : Slots p n S B l) (sz : B.card = m) :
    ∃ a, Numbering n B l a m := by
  have miss : n+1 ∉ B := fun h => Nat.not_succ_le_self _ ((w.root _).mp h).1
  have count : (insert (n+1) B).card = m+1 := by rw [card_insert_of_notMem miss,sz]
  obtain ⟨a,reg,lt,all⟩ := rank_list _ _ count
  have last : a m = n+1 := by
    obtain ⟨i,hi,e⟩ := all _ (mem_insert_self ..)
    have := w.bound (reg m le_rfl)
    exact le_antisymm this (le_of_not_gt fun h => hi.not_gt ((lt _ _ le_rfl hi).mp (e.symm ▸ h)))
  have cut (i) (im : i < m) : a i ∈ B := by
    have h := (lt i m im.le le_rfl).mpr im
    rw [last] at h
    exact w.real (reg i im.le) (by omega)
  refine ⟨a,reg,?_,all,last,cut,?_,?_⟩
  · intro i j hi hj eq
    exact le_antisymm (le_of_not_gt fun h => ((lt _ _ hj hi).mpr h).ne eq.symm)
      (le_of_not_gt fun h => ((lt _ _ hi hj).mpr h).ne eq)
  · have r := reg 0 (Nat.zero_le _)
    rcases w.left _ r with e | ⟨j,hj,e⟩
    · exact e
    obtain ⟨i,hi,rfl⟩ := all j (mem_insert_of_mem hj)
    have := w.gap _ r
    have := (lt i 0 hi (Nat.zero_le _)).mp (by omega)
    omega
  intro i pos im
  have prev := cut (i-1) (by omega)
  have lo := w.earlier prev (reg _ im) ((lt (i-1) i (by omega) im).mpr (by omega))
  rcases w.left _ (reg _ im) with e | ⟨j,hj,e⟩
  · omega
  obtain ⟨t,tm,rfl⟩ := all j (mem_insert_of_mem hj)
  have := w.gap _ (reg i im)
  have ti := (lt t i tm im).mp (by omega)
  have it : ¬t < i-1 := fun h => by have := (lt t (i-1) tm (by omega)).mpr h; omega
  rw [e,show i-1 = t by omega]

omit [Fintype V] in
theorem Strip.free_weave (d : Strip G p n R S A B l D)
    (num : Numbering n B l a m) (pos : 0 < m) :
    Weave G S A (insert (n+1) B) D Set.univ m m a (p ∘ a) := by
  have root (i) (hi : i < m) := (d.slots.root _).mp (num.cut _ hi)
  refine ⟨le_rfl,Nat.le_succ _,pos,num.reg,num.index,num.onto,
    fun i hi => (root i hi).2,?_,?_,fun h => (lt_irrefl _ h).elim,fun _ _ => Set.mem_univ _,?_⟩
  · intro i j hi hj eq
    exact num.index i j hi.le hj.le (d.ord.line.inj (root i hi).1 (root j hj).1 eq)
  · intro v hv
    obtain ⟨t,tn,rfl⟩ := d.ord.pass _ (mem_union_left _ hv)
    obtain ⟨i,hi,eq⟩ := num.onto t (mem_insert_of_mem ((d.slots.root t).mpr ⟨tn,hv⟩))
    have ne : i ≠ m := by rintro rfl; rw [num.last] at eq; omega
    exact ⟨i,hi.lt_of_ne ne,congrArg p eq⟩
  intro i hi
  have r := num.reg _ hi
  obtain ⟨lo,up⟩ := d.slots.short r
  refine ⟨_,d.seed _ r,d.marks r,_,_,block_route d.ord.line lo up,?_,?_⟩
  · intro gt
    rw [num.next _ gt hi]
    exact (d.ord.line.adj (a (i-1)) (by have := num.next _ gt hi; omega)).symm
  intro lt
  have := (root i lt).1
  have := d.slots.gap _ r
  have edge := d.ord.line.adj (a i-1) (by omega)
  rwa [show a i-1+1 = a i by omega] at edge

/-- The first crossing is forced at the next independence threshold,
    also when the fan has an extra root. -/
theorem Block.first_cross {M : Finset V} {u : V}
    (d : Block G M u k R S A) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ k+2) :
    ∃ p n, MarkedOrder G p n R S A ∧ Alpha.Crossing G p n S := by
  by_contra! no
  have pos := lt_of_lt_of_le (show 0 < k by omega) d.wide
  obtain ⟨p,n,h⟩ := d.witness
  obtain ⟨B,l,D,w,sz⟩ := make_strip h (card_pos.mp pos)
  obtain ⟨a,num⟩ := w.slots.number sz
  have all (v) (hv : v ∈ A) : ∃ i ∈ insert (n+1) B, v ∈ D i := by
    obtain ⟨t,tn,rfl⟩ := h.pass _ (mem_union_right _ hv)
    have ns : p t ∉ S := by rw [d.required] at hv; exact (mem_sdiff.mp hv).2
    obtain ⟨i,hi,lo,up⟩ := w.slots.loc tn ns
    exact ⟨i,hi,(w.pos hi tn).mpr ⟨lo,up⟩⟩
  have tab : Table G k R S A (insert (n+1) B) D Set.univ S.card S.card a (p ∘ a) :=
    ⟨w.free_weave num pos,w.rooms,all,d.tips,⟨_,d.centre⟩,d.quiet no,hs,ht,hk⟩
  exact tab.impossible d.wide (by omega) bound (by omega)

/-- An independent set of |S|+3 ordinary marks in the tight case
    without any crossing. -/
theorem Block.tight_three {M : Finset V} {u : V}
    (d : Block G M u k R S A) (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (size : S.card = k)
    (no : ∀ p n, MarkedOrder G p n R S A → ¬Alpha.Crossing G p n S) :
    ∃ H ⊆ A, Stable G H ∧ S.card+3 ≤ H.card := by
  by_contra! small
  rw [size] at small
  obtain ⟨p,n,h,c⟩ := d.first_cross hk hs ht
    (fun H sub st => Nat.le_of_lt_succ (small H sub st))
  exact no _ _ h c

end Wow199.Fan
