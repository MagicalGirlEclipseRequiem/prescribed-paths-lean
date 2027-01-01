import PrescribedPaths.FanOrbit

/- Freeze a shortest initial segment admitting a crossing. All
   minimisations here range over every allowed marked path, so
   changing the support in a region preserves the comparison. -/
open SimpleGraph Finset Wow190 Wow199.Alpha Wow199.Alpha.Road Wow199.Alpha.Cross
namespace Wow199.Fan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {P Q T R S A M U X : Finset V} {x y u v g z s : V}
  {k n m a b i j r t h : ℕ} {p q : ℕ → V}

def Shortest (G : SimpleGraph V) (R S A : Finset V) (r : ℕ) : Prop :=
  ∀ {q : ℕ → V} {m i j : ℕ}, MarkedOrder G q m R S A → i < j → j ≤ m → q i ∈ S →
    q j ∉ S → G.Adj (q 0) (q j) → r ≤ i

structure Cut (G : SimpleGraph V) (p : ℕ → V) (n r t : ℕ) (R S A : Finset V) : Prop where
  ord : MarkedOrder G p n R S A
  lt : r < t
  le : t ≤ n
  root : p r ∈ S
  extra : p t ∉ S
  jump : G.Adj (p 0) (p t)
  best : Shortest G R S A r

theorem choose_cut (ex : ∃ p n, MarkedOrder G p n R S A ∧ Crossing G p n S) :
    ∃ p n r t, Cut G p n r t R S A := by
  classical
  let F (i : ℕ) := ∃ p n j, MarkedOrder G p n R S A ∧ i < j ∧ j ≤ n ∧ p i ∈ S ∧
    p j ∉ S ∧ G.Adj (p 0) (p j)
  obtain ⟨p,n,ord,i,j,data⟩ := ex
  have ne : ∃ i, F i := ⟨i,p,n,j,ord,data⟩
  obtain ⟨q,m,t,h,lt,le,root,extra,jump⟩ := Nat.find_spec ne
  exact ⟨q,m,_,t,h,lt,le,root,extra,jump,
    fun {p n i j} l ij jn si nj e => Nat.find_min' ne ⟨p,n,j,l,ij,jn,si,nj,e⟩⟩

theorem route_order (no : TerminalBlock G R S A)
    (path : Six.Route G T x y) (safe : Disjoint T R) (pass : S ∪ A ⊆ T) :
    ∃ q n, MarkedOrder G q n R S A ∧ q 0 = x ∧ q n = y := by
  obtain ⟨l,h,rfl,first,last⟩ := path
  obtain ⟨a,b,w,hw,hp⟩ := K3.pathList_to_walk h
  have hx : a = x := by simpa [← hw,List.head?_eq_some_head] using first
  have hy : b = y := by simpa [← hw,List.getLast?_eq_some_getLast] using last
  have line : Line G w.getVert w.length :=
    ⟨fun _ _ i j => hp.getVert_injOn i j,fun _ hi => w.adj_getVert_succ hi⟩
  have mem (v : V) : On w.getVert w.length v ↔ v ∈ l.toFinset := by
    rw [List.mem_toFinset,← hw,Walk.mem_support_iff_exists_getVert]
    simp only [On,and_comm]
  exact ⟨_,_,⟨line,fun v h => (mem v).mpr (pass h),
    fun v h g => Finset.disjoint_left.mp safe ((mem v).mp g) h,no⟩,
    by rw [w.getVert_zero,hx],by rw [w.getVert_length,hy]⟩

/-- A crossing witnessed by a split at a root costs at most the
    size of the part before that root. -/
theorem Shortest.lower (best : Shortest G R S A r) (no : TerminalBlock G R S A)
    (first : Six.Route G P x y) (tail : Six.Route G T g z)
    (dis : Disjoint P T) (edge : G.Adj y g) (gs : g ∈ S)
    (safe : Disjoint (P ∪ T) R) (all : S ∪ A ⊆ P ∪ T)
    (hv : v ∈ T) (ns : v ∉ S) (jump : G.Adj x v) : r ≤ P.card := by
  obtain ⟨q,m,h,h0,mem,i,ei,im,after⟩ := join_line first tail dis edge
  have ord : MarkedOrder G q m R S A :=
    ⟨h,fun w hw => (mem w).mpr (all hw),
     fun w hw hw' => Finset.disjoint_left.mp safe ((mem w).mp hw') hw,no⟩
  obtain ⟨j,ij,jm,ej⟩ := after _ hv (fun eq => ns (eq.symm ▸ gs))
  have ri := best ord ij jm (ei.symm ▸ gs) (ej.symm ▸ ns) (by rwa [ej,h0])
  have inc : (range i).image q ⊆ P := by
    intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    have lt := mem_range.mp hl
    have lm := lt.le.trans im
    apply (mem_union.mp ((mem _).mp ⟨l,lm,rfl⟩)).resolve_right
    intro ht
    have ne : q l ≠ g := fun eq => lt.ne (h.inj lm im (eq.trans ei.symm))
    obtain ⟨s,is',sm,e⟩ := after _ ht ne
    have := h.inj sm lm e
    omega
  have inj : Set.InjOn q (range i : Set ℕ) := fun a ha b hb =>
    h.inj ((mem_range.mp ha).le.trans im) ((mem_range.mp hb).le.trans im)
  have count := card_le_card inc
  rw [card_image_of_injOn inj,card_range] at count
  exact ri.trans count

namespace Cut

theorem rn (c : Cut G p n r t R S A) : r ≤ n := c.lt.le.trans c.le

theorem pos (c : Cut G p n r t R S A) : 0 < r := by
  obtain ⟨_,lt,_⟩ := c.ord.plain_before c.rn c.root
  omega

theorem bare (c : Cut G p n r t R S A) (ir : i < r) : p i ∉ S :=
  fun h => ir.not_ge (c.best c.ord (ir.trans c.lt) c.le h c.extra c.jump)

theorem free (c : Cut G p n r t R S A) (hr : i < r) : p i ∉ insert (p t) S :=
  fun m => (mem_insert.mp m).elim (line_ne c.ord.line (hr.le.trans c.rn) c.le
    (hr.trans c.lt).ne) (c.bare hr)

theorem avoid (c : Cut G p n r t R S A) (bn : b ≤ n) :
    Disjoint (block p a b) R :=
  Finset.disjoint_left.mpr fun _ h m => c.ord.avoid _ m (block_on bn h)

theorem forbid_head (c : Cut G p n r t R S A)
    (path : Six.Route G T (p r) z) (safe : Disjoint T R) (all : S ∪ A ⊆ T) : False := by
  obtain ⟨q,m,h,h0,_⟩ := route_order c.ord.forbid path safe all
  obtain ⟨_,lt,_⟩ := h.plain_before (Nat.zero_le _) (h0.symm ▸ c.root)
  omega

/-- Restoring the root with only the part after i still in front
    creates a strictly shorter initial segment. -/
theorem shorter (c : Cut G p n r t R S A) (ir : i < r)
    (tail : Six.Route G T (p r) z) (safe : Disjoint T R) (m : p i ∈ T)
    (dis : Disjoint (block p (i+1) (r-1)) T)
    (all : S ∪ A ⊆ block p (i+1) (r-1) ∪ T) : False := by
  have rn := c.rn
  by_cases empty : i+1 = r
  · apply c.forbid_head tail safe
    have eq : block p (i+1) (r-1) = ∅ := by
      rw [block,Icc_eq_empty_of_lt (by omega),image_empty]
    rwa [eq,empty_union] at all
  have edge := c.ord.line.adj (r-1) (by omega)
  rw [show r-1+1 = r by omega] at edge
  have low := Shortest.lower c.best c.ord.forbid
    (block_route c.ord.line (show i+1 ≤ r-1 by omega) (by omega)) tail dis edge c.root
    (disjoint_union_left.mpr ⟨c.avoid (by omega),safe⟩) all m (c.bare ir)
    (c.ord.line.adj i (by omega)).symm
  have up := card_image_le (f := p) (s := Icc (i+1) (r-1))
  rw [Nat.card_Icc] at up
  unfold block at low
  omega

/-- Inserting the old first vertex between two contacts forces a
    shorter initial segment. P need not be an interval. -/
theorem relay (c : Cut G p n r t R S A) (rj : r < j) (jn : j ≤ n)
    (path : Six.Route G P (p r) x)
    (scope : ∀ v ∈ P, ∃ i, r ≤ i ∧ i < j ∧ p i = v)
    (cover : ∀ i, r ≤ i → i < j → p i ∈ S ∪ A → p i ∈ P)
    (ex : G.Adj (p 0) x) (ej : G.Adj (p 0) (p j)) : False := by
  have rn := c.rn
  have pos := c.pos
  have dis (a b) (bn : b < r) : Disjoint (block p a b) P := by
    refine Finset.disjoint_left.mpr ?_
    intro v h m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨l,rl,lj,eq⟩ := scope _ m
    have := (mem_Icc.mp hi).2
    have := c.ord.line.inj (lj.le.trans jn) (by omega) eq
    omega
  have enddis : Disjoint P (block p j n) := by
    refine Finset.disjoint_left.mpr ?_
    intro v h m
    obtain ⟨i,_,ij,rfl⟩ := scope _ h
    obtain ⟨l,hl,eq⟩ := mem_image.mp m
    obtain ⟨jl,ln⟩ := mem_Icc.mp hl
    have := c.ord.line.inj ln (ij.le.trans jn) eq
    omega
  have late := block_route c.ord.line jn le_rfl
  have nz : p 0 ∉ block p j n := Finset.disjoint_left.mp
    (MarkedOrder.dis c.ord.line (show 0 < j by omega) (Nat.zero_le _) le_rfl)
    (block_mem le_rfl le_rfl)
  have zero : p 0 ∉ P := Finset.disjoint_left.mp (dis 0 0 pos) (block_mem le_rfl le_rfl)
  have tail := path.join (late.before nz ej) (disjoint_insert_right.mpr ⟨zero,enddis⟩) ex.symm
  have safe : Disjoint P R := by
    refine Finset.disjoint_left.mpr ?_
    intro v h m
    obtain ⟨i,_,ij,rfl⟩ := scope _ h
    exact c.ord.avoid _ m ⟨i,ij.le.trans jn,rfl⟩
  have early : p 0 ∉ R := fun h => c.ord.avoid _ h ⟨0,Nat.zero_le _,rfl⟩
  have ds : p 0 ∉ block p 1 (r-1) := Finset.disjoint_left.mp
    (MarkedOrder.dis c.ord.line (show 0 < 1 by omega) (Nat.zero_le _) (by omega))
    (block_mem le_rfl le_rfl)
  apply c.shorter pos tail (disjoint_union_left.mpr
    ⟨safe,disjoint_insert_left.mpr ⟨early,c.avoid le_rfl⟩⟩)
    (mem_union_right _ (mem_insert_self ..))
    (disjoint_union_right.mpr ⟨dis _ _ (by omega),disjoint_insert_right.mpr
      ⟨ds,MarkedOrder.dis c.ord.line (by omega) (by omega) le_rfl⟩⟩)
  intro v hv
  obtain ⟨i,inn,rfl⟩ := c.ord.pass _ hv
  rcases Nat.eq_zero_or_pos i with rfl | ip
  · exact mem_union_right _ (mem_union_right _ (mem_insert_self ..))
  rcases lt_or_ge i r with ir | ri
  · exact mem_union_left _ (block_mem ip (by omega))
  rcases lt_or_ge i j with ij | ji
  · exact mem_union_right _ (mem_union_left _ (cover i ri ij hv))
  exact mem_union_right _ (mem_union_right _ (mem_insert_of_mem (block_mem ji inn)))

theorem between_new (c : Cut G p n r t R S A)
    (ri : r < i) (ij : i < j) (jn : j ≤ n)
    (ei : G.Adj (p 0) (p i)) (ej : G.Adj (p 0) (p j)) :
    ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ A := by
  by_contra no
  apply c.relay (ri.trans ij) jn (block_route c.ord.line ri.le (ij.le.trans jn)) _ _ ei ej
  · intro v hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b⟩ := mem_Icc.mp hl
    exact ⟨_,a,b.trans_lt ij,rfl⟩
  exact fun l rl lj h => block_mem rl (le_of_not_gt (fun il => no ⟨l,il,lj,h⟩))

theorem pair_new (c : Cut G p n r t R S A)
    (ri : r < i) (ai : a < i) (ib : i < b) (bj : b < j) (jn : j ≤ n)
    (ei : G.Adj (p 0) (p i)) (ej : G.Adj (p 0) (p j))
    (clean : ∀ z, a < z → z < i → p z ∉ S ∪ A)
    (free : ∀ z, b < z → z < j → p z ∉ S ∪ A) : ¬G.Adj (p a) (p b) := by
  intro edge
  have ra := le_of_not_gt fun lt => clean r lt ri (mem_union_left _ c.root)
  have an := (ai.trans (ib.trans bj)).le.trans jn
  have bn := bj.le.trans jn
  have path := (block_route c.ord.line ra an).join (block_route c.ord.line ib.le bn).back
    (MarkedOrder.dis c.ord.line ai an bn) edge
  apply c.relay (ri.trans (ib.trans bj)) jn path _ _ ei ej
  · intro v hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨l,hl,rfl⟩ := mem_image.mp h <;>
      obtain ⟨_,_⟩ := mem_Icc.mp hl <;> exact ⟨l,by omega,by omega,rfl⟩
  intro l rl lj m
  rcases le_or_gt l a with la | al
  · exact mem_union_left _ (block_mem rl la)
  exact mem_union_right _ (block_mem (le_of_not_gt (fun h => clean l al h m))
    (le_of_not_gt (fun h => free l h lj m)))

/-- Cuts can be promoted simultaneously when every new cut is
    touched by the head after the first root of a shortest crossing. -/
theorem promote (c : Cut G p n r t R S A) (sub : S ⊆ T) (all : ∀ v ∈ T, On p n v)
    (kind : ∀ i, i ≤ n → p i ∈ T → p i ∈ S ∨ r < i ∧ G.Adj (p 0) (p i)) :
    ∃ H ⊆ A \ T, Stable G H ∧ T.card+1 ≤ H.card := by
  have start (i) (inn : i ≤ n) (m : p i ∈ T) : ∃ a, a < i ∧ p a ∈ S ∪ A := by
    rcases kind i inn m with si | ⟨ri,_⟩
    · exact c.ord.plain_before inn si
    exact ⟨r,ri,mem_union_left _ c.root⟩
  have finish (i) (inn : i ≤ n) (m : p i ∈ T) : ∃ a, i < a ∧ a ≤ n ∧ p a ∈ S ∪ A := by
    rcases kind i inn m with si | ⟨ri,e⟩
    · exact c.ord.plain_after inn si
    exact c.ord.later ri inn c.root e inn (mem_insert_self ..)
  have middle (i j) (ij : i < j) (jn : j ≤ n) (hi : p i ∈ T) (hj : p j ∈ T) :
      ∃ a, i < a ∧ a < j ∧ p a ∈ S ∪ A := by
    have inn := ij.le.trans jn
    rcases kind i inn hi with si | ⟨ri,ei⟩ <;> rcases kind j jn hj with sj | ⟨rj,ej⟩
    · exact c.ord.plain_between ij jn si sj
    · exact c.ord.between rj jn c.root ej ij jn (mem_insert_of_mem si) (mem_insert_self ..)
    · exact c.ord.between ri inn c.root ei ij jn (mem_insert_self ..) (mem_insert_of_mem sj)
    exact c.between_new ri ij jn ei ej
  apply MarkedOrder.count_slots c.ord.line all start middle finish sub ⟨_,sub c.root⟩
  intro a b i j ai ib bj jn hi hj clean free
  have inn : i ≤ n := by omega
  by_cases old : j ≤ n → p j ∈ S
  · rcases kind i inn hi with si | ⟨ri,ei⟩
    · exact c.ord.plain_pair ai ib bj jn si old clean free
    exact c.ord.last_pair ri inn c.root ei ai ib bj jn (mem_insert_self ..)
      (fun h => mem_insert_of_mem (old h)) clean free
  push Not at old
  obtain ⟨le,ns⟩ := old
  obtain ⟨rj,ej⟩ := (kind j le (hj le)).resolve_left ns
  rcases kind i inn hi with si | ⟨ri,ei⟩
  · exact c.ord.last_pair rj le c.root ej ai ib bj jn (mem_insert_of_mem si)
      (fun _ => mem_insert_self ..) clean free
  exact c.pair_new ri ai ib bj le ei ej clean free

theorem unique_jump (c : Cut G p n r t R S A)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ S.card+2)
    (ri : r < i) (inn : i ≤ n) (out : p i ∉ insert (p t) S) : ¬G.Adj (p 0) (p i) := by
  intro e
  let T := insert (p i) (insert (p t) S)
  have all (v) (hv : v ∈ T) : On p n v := by
    rcases mem_insert.mp hv with rfl | m
    · exact ⟨i,inn,rfl⟩
    rcases mem_insert.mp m with rfl | h
    · exact ⟨t,c.le,rfl⟩
    exact c.ord.pass _ (mem_union_left _ h)
  have kind (j) (jn : j ≤ n) (m : p j ∈ T) :
      p j ∈ S ∨ r < j ∧ G.Adj (p 0) (p j) := by
    rcases mem_insert.mp m with eq | m
    · rw [c.ord.line.inj jn inn eq]
      exact .inr ⟨ri,e⟩
    rcases mem_insert.mp m with eq | h
    · rw [c.ord.line.inj jn c.le eq]
      exact .inr ⟨c.lt,c.jump⟩
    exact .inl h
  obtain ⟨H,sub,st,low⟩ := c.promote ((subset_insert _ _).trans (subset_insert _ _)) all kind
  have := bound H (sub.trans sdiff_subset) st
  rw [card_insert_of_notMem out,card_insert_of_notMem c.extra] at low
  omega

theorem first (c : Cut G p n r t R S A) : First p n S r :=
  ⟨c.pos,c.rn,c.root,fun _ => c.bare⟩

theorem past (c : Cut G p n r t R S A) (ri : r ≤ i) (inn : i ≤ n) : p i ∉ run p r := by
  intro m
  obtain ⟨j,jr,eq⟩ := c.first.index m
  exact (jr.trans_le ri).ne (c.ord.line.inj (jr.le.trans c.rn) inn eq)

theorem trim (c : Cut G p n r t R S A)
    (ar : a < r) (prior : ∀ z, z < a → p z ∉ S ∪ A)
    (ri : r < i) (inn : i ≤ n) (ns : p i ∉ S) (edge : G.Adj (p a) (p i)) : a = 0 := by
  let q := fun j => p (a+j)
  have line : Line G q (n-a) := by
    constructor
    · intro j l hj hl e
      exact Nat.add_left_cancel (c.ord.line.inj (i := a+j) (j := a+l) (by omega) (by omega) e)
    intro j hj
    exact c.ord.line.adj (a+j) (by omega)
  have ord : MarkedOrder G q (n-a) R S A := by
    refine ⟨line,?_,?_,c.ord.forbid⟩
    · intro v hv
      obtain ⟨j,jn,rfl⟩ := c.ord.pass _ hv
      have aj := le_of_not_gt (fun h => prior j h hv)
      exact ⟨j-a,by omega,congrArg p (Nat.add_sub_of_le aj)⟩
    intro v hv onP
    obtain ⟨j,jn,rfl⟩ := onP
    exact c.ord.avoid _ hv ⟨a+j,by omega,rfl⟩
  have eq (j) (aj : a ≤ j) : q (j-a) = p j := congrArg p (Nat.add_sub_of_le aj)
  have low := c.best ord (show r-a < i-a by omega) (by omega)
    (by rw [eq _ ar.le]; exact c.root) (by rw [eq _ (by omega)]; exact ns)
    (by rw [eq _ (by omega)]; exact edge)
  omega

/-- The first mark of the frozen run misses every remaining
    required ordinary vertex. No assertion is made for unused vertices. -/
theorem mark_bound (c : Cut G p n r t R S A)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ S.card+2)
    (sub : U ⊆ A \ (run p r ∪ insert (p t) S)) (st : Stable G U) :
    U.card ≤ S.card+1 := by
  classical
  let F := (range r).filter fun a => p a ∈ S ∪ A
  obtain ⟨i,ir,mi⟩ := c.ord.plain_before c.rn c.root
  have mem : i ∈ F := mem_filter.mpr ⟨mem_range.mpr ir,mi⟩
  obtain ⟨a,ha,low⟩ := F.exists_min_image id ⟨i,mem⟩
  obtain ⟨ar,m⟩ := mem_filter.mp ha
  have lt := mem_range.mp ar
  have prior (l) (la : l < a) (h : p l ∈ S ∪ A) : False :=
    la.not_ge (low l (mem_filter.mpr ⟨mem_range.mpr (la.trans lt),h⟩))
  have ma := (mem_union.mp m).resolve_left (c.bare lt)
  have nu : p a ∉ U := fun h =>
    (mem_sdiff.mp (sub h)).2 (mem_union_left _ (c.first.mem lt))
  have sep (v) (hv : v ∈ U) : ¬G.Adj (p a) v := by
    obtain ⟨av,no⟩ := mem_sdiff.mp (sub hv)
    obtain ⟨nr,ns⟩ := notMem_union.mp no
    obtain ⟨j,jn,rfl⟩ := c.ord.pass _ (mem_union_right _ av)
    have rj : r < j := lt_of_not_ge (fun le => le.eq_or_lt.elim
      (fun e => ns (mem_insert_of_mem (e.symm ▸ c.root))) (fun h => nr (c.first.mem h)))
    intro edge
    have eq := c.trim lt prior rj jn (fun h => ns (mem_insert_of_mem h)) edge
    rw [eq] at edge
    exact c.unique_jump bound rj jn ns edge
  have both : Stable G (insert (p a) U) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl | h <;> rcases mem_insert.mp hy with rfl | m'
    · exact e.ne rfl
    · exact sep _ m' e
    · exact sep _ h e.symm
    exact st _ h _ m' e
  have := bound _ (insert_subset ma (sub.trans sdiff_subset)) both
  rw [card_insert_of_notMem nu] at this
  omega

/-- A path ending at the old first root cannot touch the frozen
    run from its free end, even if it uses a different support. -/
theorem avoids_run (c : Cut G p n r t R S A)
    (path : Six.Route G P x (p r)) (safe : Disjoint P R)
    (dis : Disjoint P (run p r)) (cover : S ∪ A ⊆ P ∪ run p r) :
    ¬Hits G x (run p r) := by
  intro touch
  obtain ⟨v,hv,xv⟩ := touch
  obtain ⟨i,ir,rfl⟩ := c.first.index hv
  have rn := c.rn
  have inn := ir.le.trans rn
  have sub : block p 0 i ⊆ run p r := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact c.first.mem ((mem_Icc.mp hj).2.trans_lt ir)
  have tail := path.back.join (block_route c.ord.line (Nat.zero_le i) inn).back
    (dis.mono_right sub) xv
  have inc : block p (i+1) (r-1) ⊆ run p r := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact block_mem (Nat.zero_le _) (mem_Icc.mp hj).2
  apply c.shorter ir tail (disjoint_union_left.mpr ⟨safe,c.avoid inn⟩)
    (mem_union_right _ (block_mem (Nat.zero_le _) le_rfl))
    (disjoint_union_right.mpr ⟨(dis.mono_right inc).symm,
      (MarkedOrder.dis c.ord.line (Nat.lt_succ_self i) inn (by omega)).symm⟩)
  intro v hv
  rcases mem_union.mp (cover hv) with h | h
  · exact mem_union_right _ (mem_union_left _ h)
  obtain ⟨j,jr,rfl⟩ := c.first.index h
  rcases le_or_gt j i with ji | ij
  · exact mem_union_right _ (mem_union_right _ (block_mem (Nat.zero_le _) ji))
  exact mem_union_left _ (block_mem ij (by omega))

end Cut

theorem joined_ends (first : Six.Route G P x y) (tail : Six.Route G T g z)
    (dis : Disjoint P T) (edge : G.Adj y g) :
    ∃ p n, Line G p n ∧ p 0 = x ∧ p n = z ∧ (∀ v, On p n v ↔ v ∈ P ∪ T) ∧
      ∃ i, p i = g ∧ i ≤ n ∧ ∀ v ∈ T, v ≠ g → ∃ j, i < j ∧ j ≤ n ∧ p j = v := by
  obtain ⟨l,hl,rfl,head,last⟩ := first
  obtain ⟨r,hr,rfl,beg,lastR⟩ := tail
  have h := K3.pathList_append hl hr dis last beg edge
  obtain ⟨c,d,w,hw,hp⟩ := K3.pathList_to_walk h
  have eq : c = x := by
    have e : (l ++ r).head? = some x := by rw [List.head?_append,head]; rfl
    simpa [← hw,List.head?_eq_some_head] using e
  have finish : d = z := by
    have e : (l ++ r).getLast? = some z := by rw [List.getLast?_append,lastR]; rfl
    simpa [← hw,List.getLast?_eq_some_getLast] using e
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
  refine ⟨_,_,line,by rw [w.getVert_zero,eq],by rw [w.getVert_length,finish],mem,l.length,e.trans h0,le,?_⟩
  intro v hv ne
  obtain ⟨i,hi,ev⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
  have n0 : i ≠ 0 := by rintro rfl; exact ne (ev.symm.trans h0)
  obtain ⟨lo,same⟩ := atR i hi
  exact ⟨_,by omega,lo,same.trans ev⟩

namespace Cut

theorem extend (c : Cut G p n r t R S A) (line : Line G q m) (eq : q m = p r)
    (safe : Disjoint U R) (dis : Disjoint U (run p r)) (cover : S ∪ A ⊆ U ∪ run p r)
    (mem : ∀ v, On q m v ↔ v ∈ U) :
    ∃ w, MarkedOrder G w (r+m) R S A ∧ (∀ i, i < r → w i = p i) ∧
      ∀ j, j ≤ m → w (r+m-j) = q j := by
  let w := fun i => if i < r then p i else q (r+m-i)
  have early (i) (ir : i < r) : w i = p i := by simp [w,ir]
  have late (i) (ri : r ≤ i) : w i = q (r+m-i) := by simp [w,not_lt.mpr ri]
  have root : w r = p r := by rw [late _ le_rfl,Nat.add_sub_cancel_left,eq]
  have tail (j) (jm : j ≤ m) : w (r+m-j) = q j := by
    rw [late _ (by omega),Nat.sub_sub_self (by omega)]
  have old (i) (ir : i < r) : w i ∈ run p r := by rw [early _ ir]; exact c.first.mem ir
  have new (i) (ri : r ≤ i) : w i ∈ U := (mem _).mp ⟨r+m-i,by omega,(late _ ri).symm⟩
  have rn := c.rn
  have good : Line G w (r+m) := by
    constructor
    · intro i j hi hj e
      rcases lt_or_ge i r with a | a <;> rcases lt_or_ge j r with b | b
      · rw [early _ a,early _ b] at e
        exact c.ord.line.inj (a.le.trans rn) (b.le.trans rn) e
      · exact (Finset.disjoint_left.mp dis (new _ b) (e ▸ old _ a)).elim
      · exact (Finset.disjoint_left.mp dis (new _ a) (e.symm ▸ old _ b)).elim
      rw [late _ a,late _ b] at e
      have := line.inj (i := r+m-i) (j := r+m-j) (by omega) (by omega) e
      omega
    intro i hi
    rcases lt_or_ge i r with a | a
    · rw [early _ a]
      rcases (show i+1 ≤ r from a).eq_or_lt with e | lt
      · have j := c.ord.line.adj i (a.trans_le rn)
        rwa [e,root,← e]
      rw [early _ lt]
      exact c.ord.line.adj _ (a.trans_le rn)
    rw [late _ a,late _ (by omega)]
    have e := (line.adj (r+m-(i+1)) (by omega)).symm
    rwa [show r+m-(i+1)+1 = r+m-i by omega] at e
  refine ⟨w,⟨good,?_,?_,c.ord.forbid⟩,early,tail⟩
  · intro v hv
    rcases mem_union.mp (cover hv) with u | h
    · obtain ⟨i,hi,rfl⟩ := (mem v).mpr u
      exact ⟨_,Nat.sub_le _ _,tail i hi⟩
    obtain ⟨i,hi,rfl⟩ := c.first.index h
    exact ⟨i,by omega,early _ hi⟩
  intro v hv onP
  obtain ⟨i,_,rfl⟩ := onP
  rcases lt_or_ge i r with a | a
  · exact Finset.disjoint_left.mp (c.avoid (Nat.sub_le r 1 |>.trans rn)) (old i a) hv
  exact Finset.disjoint_left.mp safe (new i a) hv

theorem cover (_c : Cut G p n r t R S A)
    (sub : insert (p t) S ∪ (A \ (run p r ∪ insert (p t) S)) ⊆ U) :
    S ∪ A ⊆ U ∪ run p r := by
  intro v h
  by_cases old : v ∈ run p r
  · exact mem_union_right _ old
  apply mem_union_left
  apply sub
  by_cases root : v ∈ insert (p t) S
  · exact mem_union_left _ root
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨(mem_union.mp h).resolve_left (fun m => root (mem_insert_of_mem m)),
      notMem_union.mpr ⟨old,root⟩⟩)

/-- After appending the frozen run, a crossing from the free side
    supplies the two chords in one common marked order. -/
theorem opposite (c : Cut G p n r t R S A)
    (line : Line G q m) (eq : q m = p r) (mem : ∀ v, On q m v ↔ v ∈ U)
    (safe : Disjoint U R) (dis : Disjoint U (run p r))
    (sub : insert (p t) S ∪ (A \ (run p r ∪ insert (p t) S)) ⊆ U)
    (ij : i < j) (jm : j ≤ m) (si : q i ∈ insert (p t) S)
    (nj : q j ∉ insert (p t) S) (edge : G.Adj (q 0) (q j)) :
    ∃ H ⊆ A, Stable G H ∧ S.card+3 ≤ H.card := by
  obtain ⟨w,ord,early,tail⟩ := c.extend line eq safe dis (c.cover sub) mem
  have root : w r = p r := by simpa [eq] using tail m le_rfl
  have endpt : w (r+m) = q 0 := tail 0 (Nat.zero_le _)
  have start := early 0 c.pos
  obtain ⟨l,lm,lt⟩ := (mem (p t)).mpr (sub (mem_union_left _ (mem_insert_self ..)))
  have lm' : l ≠ m := by
    rintro rfl
    exact c.extra ((eq.symm.trans lt) ▸ c.root)
  have jm' : j ≠ m := by
    rintro rfl
    exact nj (mem_insert_of_mem (eq.symm ▸ c.root))
  have new := (tail l lm).trans lt
  exact ord.opposite (show r < r+m-l by omega) (Nat.sub_le _ _) (by rw [new]; exact c.extra)
    (by rw [root]; exact c.root) (by rw [start,new]; exact c.jump)
    (show r < r+m-j by omega) (show r+m-j < r+m-i by omega) (Nat.sub_le _ _)
    (by rw [tail j jm,new]; exact nj) (by rw [tail i (ij.le.trans jm),new]; exact si)
    (by rw [endpt,tail j jm]; exact edge)

variable [Fintype V]

theorem quiet (c : Cut G p n r t R S A) (d : Block G M u k R S A)
    (bound : ∀ H ⊆ A, Stable G H → H.card ≤ S.card+2) :
    Quiet G (R ∪ run p r) (insert (p t) S)
      (A \ (run p r ∪ insert (p t) S)) {p r} := by
  intro P T x y g z head tail pt e gs zz safe sub
  have eq : z = p r := zz
  subst z
  obtain ⟨away,dis⟩ := disjoint_union_right.mp safe
  have cover := c.cover sub
  have path := head.join tail pt e
  have rn := c.rn
  have pos := c.pos
  have endEdge := c.ord.line.adj (r-1) (by omega)
  rw [show r-1+1 = r by omega] at endEdge
  have front := block_route c.ord.line (Nat.zero_le (r-1)) (by omega)
  obtain ⟨v,l,ord,zero,_⟩ := route_order c.ord.forbid (path.join front.back dis endEdge.symm)
    (disjoint_union_left.mpr ⟨away,c.avoid (by omega)⟩) cover
  have outside := d.protected_head _ _ ord
  rw [zero] at outside
  refine ⟨?_,?_⟩
  · rintro ⟨w,hw,edge⟩
    rcases mem_union.mp hw with h | h
    · exact outside ⟨_,h,edge⟩
    exact c.avoids_run path away dis cover ⟨_,h,edge⟩
  intro a ha na edge
  obtain ⟨q,m,line,h0,hm,mem,i,ei,_,later⟩ := joined_ends head tail pt e
  obtain ⟨j,ij,jm,rfl⟩ := later _ ha (fun eq => na (eq.symm ▸ gs))
  rw [← h0] at edge
  obtain ⟨H,inc,st,lo⟩ := c.opposite line hm mem away dis sub ij jm (ei.symm ▸ gs) na edge
  have := bound _ inc st
  omega

end Cut

/-- Indices of the promoted separators, read in the original
    direction. There is one more index for the end of the path. -/
structure Deck (G : SimpleGraph V) (p : ℕ → V) (n r t : ℕ) (R S A : Finset V)
    (m : ℕ) (a : ℕ → ℕ) : Prop where
  cut : Cut G p n r t R S A
  first : a 0 = r
  last : a (m+1) = n+1
  inc : ∀ i j, i < j → j ≤ m+1 → a i < a j
  root : ∀ i, i ≤ m → a i ≤ n ∧ p (a i) ∈ insert (p t) S
  all : ∀ v ∈ insert (p t) S, ∃ i, i ≤ m ∧ p (a i) = v

theorem Cut.deck (c : Cut G p n r t R S A) :
    ∃ a, Deck G p n r t R S A S.card a := by
  let B := (range (n+1)).filter (fun i => p i ∈ insert (p t) S)
  have idx (i) : i ∈ B ↔ i ≤ n ∧ p i ∈ insert (p t) S := by
    simp only [B,mem_filter,mem_range,Nat.lt_succ_iff]
  have all : ∀ v ∈ insert (p t) S, ∃ i ∈ B, p i = v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨t,(idx _).mpr ⟨c.le,mem_insert_self ..⟩,rfl⟩
    obtain ⟨i,hi,rfl⟩ := c.ord.pass _ (mem_union_left _ h)
    exact ⟨i,(idx _).mpr ⟨hi,hv⟩,rfl⟩
  have im : B.image p = insert (p t) S :=
    Finset.Subset.antisymm (image_subset_iff.mpr (fun i h => ((idx _).mp h).2))
      (fun v hv => mem_image.mpr (all v hv))
  have inj : Set.InjOn p (B : Set ℕ) :=
    fun i hi j hj => c.ord.line.inj ((idx i).mp hi).1 ((idx j).mp hj).1
  have sz : B.card = S.card+1 := by
    rw [← card_image_of_injOn inj,im,card_insert_of_notMem c.extra]
  have miss : n+1 ∉ B := fun h => Nat.not_succ_le_self _ ((idx _).mp h).1
  obtain ⟨a,reg,lt,onto⟩ := rank_list (insert (n+1) B) (S.card+1)
    (by rw [card_insert_of_notMem miss,sz])
  have last : a (S.card+1) = n+1 := by
    obtain ⟨i,hi,e⟩ := onto _ (mem_insert_self ..)
    rcases mem_insert.mp (reg _ le_rfl) with g | g
    · exact g
    have := ((idx _).mp g).1
    exact (hi.not_gt ((lt _ _ le_rfl hi).mp (by omega))).elim
  have root (i) (hi : i ≤ S.card) : a i ≤ n ∧ p (a i) ∈ insert (p t) S := by
    have h := (lt _ _ (Nat.le_succ_of_le hi) le_rfl).mpr (Nat.lt_succ_of_le hi)
    rw [last] at h
    exact (idx _).mp ((mem_insert.mp (reg _ (Nat.le_succ_of_le hi))).resolve_left h.ne)
  have locate (i) (hi : i ∈ B) : ∃ j, j ≤ S.card ∧ a j = i := by
    obtain ⟨j,hj,e⟩ := onto _ (mem_insert_of_mem hi)
    exact ⟨j,by
      have ne : j ≠ S.card+1 := by rintro rfl; rw [last] at e; exact miss (e.symm ▸ hi)
      omega,e⟩
  refine ⟨a,c,?_,last,fun i j ij hi => (lt i j (ij.le.trans hi) hi).mpr ij,root,?_⟩
  · obtain ⟨j,hj,e⟩ := locate r ((idx _).mpr ⟨c.rn,mem_insert_of_mem c.root⟩)
    have lo := le_of_not_gt (fun h => c.free h (root 0 (Nat.zero_le _)).2)
    have hi : ¬a j < a 0 := fun h => Nat.not_lt_zero j
      ((lt j 0 (Nat.le_succ_of_le hj) (Nat.zero_le _)).mp h)
    omega
  intro v hv
  obtain ⟨i,hi,rfl⟩ := all _ hv
  obtain ⟨j,hj,e⟩ := locate i hi
  exact ⟨j,hj,congrArg p e⟩

variable {f : ℕ → ℕ} {D : ℕ → Finset V}

def interval (p : ℕ → V) (f : ℕ → ℕ) (i : ℕ) : Finset V :=
  block p (f i+1) (f (i+1)-1)

namespace Deck

theorem mono (d : Deck G p n r t R S A m f) (ij : i ≤ j) (jm : j ≤ m+1) :
    f i ≤ f j := by
  rcases ij.eq_or_lt with rfl | h
  · exact le_rfl
  exact (d.inc _ _ h jm).le

theorem next (d : Deck G p n r t R S A m f) (im : i ≤ m) :
    f (i+1) ≤ n+1 ∧ (f (i+1) ≤ n → p (f (i+1)) ∈ insert (p t) S) := by
  rcases im.eq_or_lt with rfl | lt
  · rw [d.last]
    exact ⟨le_rfl,by omega⟩
  exact ⟨(d.root _ lt).1.trans (Nat.le_succ _),fun _ => (d.root _ lt).2⟩

theorem marked (d : Deck G p n r t R S A m f) (im : i ≤ m) :
    ∃ y, f i < y ∧ y < f (i+1) ∧ p y ∈ S ∪ A := by
  have c := d.cut
  have lt := d.inc _ _ (Nat.lt_succ_self i) (Nat.succ_le_succ im)
  obtain ⟨lo,si⟩ := d.root _ im
  rcases im.eq_or_lt with rfl | e
  · rw [d.last]
    obtain ⟨j,a,b,h⟩ := c.ord.later c.lt c.le c.root c.jump lo si
    exact ⟨_,a,Nat.lt_succ_of_le b,h⟩
  obtain ⟨up,sj⟩ := d.root _ e
  exact c.ord.between c.lt c.le c.root c.jump lt up si sj

theorem bounds (d : Deck G p n r t R S A m f) (im : i ≤ m) :
    f i+1 ≤ f (i+1)-1 ∧ f (i+1)-1 ≤ n := by
  obtain ⟨_,lo,hi,_⟩ := d.marked im
  have := (d.next im).1
  omega

theorem inside (d : Deck G p n r t R S A m f)
    (im : i ≤ m) (lo : f i < j) (up : j < f (i+1)) :
    r < j ∧ j ≤ n ∧ p j ∉ insert (p t) S := by
  have ri := d.mono (Nat.zero_le i) (Nat.le_succ_of_le im)
  rw [d.first] at ri
  have jn := (d.next im).1
  refine ⟨ri.trans_lt lo,by omega,?_⟩
  intro h
  obtain ⟨l,lm,e⟩ := d.all _ h
  have eq := d.cut.ord.line.inj (d.root _ lm).1 (by omega : j ≤ n) e
  rcases le_or_gt l i with li | il
  · have := d.mono li (Nat.le_succ_of_le im)
    omega
  have : f (i+1) ≤ f l := d.mono il (Nat.le_succ_of_le lm)
  omega

theorem locate (d : Deck G p n r t R S A m f) (rj : r < j) (jn : j ≤ n)
    (ns : p j ∉ insert (p t) S) : ∃ i, i ≤ m ∧ f i < j ∧ j < f (i+1) := by
  let F := (range (m+1)).filter fun i => f i < j
  have zero : 0 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [d.first]⟩
  obtain ⟨i,hi,top⟩ := F.exists_max_image id ⟨_,zero⟩
  obtain ⟨m',lo⟩ := mem_filter.mp hi
  have im := Nat.le_of_lt_succ (mem_range.mp m')
  refine ⟨i,im,lo,?_⟩
  rcases im.eq_or_lt with rfl | lt
  · rw [d.last]; omega
  have ne : j ≠ f (i+1) := fun e => ns (e.symm ▸ (d.root _ lt).2)
  by_contra! le
  have h : i+1 ≤ i := top _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
  omega

theorem pick (d : Deck G p n r t R S A m f) (im : i ≤ m) :
    ∃ j, f i < j ∧ j < f (i+1) ∧ p j ∈ A \ (run p r ∪ insert (p t) S) ∧
      ∀ z, j < z → z < f (i+1) → p z ∉ S ∪ A := by
  obtain ⟨y,lo,up,my⟩ := d.marked im
  let F := (range (f (i+1))).filter fun z => p z ∈ S ∪ A
  have hy : y ∈ F := mem_filter.mpr ⟨mem_range.mpr up,my⟩
  obtain ⟨j,hj,top⟩ := F.exists_max_image id ⟨_,hy⟩
  obtain ⟨lim,m⟩ := mem_filter.mp hj
  have low := lo.trans_le (show y ≤ j from top y hy)
  have high := mem_range.mp lim
  obtain ⟨rj,jn,ns⟩ := d.inside im low high
  have free := notMem_union.mpr ⟨d.cut.past rj.le jn,ns⟩
  exact ⟨j,low,high,mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left
    (fun h => ns (mem_insert_of_mem h)),free⟩,fun z jz up m =>
      jz.not_ge (top z (mem_filter.mpr ⟨mem_range.mpr up,m⟩))⟩

theorem reps (d : Deck G p n r t R S A m f) :
    ∃ g : ℕ → V, (∀ i ∈ range (m+1),
      g i ∈ interval p f i ∩ (A \ (run p r ∪ insert (p t) S))) ∧
      Stable G ((range (m+1)).image g) := by
  classical
  have grab (i : ℕ) (im : i ≤ m) := d.pick im
  choose! w lo up mark clear using grab
  have ord (i j) (ij : i < j) (jm : j ≤ m) : ¬G.Adj (p (w i)) (p (w j)) := by
    have im := ij.le.trans jm
    have c := d.cut
    have lt := (d.mono ij (Nat.le_succ_of_le jm)).trans_lt (lo j jm)
    exact c.ord.last_pair c.lt c.le c.root c.jump (up i im) lt (up j jm) (d.next jm).1
      (d.root _ (ij.trans_le jm)).2 (d.next jm).2 (clear i im) (clear j jm)
  refine ⟨fun i => p (w i),?_,?_⟩
  · intro i hi
    have im := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_inter.mpr ⟨block_mem (lo i im) (by have := up i im; omega),mark i im⟩
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact ord i j h (Nat.le_of_lt_succ (mem_range.mp hj)) e
  · exact e.ne rfl
  exact ord j i h (Nat.le_of_lt_succ (mem_range.mp hi)) e.symm

variable [Fintype V]

theorem grow (d : Deck G p n r t R S A m f) :
    ∃ D, Rooms G (R ∪ run p r) (insert (p t) S) (A \ (run p r ∪ insert (p t) S))
        (range (m+1)) D ∧ (∀ i, i ≤ m → interval p f i ⊆ D i) := by
  let I := range (m+1)
  let Y := (R ∪ run p r ∪ insert (p t) S)ᶜ
  have sub (i) (hi : i ∈ I) : interval p f i ⊆ Y := by
    have im := Nat.le_of_lt_succ (mem_range.mp hi)
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,up⟩ := mem_Icc.mp hj
    obtain ⟨rj,jn,ns⟩ := d.inside im lo (by omega)
    have nr : p j ∉ R := fun h => d.cut.ord.avoid _ h ⟨j,jn,rfl⟩
    exact mem_compl.mpr (notMem_union.mpr ⟨notMem_union.mpr ⟨nr,d.cut.past rj.le jn⟩,ns⟩)
  have conn (i) (hi : i ∈ I) : (G.induce (interval p f i : Set V)).Connected := by
    obtain ⟨lo,up⟩ := d.bounds (Nat.le_of_lt_succ (mem_range.mp hi))
    exact route_conn (block_route d.cut.ord.line lo up)
  have sep (i j) (lt : i < j) (hj : j ∈ I) : Disjoint (interval p f i) (interval p f j) := by
    have jm := Nat.le_of_lt_succ (mem_range.mp hj)
    have : f (i+1) ≤ f j := d.mono lt (Nat.le_succ_of_le jm)
    exact MarkedOrder.dis d.cut.ord.line (show f (i+1)-1 < f j+1 by omega)
      (d.bounds (lt.le.trans jm)).2 (d.bounds jm).2
  obtain ⟨D,seed,inside,con,dis,cl⟩ := domains G I (interval p f) Y sub conn
    (fun i hi j hj ne => (lt_or_gt_of_ne ne).elim (fun h => sep i j h hj)
      (fun h => (sep j i h hi).symm))
  obtain ⟨g,hg,st⟩ := d.reps
  refine ⟨D,⟨?_,con,dis,?_,g,?_,st⟩,fun i hi => seed _ (mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  · exact fun i hi x hx => notMem_union.mp (mem_compl.mp (inside i hi hx))
  · exact fun i hi x hx y nr ns => cl i hi x hx y (mem_compl.mpr (notMem_union.mpr ⟨nr,ns⟩))
  exact fun i hi => inter_subset_inter (seed i hi) (Subset.refl _) (hg i hi)

omit [Fintype V] in
theorem distributes (d : Deck G p n r t R S A m f)
    (rooms : Rooms G (R ∪ run p r) (insert (p t) S) (A \ (run p r ∪ insert (p t) S))
      (range (m+1)) D) (seed : ∀ i, i ≤ m → interval p f i ⊆ D i) :
    (∀ v ∈ A \ (run p r ∪ insert (p t) S), ∃ i ∈ range (m+1), v ∈ D i) ∧
    ∀ i, i ≤ m → D i ∩ (A \ (run p r ∪ insert (p t) S)) ⊆ interval p f i := by
  have which (v) (hv : v ∈ A \ (run p r ∪ insert (p t) S)) :
      ∃ i, i ≤ m ∧ v ∈ interval p f i := by
    obtain ⟨ma,no⟩ := mem_sdiff.mp hv
    obtain ⟨nr,ns⟩ := notMem_union.mp no
    obtain ⟨j,jn,rfl⟩ := d.cut.ord.pass _ (mem_union_right _ ma)
    have rj : r < j := lt_of_not_ge (fun le => le.eq_or_lt.elim
      (fun e => ns (mem_insert_of_mem (e.symm ▸ d.cut.root))) (fun h => nr (d.cut.first.mem h)))
    obtain ⟨i,im,lo,up⟩ := d.locate rj jn ns
    exact ⟨i,im,block_mem lo (by omega)⟩
  constructor
  · intro v hv
    obtain ⟨i,im,h⟩ := which v hv
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le im),seed _ im h⟩
  intro i im v hv
  obtain ⟨di,m⟩ := mem_inter.mp hv
  obtain ⟨j,jm,h⟩ := which _ m
  by_cases eq : j = i
  · exact eq ▸ h
  exact (Finset.disjoint_left.mp (rooms.separate _ (mem_range.mpr (Nat.lt_succ_of_le jm))
    _ (mem_range.mpr (Nat.lt_succ_of_le im)) eq) (seed _ jm h) di).elim

omit [Fintype V] in
theorem weave (d : Deck G p n r t R S A m f) (seed : ∀ i, i ≤ m → interval p f i ⊆ D i)
    (marks : ∀ i, i ≤ m → D i ∩ (A \ (run p r ∪ insert (p t) S)) ⊆ interval p f i) :
    Weave G (insert (p t) S) (A \ (run p r ∪ insert (p t) S)) (range (m+1)) D {p r}
      m (m+1) (fun i => m-i) (fun i => p (f (m-i))) := by
  refine ⟨Nat.le_succ _,le_rfl,by omega,fun i _ => mem_range.mpr (by omega),
    fun i j hi hj eq => by omega,?_,fun i _ => (d.root _ (Nat.sub_le m i)).2,?_,?_,?_,
    (by omega),?_⟩
  · intro i hi
    have im := mem_range.mp hi
    exact ⟨m-i,by omega,by omega⟩
  · intro i j hi hj e
    have eq := d.cut.ord.line.inj (d.root _ (Nat.sub_le m i)).1 (d.root _ (Nat.sub_le m j)).1 e
    rcases lt_trichotomy (m-i) (m-j) with lt | eq' | lt
    · exact ((d.inc _ _ lt (by omega)).ne eq).elim
    · omega
    exact ((d.inc _ _ lt (by omega)).ne eq.symm).elim
  · intro v hv
    obtain ⟨i,im,e⟩ := d.all _ hv
    exact ⟨m-i,by omega,by rwa [Nat.sub_sub_self im]⟩
  · intro _
    simp [d.first]
  intro i im
  have jm := Nat.sub_le m i
  obtain ⟨lo,up⟩ := d.bounds jm
  refine ⟨_,seed _ jm,marks _ jm,_,_,(block_route d.cut.ord.line lo up).back,?_,?_⟩
  · intro pos
    rw [show m-(i-1) = m-i+1 by omega]
    have h := (d.root (m-i+1) (by omega)).1
    have e := d.cut.ord.line.adj (f (m-i+1)-1) (by omega)
    rwa [show f (m-i+1)-1+1 = f (m-i+1) by omega] at e
  intro _
  exact (d.cut.ord.line.adj _ (by omega)).symm

end Deck

variable [Fintype V]

theorem Cut.tips (c : Cut G p n r t R S A) (d : Block G M u k R S A) :
    insert (p t) S ⊆ fringe G (R ∪ run p r) := by
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · have no : p t ∉ R := fun h => c.ord.avoid _ h ⟨t,c.le,rfl⟩
    exact mem_fringe.mpr ⟨notMem_union.mpr ⟨no,c.past c.lt.le c.le⟩,_,
      mem_union_right _ (c.first.mem c.pos),c.jump⟩
  obtain ⟨nr,x,hx,e⟩ := mem_fringe.mp (d.tips h)
  have outside : v ∉ run p r := by
    intro m
    obtain ⟨i,ir,rfl⟩ := c.first.index m
    exact c.bare ir h
  exact mem_fringe.mpr ⟨notMem_union.mpr ⟨nr,outside⟩,x,mem_union_left _ hx,e⟩

/-- The old first root has access to two nonadjacent vertices, one
    through each of the two parts now kept outside the moving path. -/
theorem Cut.heavy (c : Cut G p n r t R S A) (d : Block G M u k R S A) :
    2 ≤ capacity G (p r) (R ∪ run p r) := by
  have rn := c.rn
  have pos := c.pos
  have outside : p r ∉ run p r := c.past le_rfl rn
  have start := c.first.mem c.pos
  obtain ⟨nr,v,hv,e⟩ := mem_fringe.mp (d.tips c.root)
  have path := block_route c.ord.line (Nat.zero_le (r-1)) (by omega)
  have edge := c.ord.line.adj (r-1) (by omega)
  rw [show r-1+1 = r by omega] at edge
  by_contra! low
  have cap (B : Finset V) (sub : B ⊆ R ∪ run p r) : capacity G (p r) B ≤ 1 := by
    obtain ⟨H,inc,tree,sz⟩ := capacity_witness G (p r) B
    have := capacity_ge (inc.trans sub) tree
    omega
  have ea := capacity_one_adj (route_conn path) outside ⟨_,path.last,edge.symm⟩
    (cap _ subset_union_right) start
  have eu := capacity_one_adj d.connected nr ⟨v,hv,e.symm⟩ (cap _ subset_union_left) d.centre
  have off : p 0 ∉ R := fun h => c.ord.avoid _ h ⟨0,Nat.zero_le _,rfl⟩
  have ne : p 0 ≠ u := fun h => off (h.symm ▸ d.centre)
  have no : ¬G.Adj (p 0) u := fun f => d.protected_head _ _ c.ord ⟨_,d.centre,f⟩
  have st : Stable G {p 0,u} := by
    intro x hx y hy f
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact f.ne rfl
    · exact no f
    · exact no f.symm
    exact f.ne rfl
  have adj : ∀ x ∈ ({p 0,u} : Finset V), G.Adj x (p r) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | m
    · exact ea.symm
    rw [mem_singleton.mp m]
    exact eu.symm
  have sub : ({p 0,u} : Finset V) ⊆ R ∪ run p r :=
    insert_subset (mem_union_right _ start) (singleton_subset_iff.mpr (mem_union_left _ d.centre))
  have := capacity_ge sub (star_of_stable (fun h => (adj _ h).ne rfl) st adj)
  rw [card_pair ne] at this
  omega

theorem Cut.fixed_impossible (c : Cut G p n r t R S A) (d : Block G M u k R S A)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (small : ∀ H ⊆ A, Stable G H → H.card ≤ k+2) : False := by
  obtain ⟨_,_,_,_,J,sub,st,lo⟩ :=
    c.ord.independent ⟨r,t,c.lt,c.le,c.root,c.extra,c.jump⟩
  have upper := small J (sub.trans sdiff_subset) st
  have size : S.card = k := by have := d.wide; omega
  have bound : ∀ H ⊆ A, Stable G H → H.card ≤ S.card+2 := by rw [size]; exact small
  obtain ⟨f,deck⟩ := c.deck
  obtain ⟨D,rooms,seed⟩ := deck.grow
  obtain ⟨all,marks⟩ := deck.distributes rooms seed
  have tab : Table G k (R ∪ run p r) (insert (p t) S) (A \ (run p r ∪ insert (p t) S))
      (range (S.card+1)) D {p r} S.card (S.card+1)
      (fun i => S.card-i) (fun i => p (f (S.card-i))) :=
    ⟨deck.weave seed marks,rooms,all,c.tips d,⟨_,mem_union_left _ d.centre⟩,
      c.quiet d bound,hs,ht,hk⟩
  refine tab.impossible d.wide ?_ (fun H inc => small H (inc.trans sdiff_subset)) ?_
  · intro _
    rw [Nat.sub_self,deck.first]
    exact c.heavy d
  intro _ H inc stable
  have := c.mark_bound bound inc stable
  omega

/-- A blocked prescribed set always has k+4 independent members
    including its missing centre. -/
theorem Block.gain_four (d : Block G M u k R S A)
    (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k+4 ≤ J.card := by
  by_contra! no
  have bound (H) (inc : H ⊆ A) (st : Stable G H) : H.card ≤ k+2 := by
    obtain ⟨sub,stable,sz⟩ := d.lift inc st
    have := no _ sub (mem_insert_self ..) stable
    omega
  obtain ⟨p,n,r,t,c⟩ := choose_cut (d.first_cross hk hs ht bound)
  exact c.fixed_impossible d hk hs ht bound

theorem terminal_four (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (no : ¬Passes G M) (one : Passes G (M.erase u)) :
    ∃ J ⊆ M, u ∈ J ∧ Stable G J ∧ k+4 ≤ J.card := by
  obtain ⟨R,S,A,d⟩ := blocked (by omega : 2 ≤ k) hs no one
  exact d.gain_four hk hs ht

/-- Extension from a prescribed set N. Every large independent
    subset of M must lie entirely inside N. Intermediate paths
    may be changed, so there is no restriction on their support. -/
theorem extend_three {N : Finset V} (hk : 4 ≤ k) (hs : CutBound G k) (ht : TreeBound G k)
    (base : Passes G N) (cover : ∀ H ⊆ M, Stable G H → k+4 ≤ H.card → H ⊆ N) :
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
    obtain ⟨H,inc,mem,st,lo⟩ := terminal_four hk hs ht no one
    exact nx (cover H inc st lo mem)

/-- Arbitrary prescribed sets of independence at most k+3.
    No assumption on the independence of the entire graph. -/
theorem passes_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (small : ∀ H ⊆ M, Stable G H → H.card ≤ k+3) :
    Passes G M := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  by_cases four : 4 ≤ k
  · apply extend_three four hs ht (Passes.point G x)
    intro H sub st lo
    have := small H sub st
    omega
  have tr := small_connectivity hc hk hs ht (by omega)
  obtain ⟨p,n,hp⟩ := Long.exists_path G x
  exact ⟨p,n,hp.toLine,fun v _ => long_spans tr hp v⟩

/-- Any one path covering the union of the large independent sets
    suffices. The path in the conclusion may have different edges. -/
theorem trace_iff_large_four (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (cover : ∀ H : Finset V, Stable G H → k+4 ≤ H.card → H ⊆ M) :
    Trace G ↔ Passes G M := by
  classical
  constructor
  · intro tr
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨p,n,hp⟩ := Long.exists_path G x
    exact ⟨p,n,hp.toLine,fun v _ => long_spans tr hp v⟩
  intro base
  by_cases four : 4 ≤ k
  · obtain ⟨p,n,h,all⟩ := extend_three (M := univ) four hs ht base (fun H _ => cover H)
    exact h.ham (fun v => all v (mem_univ _))
  exact small_connectivity hc hk hs ht (by omega)

end Wow199.Fan
