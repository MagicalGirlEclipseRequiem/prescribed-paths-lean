import PrescribedPaths.AlphaBase

/- AlphaMoveBand -/
section
/- In the absence of crossings every cut between runs survives rotations.
   A predicate constant on the runs can consequently be tested in any
   reachable ordering. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n i j t : ℕ}
  {S : Finset V} {F : V → Prop}

def Band (p : ℕ → V) (n : ℕ) (S : Finset V) (F : V → Prop) : Prop :=
  ∀ i, i < n → p i ∉ S → p (i+1) ∉ S → (F (p i) ↔ F (p (i+1)))

namespace Band

theorem change (h : Band p n S F) (e : ∀ i, i ≤ n → q i = p i) : Band q n S F := by
  intro i hi
  rw [e i hi.le,e (i+1) hi]
  exact h i hi

theorem flip (h : Band p n S F) : Band (rev p n) n S F := by
  intro i hi
  unfold rev
  rw [show n-i = n-(i+1)+1 by omega]
  exact fun a b => (h _ (by omega) b a).symm

theorem flip_iff : Band (rev p n) n S F ↔ Band p n S F :=
  ⟨fun h => h.flip.change (fun i hi => by simp [rev,Nat.sub_sub_self hi]),flip⟩

theorem along (h : Band p n S F) (hi : i ≤ n) (off : ∀ j, j ≤ i → p j ∉ S) :
    F (p 0) ↔ F (p i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (ih (by omega) (fun j hj => off j (by omega))).trans
      (h i hi (off i (by omega)) (off _ le_rfl))

theorem edge (h : Band p n S F) (hc : ¬Crossing G p n S) (hi : i ≤ n)
    (e : G.Adj (p 0) (p i)) (out : p i ∉ S) : F (p 0) ↔ F (p i) := by
  apply h.along hi
  intro j hj hs
  rcases hj.eq_or_lt with rfl | lt
  · exact out hs
  exact hc ⟨j,i,lt,hi,hs,out,e⟩

theorem rotate (h : Band p n S F) (hc : ¬Crossing G p n S) (hi : i ≤ n)
    (e : G.Adj (p 0) (p i)) : Band (turn p i) n S F := by
  intro j hj
  simp only [turn]
  split_ifs
  · rw [show i-1-j = i-1-(j+1)+1 by omega]
    exact fun a b => (h _ (by omega) b a).symm
  · rw [show i-1-j = 0 by omega,show j+1=i by omega]
    exact fun _ b => h.edge hc hi e b
  · omega
  exact h j hj

theorem rotate_iff (hc : ¬Crossing G p n S) (hr : ¬Crossing G (turn p i) n S)
    (l : Line G p n) (hi : i ≤ n) (e : G.Adj (p 0) (p i)) :
    Band (turn p i) n S F ↔ Band p n S F := by
  refine ⟨fun h => ?_,fun h => h.rotate hc hi e⟩
  have pos : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
  have e' : G.Adj (turn p i 0) (turn p i i) := by
    simpa [turn,pos,Nat.sub_add_cancel pos] using l.adj (i-1) (by omega)
  apply (h.rotate hr hi e').change
  intro j _
  by_cases hj : j < i
  · simp only [turn,ite_eq_left hj,ite_eq_left (show i-1-j < i by omega)]
    rw [show i-1-(i-1-j) = j by omega]
  simp [turn,hj]

end Band

def Before (q : ℕ → V) (t : ℕ) (a : V) : Prop := ∃ j, j < t ∧ q j = a

theorem before_at (l : Line G q n) (ht : t ≤ n) (hi : i ≤ n) :
    Before q t (q i) ↔ i < t := by
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,eq⟩
  exact (l.inj (by omega) hi eq) ▸ hj

theorem before_band (l : Line G q n) (ht : t ≤ n) (hs : q t ∈ S) :
    Band q n S (Before q t) := by
  intro i hi _ h
  rw [before_at l ht hi.le,before_at l ht hi]
  have : i+1 ≠ t := by rintro rfl; exact h hs
  omega

variable [Fintype V] [DecidableEq V] {w x z a b : V} {k : ℕ} {R Y : Finset V}

/-- The two leaves of an induced three-vertex path of endpoints. -/
structure Quiet (G : SimpleGraph V) (w : V) (p : ℕ → V) (n k : ℕ)
    (R S Y : Finset V) (x z : V) : Prop where
  board : Board G w p n k R S Y
  avoid : ∀ q, Reach G p n q → ¬Crossing G q n S
  left : x ∈ ends G p n
  right : z ∈ ends G p n
  diff : x ≠ z
  miss : ¬G.Adj x z
  link : ∃ y ∈ ends G p n, G.Adj x y ∧ G.Adj y z

namespace Quiet

theorem band (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) :
    Band q n S F ↔ Band p n S F := by
  induction h with
  | base => rfl
  | flip _ ih => exact Band.flip_iff.trans ih
  | rotate h hi e ih =>
    exact (Band.rotate_iff (d.avoid _ h) (d.avoid _ (h.rotate hi e))
      (h.line d.board.path.toLine) hi e).trans ih

theorem end_info (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (ha : a ∈ ends G p n) : On q n a ∧ a ∈ Y ∧ a ∉ S := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp ha
  have br := d.board.reach hr
  have on := br.path.mem (Nat.zero_le _)
  exact ⟨h.same.mpr (hr.same.mp on),br.inY on br.first,br.first⟩

theorem follows (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (ha : a ∈ ends G p n) (hb : b ∉ S) (e : G.Adj a b) (f : Band q n S F) :
    On q n b ∧ (F a ↔ F b) := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp ha
  have hon := (d.board.reach hr).path.head_on e
  refine ⟨h.same.mpr (hr.same.mp hon),?_⟩
  obtain ⟨i,hi,rfl⟩ := hon
  exact ((d.band hr).mpr ((d.band h).mp f)).edge (d.avoid _ hr) hi e hb

theorem leaves (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (f : Band q n S F) : F x ↔ F z := by
  obtain ⟨y,hy,ex,ez⟩ := d.link
  exact (d.follows h d.left (d.end_info h hy).2.2 ex f).2.trans
    (d.follows h hy (d.end_info h d.right).2.2 ez f).2

theorem across (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (ha : q i ∈ ends G p n) (hj : j ≤ n) (hit : i < t) (htj : t < j)
    (hs : q t ∈ S) (out : q j ∉ S) : ¬G.Adj (q i) (q j) := by
  intro e
  have l := h.line d.board.path.toLine
  have hn := htj.le.trans hj
  have f := (d.follows h ha out e (before_band l hn hs)).2
  exact htj.not_ge (((before_at l hn hj).mp (f.mp ⟨_,hit,rfl⟩)).le)

theorem back (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (ha : q j ∈ ends G p n) (hj : j ≤ n) (hit : i < t) (htj : t < j)
    (hs : q t ∈ S) (out : q i ∉ S) : ¬G.Adj (q j) (q i) := by
  intro e
  have l := h.line d.board.path.toLine
  have hn := htj.le.trans hj
  have f := (d.follows h ha out e (before_band l hn hs)).2
  exact htj.not_ge (((before_at l hn hj).mp (f.mpr ⟨_,hit,rfl⟩)).le)

end Quiet
end Wow199.Alpha

namespace Wow199.Alpha.Quiet
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w x z a : V} {p q : ℕ → V} {n k i j t : ℕ} {R S Y J : Finset V}

omit [Fintype V] in
private theorem stable_insert (h : Stable G J) (ha : ∀ b ∈ J, ¬G.Adj a b) :
    Stable G (insert a J) := by
  intro b hb c hc e
  rcases mem_insert.mp hb with rfl | hb'
  · rcases mem_insert.mp hc with rfl | hc'
    · exact e.ne rfl
    exact ha c hc' e
  rcases mem_insert.mp hc with rfl | hc'
  · exact ha b hb' e.symm
  exact h b hb' c hc' e

/-- Fix one leaf at the far end. A reachable endpoint in the initial
    run sees its first vertex, or the two exceptional leaves would
    supply a second independent surplus. -/
theorem star (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (ht : t ≤ n) (hs : q t ∈ S) (off : ∀ j, j < t → q j ∉ S)
    (hi : i < t) (pos : 0 < i) (he : q i ∈ ends G p n) : G.Adj (q 0) (q i) := by
  subst x
  have b := d.board.reach h
  have tt : t < n := lt_of_le_of_ne ht (by rintro rfl; exact b.last hs)
  let L := (range n).filter (fun j => q j ∈ S)
  have mt : t ∈ L := mem_filter.mpr ⟨mem_range.mpr tt,hs⟩
  obtain ⟨l,ml,hmax⟩ := L.exists_max_image id ⟨t,mt⟩
  obtain ⟨ml,sl⟩ := mem_filter.mp ml
  have ln := mem_range.mp ml
  have tl : t ≤ l := hmax t mt
  obtain ⟨⟨v,hv,rfl⟩,zY,zS⟩ := d.end_info h d.right
  have lv : l < v := by
    have f := d.leaves h (before_band b.path.toLine ln.le sl)
    have nl : ¬Before q l (q n) := fun hl =>
      ln.not_ge ((before_at b.path.toLine ln.le le_rfl).mp hl).le
    have vv : ¬v < l := fun vl => nl (f.mpr ⟨v,vl,rfl⟩)
    exact lt_of_le_of_ne (by omega) (by rintro rfl; exact zS sl)
  let J := (Plus q n S).erase (q (l+1))
  have mlast : q (l+1) ∈ Plus q n S := mem_insert_of_mem (ahead.mpr ⟨l,ln,sl,rfl⟩)
  have size : J.card = k := by
    unfold J
    rw [card_erase_of_mem mlast,b.sides.size,b.size,Nat.add_sub_cancel]
  have sub : J ⊆ Plus q n S := erase_subset _ _
  have ino : ∀ a ∈ J, a ∉ S :=
    fun _ ha => Finset.disjoint_left.mp b.sides.left (b.sides.inner (sub ha))
  have early : ∀ a ∈ J, ∃ j, j < l ∧ q j = a := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨0,by omega,rfl⟩
    obtain ⟨j,hj,sj,rfl⟩ := ahead.mp ha
    have jl : j ≤ l := hmax j (mem_filter.mpr ⟨mem_range.mpr hj,sj⟩)
    have jn : j ≠ l := by rintro rfl; exact ne rfl
    exact ⟨j+1, (b.pair (lt_of_le_of_ne jl jn) ln.le sj sl).1,rfl⟩
  have late {r : ℕ} (lr : l < r) (rn : r ≤ n) (hr : q r ∈ ends G p n) :
      q r ∉ J ∧ ∀ a ∈ J, ¬G.Adj (q r) a := by
    constructor
    · intro hJ
      obtain ⟨j,hj,eq⟩ := early _ hJ
      have := b.path.inj (by omega) rn eq
      omega
    intro a ha
    obtain ⟨j,hj,rfl⟩ := early _ ha
    exact d.back h hr rn hj lr sl (ino _ ha)
  obtain ⟨xn,xmiss⟩ := late ln le_rfl d.left
  obtain ⟨zn,zmiss⟩ := late lv hv d.right
  by_contra ne
  have ip : q i ∉ J := by
    intro hJ
    rcases mem_insert.mp (sub hJ) with h0 | hm
    · have := b.path.inj (by omega) (Nat.zero_le _) h0
      omega
    obtain ⟨j,hj,sj,eq⟩ := ahead.mp hm
    have := b.path.inj hj (by omega) eq
    exact off j (by omega) sj
  have imiss : ∀ a ∈ J, ¬G.Adj (q i) a := by
    intro a ha
    rcases mem_insert.mp (sub ha) with rfl | hm
    · exact fun e => ne e.symm
    obtain ⟨j,hj,sj,rfl⟩ := ahead.mp hm
    have tj : t ≤ j := le_of_not_gt (fun h' => off j h' sj)
    exact d.across h he hj (lt_of_lt_of_le hi tj) (Nat.lt_succ_self j) sj (ino _ ha)
  have s0 : Stable G J := fun a ha c hc => b.sides.stable a (sub ha) c (sub hc)
  have s1 := stable_insert s0 zmiss
  have s2 : Stable G (insert (q n) (insert (q v) J)) :=
    stable_insert s1 (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact d.miss
      exact xmiss a ha)
  have s3 : Stable G (insert (q i) (insert (q n) (insert (q v) J))) :=
    stable_insert s2 (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact d.across h he le_rfl (by omega) ln sl b.last
      rcases mem_insert.mp ha with rfl | ha
      · exact d.across h he hv (by omega) lv sl zS
      exact imiss a ha)
  have ig : q i ∉ insert (q n) (insert (q v) J) := by
    rw [mem_insert,mem_insert]
    exact fun hm => hm.elim (b.path.ne (by omega) le_rfl (by omega))
      (fun hh => hh.elim (b.path.ne (by omega) hv (by omega)) ip)
  have xg : q n ∉ insert (q v) J := fun hm => (mem_insert.mp hm).elim d.diff xn
  have bound := b.bound _ (insert_subset (d.end_info h he).2.1
    (insert_subset (d.end_info h d.left).2.1 (insert_subset zY (sub.trans b.sides.inner)))) s3
  rw [card_insert_of_notMem ig,card_insert_of_notMem xg,card_insert_of_notMem zn,size] at bound
  omega

theorem fill (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (ht : t ≤ n) (hs : q t ∈ S) (off : ∀ j, j < t → q j ∉ S)
    (hi : i < t) (he : q i ∈ ends G p n) (hj : j ≤ i) : q j ∈ ends G p n := by
  induction hj using Nat.decreasingInduction with
  | self => exact he
  | of_succ j hj ih =>
    exact h.prev_mem (by omega : j+1 ≤ n)
      (d.star h hx ht hs off (by omega) (by omega) ih)

end Wow199.Alpha.Quiet

end

/- AlphaMove -/
section
/- A movable initial segment reaches all separators except possibly the closest.
   An interior run visited by the large component can thus be exposed
   from both ends while the exceptional endpoint stays fixed. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha
section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {w x z : V} {p q : ℕ → V} {n k i j t l : ℕ} {R S Y T : Finset V}

namespace Quiet

/-- At least the initial vertex can be exposed while fixing its strict
    suffix. Maximize the index with this property. Since the available
    endpoints see the first vertex, the smaller indices can be exposed
    as well, fixing the same suffix. -/
theorem mobile (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (ht : t ≤ n) (st : q t ∈ S) (off : ∀ j, j < t → q j ∉ S) :
    ∃ m, m < t ∧
      (∀ i, i ≤ m → ∃ r, Reach G p n r ∧ r 0 = q i ∧ ∀ j, m < j → r j = q j) ∧
      (∀ i, i ≤ m → ∀ j, m+1 < j → j ≤ t → ¬G.Adj (q i) (q j)) := by
  classical
  let can := fun i => ∃ r, Reach G p n r ∧ r 0 = q i ∧ ∀ j, i < j → r j = q j
  let L := (range t).filter can
  have tp : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl
    exact (d.board.reach h).first st)
  have mem : 0 ∈ L := mem_filter.mpr ⟨mem_range.mpr tp,q,h,rfl,fun _ _ => rfl⟩
  obtain ⟨m,hm,hmax⟩ := L.exists_max_image id ⟨0,mem⟩
  obtain ⟨hm,r,hr,er,fix⟩ := mem_filter.mp hm
  have mt := mem_range.mp hm
  have endm : q m ∈ ends G p n := er ▸ hr.first
  have expose : ∀ i, i ≤ m →
      ∃ r, Reach G p n r ∧ r 0 = q i ∧ ∀ j, m < j → r j = q j := by
    intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · exact ⟨r,hr,er,fix⟩
    have en : q (i+1) ∈ ends G p n := d.fill h hx ht st off mt endm lt
    have e := d.star h hx ht st off (by omega) (by omega) en
    refine ⟨_,h.rotate (by omega) e,by simp [turn],?_⟩
    intro j hj
    rw [turn,ite_eq_right (by omega)]
  refine ⟨m,mt,expose,?_⟩
  intro i hi j hj jt e
  obtain ⟨s,hs,es,f⟩ := expose i hi
  have ej : G.Adj (s 0) (s j) := by rwa [es,f j (by omega)]
  have can' : can (j-1) := by
    refine ⟨_,hs.rotate (jt.trans ht) ej,?_,?_⟩
    · rw [turn,ite_eq_left (by omega),Nat.sub_zero,f _ (by omega)]
    intro u hu
    rw [turn,ite_eq_right (by omega),f _ (by omega)]
  have : j-1 ≤ m := hmax _ (mem_filter.mpr ⟨mem_range.mpr (by omega),can'⟩)
  omega

/-- The strict suffix after the first run is left untouched until
    the pivot. Failure to reach a later separator would give a cut
    of size at most k-1, even after charging the next vertex of the initial segment. -/
theorem move (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hs : CutBound G k) (htj : t < j) (hj : j ≤ n) (st : q t ∈ S) (sj : q j ∈ S) :
    ∃ r, Reach G p n r ∧ (∀ u, t ≤ u → r u = q u) ∧ G.Adj (r 0) (r j) := by
  have b := d.board.reach h
  have hex : ∃ i, q i ∈ S := ⟨t,st⟩
  let l := Nat.find hex
  have sl : q l ∈ S := Nat.find_spec hex
  have lt : l ≤ t := Nat.find_min' hex st
  have ln : l ≤ n := by omega
  obtain ⟨m,ml,expose,stop⟩ := d.mobile h hx ln sl (fun _ u => Nat.find_min hex u)
  by_contra no
  have avoid : ∀ i, i ≤ m → ¬ G.Adj (q i) (q j) := by
    intro i hi e
    obtain ⟨r,hr,er,fix⟩ := expose i hi
    exact no ⟨r,hr,fun u hu => fix u (by omega),by rwa [er,fix _ (by omega)]⟩
  let W := (range (m+1)).image q
  let C := insert (q (m+1)) ((S.erase (q l)).erase (q j))
  have into : ∀ u ∈ (S.erase (q l)).erase (q j), u ∈ S :=
    fun _ hu => (mem_erase.mp (mem_erase.mp hu).2).2
  have j' : q j ∈ S.erase (q l) := mem_erase.mpr
    ⟨b.path.ne hj ln (by omega),sj⟩
  have small : C.card < k := by
    have := card_insert_le (q (m+1)) ((S.erase (q l)).erase (q j))
    rw [card_erase_of_mem j',card_erase_of_mem sl,b.size] at this
    have := b.four
    unfold C
    omega
  apply small.not_ge
  apply hs
  obtain ⟨a,ha⟩ := b.sides.exterior
  have aoff := b.missed a ha
  have first : q 0 ∈ W := mem_image_of_mem _ (mem_range.mpr (by omega))
  have aW : a ∉ W := by
    intro ha'
    obtain ⟨i,hi,eq⟩ := mem_image.mp ha'
    have := mem_range.mp hi
    exact aoff ⟨i,by omega,eq⟩
  have firstC : q 0 ∉ C := by
    intro h'
    rcases mem_insert.mp h' with eq | h'
    · exact b.path.ne (Nat.zero_le _) (by omega) (by omega) eq
    exact b.first (into _ h')
  have aC : a ∉ C := by
    intro h'
    rcases mem_insert.mp h' with eq | h'
    · exact aoff ⟨m+1,by omega,eq.symm⟩
    exact aoff (b.onPath _ (into _ h'))
  refine closed_cut first aW firstC aC ?_
  intro u hu v e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have im : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨r,hr,er,_⟩ := expose i im
  have en : q i ∈ ends G p n := er ▸ hr.first
  have on : On q n v := h.same.mpr (hr.same.mp ((d.board.reach hr).path.head_on
    (show G.Adj (r 0) v by rwa [er])))
  obtain ⟨u,un,rfl⟩ := on
  by_cases um : u ≤ m
  · exact .inl (mem_image_of_mem _ (mem_range.mpr (by omega)))
  by_cases eq : u = m+1
  · subst u
    exact .inr (mem_insert_self ..)
  have lu : l < u := lt_of_not_ge (fun le => stop _ im _ (by omega) le e)
  have su : q u ∈ S := by_contra (fun o => d.across h en un (by omega) lu sl o e)
  have ne : q u ≠ q j := by
    intro ee
    rw [ee] at e
    exact avoid _ im e
  exact .inr (mem_insert_of_mem (mem_erase.mpr
    ⟨ne,mem_erase.mpr ⟨b.path.ne un ln (by omega),su⟩⟩))

theorem pivot (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hs : CutBound G k) (htj : t < j) (hj : j ≤ n) (st : q t ∈ S) (sj : q j ∈ S) :
    ∃ r, Reach G p n r ∧ r n = x ∧ ∀ u, t ≤ u → u < j → r (j-1-u) = q u := by
  obtain ⟨s,hs',fix,e⟩ := d.move h hx hs htj hj st sj
  refine ⟨_,hs'.rotate hj e,?_,?_⟩
  · rw [turn,ite_eq_right (by omega),fix _ (by omega),hx]
  intro u hu uj
  rw [turn,ite_eq_left (by omega),show j-1-(j-1-u) = u by omega,fix _ hu]

/-- An internal run with a further separator on its right is entirely
    made of reachable endpoints. The pivot at j exposes its last
    vertex. Pivoting instead at l and then at the copy of i exposes
    its first vertex. -/
theorem interior (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hs : CutBound G k) (ij : i < j) (jl : j < l) (ln : l ≤ n)
    (si : q i ∈ S) (sj : q j ∈ S) (sl : q l ∈ S)
    (off : ∀ a, i < a → a < j → q a ∉ S) :
    ∀ a, i < a → a < j → q a ∈ ends G p n := by
  have b := d.board.reach h
  have gap := (b.pair ij (by omega) si sj).1
  obtain ⟨r,hr,xr,fr⟩ := d.pivot h hx hs (ij.trans jl) ln si sl
  have srj : r (l-1-j) ∈ S := by rwa [fr j ij.le jl]
  have sri : r (l-1-i) ∈ S := by rwa [fr i le_rfl (ij.trans jl)]
  obtain ⟨u,hu,_,fu⟩ := d.pivot hr xr hs (by omega) (by omega) srj sri
  have en : q (i+1) ∈ ends G p n := by
    have eq := fu (l-1-(i+1)) (by omega) (by omega)
    rw [show l-1-i-1-(l-1-(i+1)) = 0 by omega,fr (i+1) (by omega) (by omega)] at eq
    exact eq ▸ hu.first
  obtain ⟨s,hs',xs,fs⟩ := d.pivot h hx hs ij (by omega) si sj
  have ss : s (j-1-i) ∈ S := by rwa [fs i le_rfl ij]
  have pre : ∀ a, a < j-1-i → s a ∉ S := by
    intro a ha
    have eq := fs (j-1-a) (by omega) (by omega)
    rw [show j-1-(j-1-a) = a by omega] at eq
    rw [eq]
    exact off _ (by omega) (by omega)
  have end' : s (j-1-(i+1)) ∈ ends G p n := by rwa [fs (i+1) (by omega) (by omega)]
  intro a ia aj
  rw [← fs a ia.le aj]
  exact d.fill hs' xs (by omega) ss pre (by omega) end' (by omega)

end Quiet

omit [Fintype V] in
/-- At most one entry is at position zero. Take the first and last
    entries after separators, and use the remaining entry to guarantee
    an intervening separator. -/
private theorem three_visits (many : 4 ≤ (Plus q n S ∩ T).card) :
    ∃ i j l, i < j ∧ j < l ∧ l < n ∧ q i ∈ S ∧ q j ∈ S ∧ q l ∈ S ∧
      (∀ a, i < a → a < j → q a ∉ S) ∧ q (i+1) ∈ T ∧ q (l+1) ∈ T := by
  let L := (range n).filter (fun a => q a ∈ S ∧ q (a+1) ∈ T)
  have more (a b : ℕ) : ∃ r ∈ L, r ≠ a ∧ r ≠ b := by
    by_contra no
    have sub : Plus q n S ∩ T ⊆ {q 0,q (a+1),q (b+1)} := by
      intro v hv
      obtain ⟨hv,hT⟩ := mem_inter.mp hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_insert_self ..
      obtain ⟨r,hr,sr,rfl⟩ := ahead.mp hv
      have mr : r ∈ L := mem_filter.mpr ⟨mem_range.mpr hr,sr,hT⟩
      by_cases ea : r = a
      · subst r
        exact mem_insert_of_mem (mem_insert_self ..)
      have eb : r = b := by_contra fun e => no ⟨r,mr,ea,e⟩
      subst r
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have small := ((card_le_card sub).trans (card_insert_le ..)).trans
      (Nat.succ_le_succ (card_insert_le ..))
    rw [card_singleton] at small
    omega
  obtain ⟨r,hr,_⟩ := more 0 0
  obtain ⟨i,hi,hmin⟩ := L.exists_min_image id ⟨r,hr⟩
  obtain ⟨l,hl,hmax⟩ := L.exists_max_image id ⟨r,hr⟩
  obtain ⟨a,ha,ne,ne'⟩ := more i l
  have ia := lt_of_le_of_ne (show i ≤ a from hmin a ha) ne.symm
  have al := lt_of_le_of_ne (show a ≤ l from hmax a ha) ne'
  obtain ⟨_,si,ui⟩ := mem_filter.mp hi
  obtain ⟨hl,sl,ul⟩ := mem_filter.mp hl
  have hex : ∃ j, i < j ∧ q j ∈ S := ⟨a,ia,(mem_filter.mp ha).2.1⟩
  obtain ⟨ij,sj⟩ := Nat.find_spec hex
  have ja := Nat.find_min' hex (show i < a ∧ q a ∈ S from ⟨ia,(mem_filter.mp ha).2.1⟩)
  refine ⟨i,Nat.find hex,l,ij,lt_of_le_of_lt ja al,mem_range.mp hl,si,sj,sl,?_,ui,ul⟩
  exact fun u iu uj su => Nat.find_min hex uj ⟨iu,su⟩

/-- Each vertex of the chosen run is an endpoint, so the run is closed
    in Y. Connectivity cannot take it to the later visit of the same
    component. -/
theorem Quiet.few (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hs : CutBound G k) (part : Piece G Y T) :
    (Plus q n S ∩ T).card < 4 := by
  by_contra! many
  obtain ⟨i,j,l,ij,jl,ln,si,sj,sl,off,ui,ul⟩ := three_visits many
  have b := d.board.reach h
  have en := d.interior h hx hs ij jl ln.le si sj sl off
  have gap := (b.pair ij (by omega) si sj).1
  let B := fun v : V => ∃ a, i < a ∧ a < j ∧ q a = v
  have step : ∀ v u : (T : Set V), (G.induce (T : Set V)).Adj v u →
      B v.val → B u.val := by
    intro v u e hv
    obtain ⟨a,ia,aj,eq⟩ := hv
    have out : u.val ∉ S := Finset.disjoint_left.mp b.sides.left (part.sub u.property)
    have edge : G.Adj (q a) u.val := by rw [eq]; exact e
    obtain ⟨⟨c,cn,ec⟩,f⟩ := d.follows h (en _ ia aj) out edge
      (before_band b.path.toLine (by omega) sj)
    have cj : c < j := (before_at b.path.toLine (by omega) cn).mp
      (ec.symm ▸ f.mp ⟨a,aj,rfl⟩)
    have ni : c ≠ i := by rintro rfl; exact out (ec ▸ si)
    have ic : i < c := by
      by_contra! le
      have el : G.Adj (q a) (q c) := by rwa [ec]
      exact d.back h (en _ ia aj) (by omega) (lt_of_le_of_ne le ni) ia si
        (fun sc => out (ec ▸ sc)) el
    exact ⟨c,ic,cj,ec⟩
  obtain ⟨a,_,aj,eq⟩ := WowRadius84.spread part.connected
    (fun u : (T : Set V) => B u.val) step ⟨q (i+1),ui⟩
    ⟨i+1,by omega,by omega,rfl⟩ ⟨q (l+1),ul⟩
  have := b.path.inj (by omega) ln (show q a = q (l+1) from eq)
  omega

end

/-- If the reachable endpoints contain an induced three-vertex path,
    some ordering has a cross edge. -/
theorem Board.find_cross {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V} {p : ℕ → V} {n k : ℕ} {R S Y : Finset V}
    (d : Board G w p n k R S Y)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k)
    (h3 : HasThree G (ends G p n)) :
    ∃ q, Board G w q n k R S Y ∧ Crossing G q n S := by
  by_contra no
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,diff,miss⟩ := h3
  have quiet : Quiet G w p n k R S Y x z :=
    ⟨d,fun q h e => no ⟨q,d.reach h,e⟩,hx,hz,diff,miss,y,hy,xy,yz⟩
  obtain ⟨r,hr,er⟩ := mem_ends.mp hx
  have h := hr.flip
  have last : rev r n n = x := by simpa [rev] using er
  have b := d.reach h
  obtain ⟨u,H,c⟩ := b.configuration hs ht
  have hn := (Sealed.ofLong b.path).pos hc (c.missed u c.outside)
  obtain ⟨T,t⟩ := c.joint b.path hn b.four hs ht
  exact (quiet.few h last hs t.part).not_ge t.four

end Wow199.Alpha

end
