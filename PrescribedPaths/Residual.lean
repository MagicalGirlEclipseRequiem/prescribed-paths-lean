import PrescribedPaths.Reduction

/- Cluster -/
section
/- A labelling of X gives a partition into mutually nonadjacent cliques.
   No assumption is imposed on vertices outside X. -/
open SimpleGraph Finset Wow190

namespace Wow199

def Classes {V I : Type} (G : SimpleGraph V) (X : Finset V) (f : V → I) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (f x = f y ↔ x = y ∨ G.Adj x y)

def Part {V I : Type} (X : Finset V) (f : V → I) (c : I) (v : V) : Prop :=
  v ∈ X ∧ f v = c

def Run {V I : Type} (X : Finset V) (f : V → I) (c : I) (q : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j m, i ≤ j → j ≤ m → m ≤ n →
    Part X f c (q i) → Part X f c (q m) → Part X f c (q j)

def Runs {V I : Type} (G : SimpleGraph V) [Fintype V] (p : ℕ → V) (n : ℕ)
    (f : V → I) : Prop :=
  ∀ q, Reach G p n q → ∀ c, Run (ends G p n) f c q n

def labels {V I : Type} [DecidableEq I] (X : Finset V) (f : V → I) : Finset I :=
  X.image f

def marks {V I : Type} [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (X : Finset V) (f : V → I) (b : ℕ × ℕ) : Finset I :=
  (contacts G p X b).image f

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j : ℕ} {p q : ℕ → V}
  {f : V → I} {c : I} {X : Finset V} {x y w u : V} {b : ℕ × ℕ}

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.equal (h : Classes G X f) (hx : x ∈ X) (hy : y ∈ X)
    (e : G.Adj x y) : f x = f y :=
  (h x hx y hy).mpr (.inr e)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.edge (h : Classes G X f) (hx : Part X f c x) (hy : Part X f c y)
    (hne : x ≠ y) : G.Adj x y :=
  ((h x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)).resolve_left hne

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.across (h : Classes G X f) (hx : Part X f c x) (hy : y ∈ X)
    (e : G.Adj x y) : Part X f c y :=
  ⟨hy, (h.equal hx.1 hy e).symm.trans hx.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_labels : c ∈ labels X f ↔ ∃ x, Part X f c x := by
  unfold labels Part
  exact mem_image

omit [DecidableEq V] [Fintype V] in
theorem mem_marks : c ∈ marks G p X f b ↔
    ∃ x, Part X f c x ∧ (G.Adj x (p b.1) ∨ G.Adj x (p b.2)) := by
  unfold marks
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x, ⟨(mem_contacts.mp hx).1,he⟩, (mem_contacts.mp hx).2⟩
  · rintro ⟨x,⟨hx,he⟩,e⟩
    exact ⟨x, mem_contacts.mpr ⟨hx,e⟩, he⟩

omit [DecidableEq V] [Fintype V] in
theorem marks_sub : marks G p X f b ⊆ labels X f :=
  image_subset_image contacts_sub

end Wow199

end

/- Runs -/
section
open Finset SimpleGraph Wow190

namespace Wow199

variable {V I : Type} {X : Finset V} {G : SimpleGraph V}
  {p q : ℕ → V} {n t : ℕ} {f : V → I} {c : I}

private theorem run_flip_iff :
    Run X f c (rev q n) n ↔ Run X f c q n := by
  constructor
  · intro hr i j m hij hjm hmn hi hm
    have hin : i ≤ n := by omega
    have hjn : j ≤ n := by omega
    have hh := hr (n - m) (n - j) (n - i) (by omega) (by omega) (by omega)
      (by simpa only [rev, Nat.sub_sub_self hmn] using hm)
      (by simpa only [rev, Nat.sub_sub_self hin] using hi)
    simpa only [rev, Nat.sub_sub_self hjn] using hh
  · intro hr i j m hij hjm hmn hi hm
    exact hr (n - m) (n - j) (n - i) (by omega) (by omega) (by omega) hm hi

/-- An absent pivot separates the reversed part from the unchanged part. -/
private theorem run_turn_out (ht : t ≤ n) (hout : ¬ Part X f c (q t))
    (hr : Run X f c q n) : Run X f c (turn q t) n := by
  intro i j m hij hjm hmn hi hm
  by_cases hmt : m < t
  · rw [turn, ite_eq_left hmt] at hm
    rw [turn, ite_eq_left (by omega)] at hi
    rw [turn, ite_eq_left (by omega)]
    exact hr (t - 1 - m) (t - 1 - j) (t - 1 - i) (by omega) (by omega) (by omega) hm hi
  rw [turn, ite_eq_right hmt] at hm
  by_cases hit : i < t
  · rw [turn, ite_eq_left hit] at hi
    exact (hout (hr (t - 1 - i) t m (by omega) (by omega) hmn hi hm)).elim
  rw [turn, ite_eq_right hit] at hi
  rw [turn, ite_eq_right (by omega)]
  exact hr i j m hij hjm hmn hi hm

private theorem turn_twice : turn (turn q t) t = q := by
  funext j
  by_cases hj : j < t
  · simp only [turn, ite_eq_left hj, ite_eq_left (show t - 1 - j < t by omega),
      show t - 1 - (t - 1 - j) = j by omega]
  · simp only [turn, ite_eq_right hj]

variable [Fintype V]

/-- When the first vertex belongs to the class, each later member has its
predecessor in the same class, by a rotation at that later member. -/
private theorem run_at_first (hf : Classes G (ends G p n) f) (hp : Line G p n)
    (hq : Reach G p n q) (h0 : Part (ends G p n) f c (q 0)) :
    Run (ends G p n) f c q n := by
  intro i j m _ hjm hmn _ hm
  have hl := hq.line hp
  induction m, hjm using Nat.le_induction with
  | base => exact hm
  | succ m _ ih =>
    have e := hf.edge h0 hm (line_ne hl (Nat.zero_le n) hmn (Nat.succ_ne_zero m).symm)
    have prev : q m ∈ ends G p n := hq.prev_mem hmn e
    exact ih (by omega) (hf.across hm prev (hl.adj m hmn).symm)

/-- Reversal and each legal turn preserve the run predicate in both directions.
If the pivot belongs to the class, both paths start in the class. -/
private theorem run_base_iff (hf : Classes G (ends G p n) f) (hp : Line G p n)
    (hq : Reach G p n q) :
    Run (ends G p n) f c q n ↔ Run (ends G p n) f c p n := by
  induction hq with
  | base => exact Iff.rfl
  | flip _ ih => exact run_flip_iff.trans ih
  | @rotate q h t ht e ih =>
    refine Iff.trans ?_ ih
    by_cases hc : Part (ends G p n) f c (q t)
    · have h0 := hf.across hc h.first e.symm
      have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
      have he : G.Adj (q t) (q (t - 1)) := by
        have a := (h.line hp).adj (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega] at a
        exact a.symm
      have h1 : Part (ends G p n) f c (turn q t 0) := by
        simpa only [turn, ite_eq_left ht0, Nat.sub_zero] using hf.across hc (h.prev_mem ht e) he
      exact iff_of_true (run_at_first hf hp (h.rotate ht e) h1) (run_at_first hf hp h h0)
    · have ho : ¬ Part (ends G p n) f c (turn q t t) := by simpa [turn] using hc
      refine ⟨fun hr => ?_, run_turn_out ht hc⟩
      simpa only [turn_twice] using run_turn_out ht ho hr

/-- Every endpoint clique occupies a single consecutive run in every
reachable ordering. -/
theorem Classes.runs {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {f : V → I}
    (hf : Classes G (ends G p n) f) (hp : Wow190.Line G p n) : Runs G p n f := by
  intro q hq c i j m hij hjm hmn hi hm
  obtain ⟨r, hr, he⟩ := mem_ends.mp hi.1
  have hs : Part (ends G p n) f c (r 0) := he.symm ▸ hi
  have hb := (run_base_iff hf hp hr).mp (run_at_first hf hp hr hs)
  exact (run_base_iff hf hp hq).mpr hb i j m hij hjm hmn hi hm

end Wow199

end

/- Moving -/
section
open SimpleGraph Finset Wow190

namespace Wow199

section
variable {V : Type} {p q r : ℕ → V} {n i s t m : ℕ} {b : ℕ × ℕ} {X : Finset V}

theorem GapView.flipped (hv : GapView p q n X b s t) (ht : t ≤ m) (hm : m ≤ n)
    (hr : ∀ j, j ≤ m → r j = q (m - j)) : GapView p r n X b (m - t) (m - s) := by
  have hs := hv.ord
  have hl := hv.len
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i (by omega)]
    exact hv.off _ (by omega) (by omega)
  rcases hv.order with h | h
  · right
    intro i hi hi'
    rw [hr i (by omega), h _ (by omega) (by omega)]
    congr 1
    omega
  left
  intro i hi hi'
  rw [hr i (by omega), h _ (by omega) (by omega)]
  congr 1
  omega

end

variable {V : Type} {G : SimpleGraph V} {p q r : ℕ → V} {n : ℕ}

inductive LeftReach (G : SimpleGraph V) (q : ℕ → V) (n : ℕ) : (ℕ → V) → Prop
  | base : LeftReach G q n q
  | rotate {r : ℕ → V} (h : LeftReach G q n r) {i : ℕ}
      (hi : i ≤ n) (e : G.Adj (r 0) (r i)) : LeftReach G q n (turn r i)

noncomputable def moving [Fintype V] (G : SimpleGraph V) (q : ℕ → V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ r, LeftReach G q n r ∧ r 0 = v)

theorem mem_moving [Fintype V] {v : V} :
    v ∈ moving G q n ↔ ∃ r, LeftReach G q n r ∧ r 0 = v := by
  classical
  simp [moving]

theorem LeftReach.first [Fintype V] (h : LeftReach G q n r) : r 0 ∈ moving G q n :=
  mem_moving.mpr ⟨r,h,rfl⟩

theorem LeftReach.reach (h : LeftReach G q n r) (hq : Reach G p n q) : Reach G p n r := by
  induction h with
  | base => exact hq
  | rotate _ h e ih => exact ih.rotate h e

theorem LeftReach.last (h : LeftReach G q n r) : r n = q n := by
  induction h with
  | base => rfl
  | rotate _ h e ih => rwa [turn,ite_eq_right (Nat.not_lt.mpr h)]

theorem moving_sub [Fintype V] (hq : Reach G p n q) : moving G q n ⊆ ends G p n := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := mem_moving.mp hv
  exact (hr.reach hq).first

end Wow199

end

/- LabelCount -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {f : V → I}

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Runs.distinct_before (hr : Runs G p n f) {q : ℕ → V} (hq : Reach G p n q)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) (hi : q i ∈ ends G p n)
    (hj' : q j ∈ ends G p n) (ho : q (i+1) ∉ ends G p n) : f (q i) ≠ f (q j) := by
  intro heq
  exact ho (hr q hq (f (q i)) i (i+1) j (Nat.le_succ i) hij hj
    ⟨hi, rfl⟩ ⟨hj', heq.symm⟩).1

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Runs.distinct_after (hr : Runs G p n f) {q : ℕ → V} (hq : Reach G p n q)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) (hi : q i ∈ ends G p n)
    (hj' : q j ∈ ends G p n) (ho : q (j-1) ∉ ends G p n) : f (q i) ≠ f (q j) := by
  intro heq
  exact ho (hr q hq (f (q i)) i (j-1) j (Nat.le_sub_one_of_lt hij) (Nat.sub_le j 1) hj
    ⟨hi, rfl⟩ ⟨hj', heq.symm⟩).1

omit [DecidableRel G.Adj] in
/-- Each label other than the last has exactly one gap immediately after its run. -/
theorem label_gap_size (hf : Classes G (ends G p n) f) (hr : Runs G p n f)
    (hp : Line G p n) :
    (labels (ends G p n) f).card = (gaps p n (ends G p n)).card + 1 := by
  have hbase : Reach G p n p := .base
  have hlast : f (p n) ∈ labels (ends G p n) f := mem_labels.mpr ⟨p n, hbase.last, rfl⟩
  have hsep {b : ℕ × ℕ} (h : Gap p n (ends G p n) b) {j : ℕ}
      (hlt : b.1 - 1 < j) (hle : j ≤ n) (hj : p j ∈ ends G p n) :
      f (p (b.1 - 1)) ≠ f (p j) := by
    apply hr.distinct_before hbase hlt hle h.prev hj
    rw [Nat.sub_add_cancel h.pos]
    exact h.off _ le_rfl h.ord
  have he : (gaps p n (ends G p n)).card =
      ((labels (ends G p n) f).erase (f (p n))).card := by
    refine card_bij (fun b _ => f (p (b.1 - 1))) ?_ ?_ ?_
    · intro b hb
      have h := mem_gaps.mp hb
      have hl := lt_of_le_of_lt h.ord h.lt
      exact mem_erase.mpr ⟨hsep h (by omega) le_rfl hbase.last,
        mem_labels.mpr ⟨_, h.prev, rfl⟩⟩
    · intro b hb c hc heq
      have u := mem_gaps.mp hb
      have v := mem_gaps.mp hc
      have eb := lt_of_le_of_lt u.ord u.lt
      have ec := lt_of_le_of_lt v.ord v.lt
      have pb := u.pos
      have pc := v.pos
      rcases lt_trichotomy b.1 c.1 with h | h | h
      · exact (hsep u (j := c.1 - 1) (by omega) (by omega) v.prev heq).elim
      · exact u.eq_of_meet v le_rfl u.ord h.ge (h.le.trans v.ord)
      · exact (hsep v (j := b.1 - 1) (by omega) (by omega) u.prev heq.symm).elim
    · intro c hc
      obtain ⟨hne, hmem⟩ := mem_erase.mp hc
      obtain ⟨x, hx, hxc⟩ := mem_labels.mp hmem
      obtain ⟨i, hi, rfl⟩ := end_on hx
      let T := (range (n+1)).filter fun j => p j ∈ ends G p n ∧ f (p j) = c
      obtain ⟨j, hj, hmax⟩ := T.exists_max_image id
        ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hx, hxc⟩⟩
      obtain ⟨hjn, hX, hlabel⟩ := mem_filter.mp hj
      have hjlt : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hjn))
        (fun h => hne (hlabel.symm.trans (congrArg (fun z => f (p z)) h)))
      have ho : p (j+1) ∉ ends G p n := by
        intro hw
        have hnew := hf.across (c := c) ⟨hX, hlabel⟩ hw (hp.adj j hjlt)
        have : j+1 ≤ j := hmax (j+1) (mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hjlt), hnew.1, hnew.2⟩)
        omega
      obtain ⟨b, hb, hl, hu⟩ := index_gap hbase.first hbase.last hjlt ho
      have heq : b.1 = j+1 := by
        by_contra h
        exact (mem_gaps.mp hb).off j (by omega) (by omega) hX
      refine ⟨b, hb, ?_⟩
      rw [show b.1 - 1 = j by omega]
      exact hlabel
  rw [he, card_erase_add_one hlast]

end Wow199

end

/- Pivot -/
section
/- Active pivots for an endpoint clique.  At most its final vertex can
   fail to be exposed while the rest of the path is held fixed. -/
open SimpleGraph Finset Wow190

namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j : ℕ} {p q : ℕ → V}
  {f : V → I} {u x y : V}

structure HeadRun (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I)
    (j : ℕ) : Prop where
  lt : j < n
  cover : ∀ i, i ≤ n → (Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j)
  off : q (j+1) ∉ ends G p n

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem first_run (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hq : Reach G p n q) :
    ∃ j, HeadRun G p q n f j := by
  classical
  have hfirst : Part (ends G p n) f (f (q 0)) (q 0) := ⟨hq.first,rfl⟩
  let S := (range (n+1)).filter (fun i => Part (ends G p n) f (f (q 0)) (q i))
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hfirst⟩⟩
  obtain ⟨hjn,hpart⟩ := mem_filter.mp hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hjn)
  have hlt : j < n := by
    apply lt_of_le_of_ne hle
    rintro rfl
    exact hq.separate hc hp ho (hf.edge hfirst hpart
      (line_ne (hq.line hp.toLine) (Nat.zero_le _) le_rfl (hp.pos hc ho).ne))
  have cover : ∀ i, i ≤ n → (Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j) := by
    intro i hi
    exact ⟨fun h => hmax i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩),
      fun h => hr q hq _ 0 i j (Nat.zero_le _) h hle hfirst hpart⟩
  refine ⟨j,hlt,cover,fun h => ?_⟩
  have := (cover _ hlt).mp (hf.across hpart h ((hq.line hp.toLine).adj _ hlt))
  omega

/-- Index i is the first vertex of a gap touched by the initial clique.
    The label to its left can be reached while the right end stays fixed. -/
structure Pivot (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I) (i : ℕ) : Prop where
  pos : 0 < i
  le : i ≤ n
  off : q i ∉ ends G p n
  left : q (i-1) ∈ ends G p n
  active : f (q (i-1)) ∈ labels (moving G q n) f
  hit : ∃ x, Part (ends G p n) f (f (q 0)) x ∧ G.Adj x (q i)

noncomputable def pivots (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I) :
    Finset ℕ := by
  classical
  exact (range (n+1)).filter (Pivot G p q n f)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_pivots : i ∈ pivots G p q n f ↔ Pivot G p q n f i := by
  classical
  rw [pivots,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le h.le),h⟩⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem HeadRun.near (h : HeadRun G p q n f j)
    (hp : Line G p n) (hq : Reach G p n q) :
    Pivot G p q n f (j+1) := by
  have hj := (h.cover j h.lt.le).mpr le_rfl
  have hm : q 0 ∈ moving G q n := LeftReach.first .base
  exact ⟨by omega,h.lt,h.off,hj.1,
    mem_labels.mpr ⟨q 0,hm,hj.2.symm⟩,q j,hj,(hq.line hp).adj j h.lt⟩

def Expose (G : SimpleGraph V) (q : ℕ → V) (n j : ℕ) (x : V) : Prop :=
  ∃ r, LeftReach G q n r ∧ r 0 = x ∧ ∀ t, j < t → r t = q t

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem HeadRun.open_before (h : HeadRun G p q n f j) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (hq : Reach G p n q) (hi : i < j) :
    ∃ r, LeftReach G q n r ∧ r 0 = q i ∧ ∀ t, j ≤ t → r t = q t := by
  have hs : i+1 ≤ n := Nat.le_trans hi h.lt.le
  have e := hf.edge (show Part (ends G p n) f (f (q 0)) (q 0) from ⟨hq.first,rfl⟩)
    ((h.cover _ hs).mpr hi) (line_ne (hq.line hp) (Nat.zero_le n) hs (by omega))
  refine ⟨turn q (i+1), .rotate .base hs e, ?_, ?_⟩
  · simp [turn]
  · intro t ht
    rw [turn,ite_eq_right (by omega)]

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem HeadRun.open_last (h : HeadRun G p q n f j) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (hq : Reach G p n q)
    (hi : i < j) (e : G.Adj (q i) (q (j+1))) : Expose G q n j (q j) := by
  obtain ⟨r,hr,h0,he⟩ := h.open_before hp hf hq hi
  have e' : G.Adj (r 0) (r (j+1)) := by rwa [h0, he _ (by omega)]
  refine ⟨turn r (j+1), .rotate hr h.lt e', ?_, ?_⟩
  · simp only [turn, ite_eq_left (Nat.zero_lt_succ _), Nat.add_sub_cancel, Nat.sub_zero]
    exact he _ le_rfl
  intro t ht
  rw [turn, ite_eq_right (by omega), he _ ht.le]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem HeadRun.pivot (_h : HeadRun G p q n f j) (hq : Reach G p n q)
    (hpart : Part (ends G p n) f (f (q 0)) x) (hx : Expose G q n j x)
    (hi : j+1 < i) (hin : i ≤ n) (ho : q i ∉ ends G p n)
    (e : G.Adj x (q i)) : Pivot G p q n f i := by
  obtain ⟨r,hr,h0,he⟩ := hx
  have e' : G.Adj (r 0) (r i) := by rwa [h0,he _ (by omega)]
  have hm := (hr.rotate hin e').first
  rw [turn, ite_eq_left (by omega), Nat.sub_zero, he _ (by omega)] at hm
  exact ⟨by omega, hin, ho, moving_sub hq hm, mem_labels.mpr ⟨_,hm,rfl⟩,x,hpart,e⟩


omit [DecidableRel G.Adj] in
theorem HeadRun.many_pivots (h : HeadRun G p q n f j) (hp : Sealed G p n)
    (ho : ¬ On p n u) (hf : Classes G (ends G p n) f)
    (hq : Reach G p n q) (hs : CutBound G k) :
    k ≤ (pivots G p q n f).card := by
  classical
  let J := (ends G p n).filter (fun x => f x = f (q 0) ∧ Expose G q n j x)
  let P := pivots G p q n f
  let target := fun i => if i = j+1 ∧ q j ∉ J then q j else q i
  let C := P.image target
  have sub : ∀ v ∈ J, Part (ends G p n) f (f (q 0)) v :=
    fun _ hv => ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  have qmem : q 0 ∈ J := mem_filter.mpr ⟨hq.first,rfl,q,.base,rfl,fun _ _ => rfl⟩
  have early : ∀ i, i < j → q i ∈ J := by
    intro i hi
    have ht := (h.cover i (Nat.le_trans hi.le h.lt.le)).mpr hi.le
    obtain ⟨r,hr,hr0,hr'⟩ := h.open_before hp.toLine hf hq hi
    exact mem_filter.mpr ⟨ht.1,ht.2,r,hr,hr0,fun _ he => hr' _ he.le⟩
  have near : j+1 ∈ P := mem_pivots.mpr (h.near hp.toLine hq)
  have outside : ∀ i ∈ P, target i ∉ J ∧ On p n (target i) := by
    intro i hi
    have g := mem_pivots.mp hi
    unfold target
    split
    next hl => exact ⟨hl.2, hq.same.mp ⟨_,h.lt.le,rfl⟩⟩
    next => exact ⟨fun ht => g.off (sub _ ht).1, hq.same.mp ⟨_,g.le,rfl⟩⟩
  have hu : u ∉ J := fun h' => ho (end_on (sub _ h').1)
  have huc : u ∉ C := by
    intro h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ho (outside i hi).2
  have h0c : q 0 ∉ C := by
    intro heq
    obtain ⟨i,hi,eq⟩ := mem_image.mp heq
    exact (outside i hi).1 (eq.symm ▸ qmem)
  apply le_trans (hs C (closed_cut qmem hu h0c huc ?_)) card_image_le
  intro x hx y e
  have hx' := sub x hx
  have ex := (mem_filter.mp hx).2.2
  have hxy : On p n y := by
    obtain ⟨r,hr,rfl⟩ := mem_ends.mp hx'.1
    exact hr.stays hp e
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr hxy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (early _ hij)
  · by_cases hj : q i ∈ J
    · exact Or.inl hj
    · exact Or.inr (mem_image.mpr ⟨_,near, by simp [target,hj]⟩)
  have hne : q i ∉ ends G p n := fun he =>
    hji.not_ge ((h.cover i hi).mp (hf.across hx' he e))
  by_cases hstep : i = j+1
  · subst i
    have hlast : q j ∈ J := by
      obtain ⟨t,ht,et⟩ := hq.same.mpr (end_on hx'.1)
      have hpart : Part (ends G p n) f (f (q 0)) (q t) := et.symm ▸ hx'
      have htj := (h.cover t ht).mp hpart
      rcases lt_or_eq_of_le htj with hlt | heq
      · have ej : G.Adj (q t) (q (j+1)) := et.symm ▸ e
        have hqj := (h.cover j h.lt.le).mpr le_rfl
        exact mem_filter.mpr ⟨hqj.1,hqj.2,h.open_last hp.toLine hf hq hlt ej⟩
      · exact heq ▸ (et.symm ▸ hx : q t ∈ J)
    exact Or.inr (mem_image.mpr ⟨_,near, by simp [target,hlast]⟩)
  refine Or.inr (mem_image.mpr ⟨i,mem_pivots.mpr (h.pivot hq hx' ex (by omega) hi hne e),?_⟩)
  simp [target,hstep]

end Wow199

end

/- Fan -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j s t : ℕ} {p q : ℕ → V}
  {f : V → I} {u : V} {b : ℕ × ℕ} {c : I}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Pivot.distinct (hi : Pivot G p q n f i) (hj : Pivot G p q n f j)
    (hr : Runs G p n f) (hq : Reach G p n q) (hij : i < j) :
    f (q (i-1)) ≠ f (q (j-1)) := by
  have := hi.pos
  have := hj.le
  exact hr.distinct_before hq (by omega : i-1 < j-1) (by omega) hi.left hj.left
    (by rw [Nat.sub_add_cancel hi.pos]; exact hi.off)

omit [DecidableRel G.Adj] in
theorem moving_many (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hs : CutBound G k)
    (hq : Reach G p n q) : k ≤ (labels (moving G q n) f).card := by
  obtain ⟨j,hj⟩ := first_run hc hp ho hf hr hq
  apply (hj.many_pivots hp ho hf hq hs).trans
  refine card_le_card_of_injOn (fun i => f (q (i-1))) (fun i hi => (mem_pivots.mp hi).active) ?_
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact ((mem_pivots.mp hi).distinct (mem_pivots.mp hj) hr hq h he).elim
  · exact h
  · exact ((mem_pivots.mp hj).distinct (mem_pivots.mp hi) hr hq h he.symm).elim

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Pivot.starts (hi : Pivot G p q n f i)
    (hp : Line G p n) (hq : Reach G p n q)
    (hv : GapView p q n (ends G p n) b s t)
    (h : q i = p b.1 ∨ q i = p b.2) : s = i := by
  have hst := hv.ord
  have htn := hv.le
  have hpos := hi.pos
  have hin := hi.le
  have eq : i = s ∨ i = t := by
    have l := hq.line hp
    rcases hv.endpoints with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases h with h | h
    · exact .inl (l.inj hin (hst.trans htn) (h.trans h1.symm))
    · exact .inr (l.inj hin htn (h.trans h2.symm))
    · exact .inr (l.inj hin htn (h.trans h2.symm))
    · exact .inl (l.inj hin (hst.trans htn) (h.trans h1.symm))
  by_contra hn
  exact hv.off (i-1) (by omega) (by omega) hi.left

theorem label_degree (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hs : CutBound G k)
    (hc' : c ∈ labels (ends G p n) f) :
    k ≤ ((gaps p n (ends G p n)).filter
      (fun b => c ∈ marks G p (ends G p n) f b)).card := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp hc'
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  obtain ⟨j,hj⟩ := first_run hc hp ho hf hr hq
  apply (hj.many_pivots hp ho hf hq hs).trans
  have findView : ∀ b ∈ gaps p n (ends G p n),
      ∃ s t, GapView p q n (ends G p n) b s t :=
    fun b hb => (mem_gaps.mp hb).orientation hq
  choose! first last hview using findView
  apply card_le_card_of_surjOn first
  intro i hi
  have hpiv := mem_pivots.mp hi
  obtain ⟨x, hx, e⟩ := hpiv.hit
  obtain ⟨b,hb,hbi⟩ := at_port hp hx.1 e hpiv.off
  have h := mem_portals.mp hbi
  refine ⟨b, mem_filter.mpr ⟨hb, mem_marks.mpr ⟨x, hx,?_⟩⟩,
    hpiv.starts hp.toLine hq (hview b hb) h⟩
  rcases h with he | he
  · exact Or.inl (he ▸ e)
  · exact Or.inr (he ▸ e)

end Wow199

end

/- LabelOrientation -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V}
  {p q r : ℕ → V} {n s t : ℕ} {b : ℕ × ℕ}

/-- When the fixed last vertex sees the far end of a nonsingleton gap,
every rotation from the left leaves the whole gap and its suffix in place. -/
theorem LeftReach.fixed_suffix (hl : LeftReach G q n r) (hq : Reach G p n q)
    (hv : GapView p q n (ends G p n) b s t) (hst : s < t) (e : G.Adj (q n) (q t)) :
    ∀ j, s ≤ j → r j = q j := by
  induction hl with
  | base => exact fun _ _ => rfl
  | @rotate r h i hi ei ih =>
    have hr := h.reach hq
    have hoff : ∀ j, s ≤ j → j ≤ t → r j ∉ ends G p n := by
      intro j hj hj'
      rw [ih _ hj]
      exact hv.off j hj hj'
    have et : G.Adj (r n) (r t) := by rwa [h.last, ih t hst.le]
    have hit : i ≤ t :=
      hr.pivot_le (by omega) et (hoff _ (by omega) (by omega)) hi ei
    have his : i ≤ s := by
      by_contra! hsi
      exact hoff _ (by omega) (by omega) (hr.prev_mem hi ei)
    intro j hj
    rw [turn, ite_eq_right (by omega), ih _ hj]

/-- A contact of the fixed last vertex can only be the far end of the gap. -/
theorem GapView.last_sees (hv : GapView p q n (ends G p n) b s t) (hq : Reach G p n q)
    (e : G.Adj (q n) (p b.1) ∨ G.Adj (q n) (p b.2)) : G.Adj (q n) (q t) := by
  have h : ∀ i, b.1 ≤ i → i ≤ b.2 → G.Adj (q n) (p i) → G.Adj (q n) (q t) := by
    intro i hi hi' ei
    obtain ⟨j, hj, hj', he⟩ := hv.covers hi hi'
    rw [← he] at ei
    have hjt : j = t := by
      by_contra hne
      exact hv.off (j + 1) (by omega) (by omega) (hq.next_mem (hj'.trans hv.le) ei)
    exact hjt ▸ ei
  have hord : b.1 ≤ b.2 := by
    have := hv.ord
    have := hv.len
    omega
  exact e.elim (h _ le_rfl hord) (h _ hord le_rfl)

/-- Every possible first vertex of a left rotation sequence lies strictly
before a nonsingleton gap touched by the fixed last vertex. -/
theorem GapView.moving_before (hv : GapView p q n (ends G p n) b s t)
    (hq : Reach G p n q) (hp : Line G p n) (hst : s < t)
    (e : G.Adj (q n) (p b.1) ∨ G.Adj (q n) (p b.2)) (hx : x ∈ moving G q n) :
    ∃ j, j < s ∧ q j = x := by
  obtain ⟨r, hl, rfl⟩ := mem_moving.mp hx
  have hr := hl.reach hq
  obtain ⟨j, hj, he⟩ := hq.same.mpr (end_on hr.first)
  refine ⟨j, ?_, he⟩
  by_contra! hsj
  have hfix := hl.fixed_suffix hq hv hst (hv.last_sees hq e) j hsj
  have hj0 := (hr.line hp).inj hj (Nat.zero_le _) (hfix.trans he)
  exact hv.off 0 (by omega) (by omega) hq.first

end

section

variable {V I : Type} [Fintype V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {p q : ℕ → V} {f : V → I} {b : ℕ × ℕ}

/-- If both ends touch a nonsingleton gap, the labels attainable by moving
either one while fixing the other lie on opposite sides of that gap. -/
theorem Gap.disjoint_moving_labels (hg : Gap p n (ends G p n) b)
    (hp : Line G p n) (hr : Runs G p n f) (hne : b.1 < b.2) (hq : Reach G p n q)
    (h0 : q 0 ∈ contacts G p (ends G p n) b) (hn : q n ∈ contacts G p (ends G p n) b) :
    Disjoint (labels (moving G q n) f) (labels (moving G (rev q n) n) f) := by
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  have ht := hv.le
  have hst : s < t := by have := hv.len; omega
  have hv' : GapView p (rev q n) n (ends G p n) b (n - t) (n - s) :=
    hv.flipped ht le_rfl (fun _ _ => rfl)
  have hn' : rev q n n ∈ contacts G p (ends G p n) b := by simpa [rev] using h0
  refine Finset.disjoint_left.mpr ?_
  intro c hc hc'
  obtain ⟨x, hx, hfx⟩ := mem_labels.mp hc
  obtain ⟨y, hy, hfy⟩ := mem_labels.mp hc'
  obtain ⟨i, hi, rfl⟩ := hv.moving_before hq hp hst (mem_contacts.mp hn).2 hx
  obtain ⟨j, hj, rfl⟩ := hv'.moving_before hq.flip hp (by omega) (mem_contacts.mp hn').2 hy
  have hs := hr q hq c i s (n - j) hi.le (by omega) (Nat.sub_le n j)
    ⟨moving_sub hq hx, hfx⟩ ⟨moving_sub hq.flip hy, hfy⟩
  exact hv.off s le_rfl hst.le hs.1

omit [DecidableRel G.Adj] in
private theorem moving_labels_sub (hq : Reach G p n q) :
    labels (moving G q n) f ⊆ labels (ends G p n) f :=
  image_subset_image (moving_sub hq)

/-- With fewer than twice the guaranteed fan size in labels, the two ends
of a reachable ordering cannot both touch the same nonsingleton gap. -/
theorem Gap.no_marked_pair (hg : Gap p n (ends G p n) b)
    (hp : Line G p n) (hr : Runs G p n f) (hne : b.1 < b.2)
    (hfan : ∀ q, Reach G p n q → k ≤ (labels (moving G q n) f).card)
    (hm : (labels (ends G p n) f).card < 2 * k) (hq : Reach G p n q)
    (h0 : q 0 ∈ contacts G p (ends G p n) b) (hn : q n ∈ contacts G p (ends G p n) b) :
    False := by
  have hbound := Wow190.pair_count (moving_labels_sub hq) (moving_labels_sub hq.flip)
    (hg.disjoint_moving_labels hp hr hne hq h0 hn)
  have := hfan _ hq
  have := hfan _ hq.flip
  omega

end

/-- A nonsingleton gap touched by whole classes can mark fewer than k classes. -/
theorem Gap.mark_few {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ} {p : ℕ → V}
    {f : V → I} {b : ℕ × ℕ} (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hr : Runs G p n f) (hne : b.1 < b.2)
    (hfan : ∀ q, Reach G p n q → k ≤ (labels (moving G q n) f).card)
    (hm : (labels (ends G p n) f).card < 2 * k)
    (hfull : ∀ x ∈ ends G p n, f x ∈ marks G p (ends G p n) f b →
      x ∈ contacts G p (ends G p n) b) :
    (marks G p (ends G p n) f b).card < k := by
  by_contra! hbig
  obtain ⟨c, hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) hbig)
  obtain ⟨x, ⟨hx, _⟩, ex⟩ := mem_marks.mp hc
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  have hd : Disjoint (marks G p (ends G p n) f b) (labels (moving G (rev q n) n) f) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hm' hd'
    obtain ⟨y, hy, hfy⟩ := mem_labels.mp hd'
    obtain ⟨r, hl, rfl⟩ := mem_moving.mp hy
    have hr' := hl.reach hq.flip
    have h0 := hfull _ hr'.first (hfy.symm ▸ hm')
    have hn : r n ∈ contacts G p (ends G p n) b := by
      rw [hl.last, rev, Nat.sub_self]
      exact mem_contacts.mpr ⟨hq.first, ex⟩
    exact hg.no_marked_pair hp hr hne hfan hm hr' h0 hn
  have hbound := Wow190.pair_count marks_sub (moving_labels_sub hq.flip) hd
  have := hfan _ hq.flip
  omega

end Wow199

end

/- LabelsTrees -/
section
open Wow190 SimpleGraph Finset WowRadius84

namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ} {p : ℕ → V}
    {f : V → I} {a b : ℕ × ℕ}

omit [Fintype V] in
/-- One representative from each class gives a stable set. Prefer a
representative that contacts b whenever its class marks b. -/
private theorem pick_labels {X : Finset V} (hf : Classes G X f) (p : ℕ → V) (b : ℕ × ℕ) :
    ∃ Y ⊆ X, Stable G Y ∧ Set.InjOn f (Y : Set V) ∧
      (∀ c ∈ labels X f, ∃ v ∈ Y, f v = c) ∧
      (contacts G p Y b).image f = marks G p X f b := by
  have pick : ∀ c : I, ∃ v : V, (c ∈ labels X f → Part X f c v) ∧
      (c ∈ marks G p X f b → v ∈ contacts G p X b) := by
    intro c
    by_cases hm : c ∈ marks G p X f b
    · obtain ⟨v, hv, e⟩ := mem_marks.mp hm
      exact ⟨v, fun _ => hv, fun _ => mem_contacts.mpr ⟨hv.1, e⟩⟩
    by_cases hl : c ∈ labels X f
    · obtain ⟨v, hv⟩ := mem_labels.mp hl
      exact ⟨v, fun _ => hv, fun h => (hm h).elim⟩
    · exact ⟨p 0, fun h => (hl h).elim, fun h => (hm h).elim⟩
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice pick
  let Y := (labels X f).image r
  have sub : Y ⊆ X := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact ((hr c).1 hc).1
  have inj : Set.InjOn f (Y : Set V) := by
    intro u hu v hv e
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hu
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hv
    exact congrArg r ((((hr c).1 hc).2.symm.trans e).trans ((hr d).1 hd).2)
  have hi : Stable G Y := fun u hu v hv e =>
    e.ne (inj hu hv (hf.equal (sub hu) (sub hv) e))
  refine ⟨Y, sub, hi, inj, fun c hc => ⟨r c, mem_image_of_mem _ hc, ((hr c).1 hc).2⟩, ?_⟩
  apply Subset.antisymm
  · intro c hc
    obtain ⟨v, hv, h⟩ := mem_image.mp hc
    obtain ⟨hY, e⟩ := mem_contacts.mp hv
    exact mem_marks.mpr ⟨v, ⟨sub hY, h⟩, e⟩
  · intro c hc
    have hl := marks_sub hc
    exact mem_image.mpr ⟨r c, mem_contacts.mpr
      ⟨mem_image_of_mem _ hl, (mem_contacts.mp ((hr c).2 hc)).2⟩, ((hr c).1 hl).2⟩

/-- A gap supports an induced tree with one independent leaf per mark.
A gap with two distinct ports needs at least two additional vertices. -/
private theorem Gap.mark_sprout (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) :
    ∃ Q L : Finset V, Sprout G (Q ∪ L) ∧ Q ⊆ block p b.1 b.2 ∧ Disjoint Q L ∧
      0 < Q.card ∧ (b.1 ≠ b.2 → 2 ≤ Q.card) ∧
      L ⊆ contacts G p (ends G p n) b ∧ Stable G L ∧
      L.image f = marks G p (ends G p n) f b ∧ L.card = (marks G p (ends G p n) f b).card := by
  obtain ⟨Y, hY, hi, inj, _, hmarks⟩ := pick_labels hf p b
  obtain ⟨Q, hQ, hsub, hu, hv⟩ := hb.spine hp
  let L := contacts G p Y b
  have hl : L ⊆ Y := contacts_sub
  have hL : L ⊆ contacts G p (ends G p n) b :=
    fun _ h => mem_contacts.mpr ⟨hY (hl h), (mem_contacts.mp h).2⟩
  have hdis : Disjoint Q L := (hb.off_block.mono_left hsub).mono_right (hl.trans hY)
  have hstable : Stable G L := fun u h v h' => hi u (hl h) v (hl h')
  have hcard : L.card = (marks G p (ends G p n) f b).card := by
    rw [← hmarks]
    exact (card_image_of_injOn (s := L) (inj.mono hl)).symm
  have htwo : b.1 ≠ b.2 → 2 ≤ Q.card := by
    intro hn
    have hne := line_ne hp (hb.ord.trans hb.lt.le) hb.lt.le hn
    have h := card_le_card (insert_subset hu (singleton_subset_iff.mpr hv))
    rwa [card_pair hne] at h
  refine ⟨Q, L, ?_, hsub, hdis, card_pos.mpr hQ.inhabited, htwo, hL, hstable, hmarks, hcard⟩
  apply add_leaves hQ L hdis hstable
  intro z hz
  obtain ⟨u, hu', e⟩ : ∃ u ∈ Q, G.Adj z u := by
    rcases (mem_contacts.mp hz).2 with e | e
    · exact ⟨_, hu, e⟩
    · exact ⟨_, hv, e⟩
  refine ⟨u, ⟨hu', e⟩, ?_⟩
  rintro v ⟨hv', e'⟩
  obtain ⟨i, si, rfl⟩ := mem_image.mp (hsub hv')
  obtain ⟨j, sj, rfl⟩ := mem_image.mp (hsub hu')
  exact congrArg p (hb.unique_contact hp (hY (hl hz)) (mem_Icc.mp si).1 (mem_Icc.mp si).2
    (mem_Icc.mp sj).1 (mem_Icc.mp sj).2 e' e)

theorem Gap.mark_bound (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (ht : TreeBound G k) :
    (marks G p (ends G p n) f b).card ≤ k + 1 ∧
    ((marks G p (ends G p n) f b).card = k + 1 → b.1 = b.2) := by
  obtain ⟨Q, L, hT, _, hd, hpQ, htwo, _, _, _, hcard⟩ := hb.mark_sprout hp hf
  have hsize := ht _ hT.tree
  rw [card_union_of_disjoint hd, hcard] at hsize
  refine ⟨by omega, fun hs => ?_⟩
  by_contra hne
  have := htwo hne
  omega

/-- At equality all vertices of a marked class see a port. A missing
vertex would be a new pendant neighbor of its class representative. -/
theorem Gap.mark_full (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (ht : TreeBound G k)
    (hfull : (marks G p (ends G p n) f b).card = k + 1 ∨
      (b.1 < b.2 ∧ (marks G p (ends G p n) f b).card = k))
    {x : V} (hx : x ∈ ends G p n) (h : f x ∈ marks G p (ends G p n) f b) :
    x ∈ contacts G p (ends G p n) b := by
  by_contra hmiss
  obtain ⟨Q, L, hT, hsub, hd, hpQ, htwo, hL, hi, hmarks, hcard⟩ := hb.mark_sprout hp hf
  have hxL : x ∉ L := fun h' => hmiss (hL h')
  have hxQ : x ∉ Q := fun h' => disjoint_left.mp hb.off_block (hsub h') hx
  have hxT : x ∉ Q ∪ L := fun h' => (mem_union.mp h').elim hxQ hxL
  rw [← hmarks] at h
  obtain ⟨u, hu, heq⟩ := mem_image.mp h
  have huX := contacts_sub (hL hu)
  have hxu : G.Adj x u := ((hf x hx u huX).mp heq.symm).resolve_left
    (fun h' => hxL (h'.symm ▸ hu))
  have only : ∀ v ∈ Q ∪ L, G.Adj x v → v = u := by
    intro v hv e
    rcases mem_union.mp hv with hq | hl
    · obtain ⟨i, hi', rfl⟩ := mem_image.mp (hsub hq)
      rcases hb.portal hp hx (mem_Icc.mp hi').1 (mem_Icc.mp hi').2 e with h' | h'
      · exact (hmiss (mem_contacts.mpr ⟨hx, .inl (h' ▸ e)⟩)).elim
      · exact (hmiss (mem_contacts.mpr ⟨hx, .inr (h' ▸ e)⟩)).elim
    · have hvX := contacts_sub (hL hl)
      exact ((hf v hvX u huX).mp ((hf.equal hx hvX e).symm.trans heq.symm)).resolve_right
        (hi v hl u hu)
  have hsize := ht _ (Sprout.grow hT x u hxT (mem_union_right _ hu) hxu only).tree
  rw [card_insert_of_notMem hxT, card_union_of_disjoint hd, hcard] at hsize
  rcases hfull with hs | ⟨hne, hs⟩
  · omega
  · have := htwo hne.ne
    omega

theorem Gap.mark_neighbour (ha : Gap p n (ends G p n) a) (hp : Line G p n)
    (ht : TreeBound G k) (hf : Classes G (ends G p n) f)
    (hs : k < (marks G p (ends G p n) f a).card)
    {x y : V} (hx : x ∈ portals p a) (e : G.Adj x y) (hy : y ∉ ends G p n) :
    ∃ v ∈ ends G p n, G.Adj v y := by
  obtain ⟨_, L, _, _, _, _, _, hL, hi, _, hcard⟩ := ha.mark_sprout hp hf
  have hb := ha.mark_bound hp hf ht
  have hsz := le_antisymm hb.1 hs
  have he := hb.2 hsz
  have ex := (mem_short_port he).mp hx
  have sub : L ⊆ ends G p n := hL.trans contacts_sub
  obtain ⟨v, hv, ev⟩ := saturated_neighbour (S := L) ht
    (fun h => (ha.port_info hx).1 (sub h)) hi
    (fun v h => ex.symm ▸ ((mem_short he).mp (hL h)).2) (hcard.trans hsz) e
    (fun h => hy (sub h))
  exact ⟨v, sub hv, ev⟩

/-- Choose the representatives in favor of b. Fullness at a guarantees
that this same choice sees every mark at a, including every common mark. -/
theorem Gap.mark_overlap (ha : Gap p n (ends G p n) a) (hb : Gap p n (ends G p n) b)
    (hc : G.Connected) (hp : Line G p n) (ht : TreeBound G k)
    (hf : Classes G (ends G p n) f)
    (hs : (marks G p (ends G p n) f a).card = k + 1)
    (hh : k ≤ (marks G p (ends G p n) f b).card ∨
      (marks G p (ends G p n) f a ∩ marks G p (ends G p n) f b).Nonempty) :
    (marks G p (ends G p n) f b).card + 1 ≤
      2 * (marks G p (ends G p n) f a ∩ marks G p (ends G p n) f b).card := by
  by_cases heq : a = b
  · subst b
    rw [inter_self, hs]
    omega
  let X := ends G p n
  let M := marks G p X f
  obtain ⟨Y, hY, hi, inj, hrep, hB⟩ := pick_labels hf p b
  let A := contacts G p Y a
  let B := contacts G p Y b
  have sub : A ∪ B ⊆ Y := union_subset contacts_sub contacts_sub
  have subX := sub.trans hY
  have hstable : Stable G (A ∪ B) := fun u h v h' => hi u (sub h) v (sub h')
  have hA : A.image f = M a := by
    apply Subset.antisymm
    · intro c h
      obtain ⟨u, hu, e⟩ := mem_image.mp h
      obtain ⟨huY, e'⟩ := mem_contacts.mp hu
      exact mem_marks.mpr ⟨u, ⟨hY huY, e⟩, e'⟩
    · intro c h
      obtain ⟨u, hu, e⟩ := hrep _ (marks_sub h)
      have huc := ha.mark_full hp hf ht (.inl hs) (hY hu) (e.symm ▸ h)
      exact mem_image.mpr ⟨u, mem_contacts.mpr ⟨hu, (mem_contacts.mp huc).2⟩, e⟩
  have hI : (A ∩ B).image f = M a ∩ M b := by
    rw [image_inter_of_injOn A B (inj.mono (by rw [← Finset.coe_union]; exact sub)), hA]
    exact congrArg (fun S => M a ∩ S) hB
  have hnA : A.card = k + 1 :=
    (card_image_of_injOn (s := A) (inj.mono contacts_sub)).symm.trans
      ((congrArg Finset.card hA).trans hs)
  have hnB : B.card = (M b).card :=
    (card_image_of_injOn (s := B) (inj.mono contacts_sub)).symm.trans (congrArg Finset.card hB)
  have hnI : (A ∩ B).card = (M a ∩ M b).card :=
    (card_image_of_injOn (s := A ∩ B) (inj.mono (inter_subset_left.trans
      (show A ⊆ Y from contacts_sub)))).symm.trans (congrArg Finset.card hI)
  have hh' : k ≤ B.card ∨ (A ∩ B).Nonempty := hh.imp (fun h => h.trans hnB.ge)
    (fun h => card_pos.mp ((card_pos.mpr h).trans_le hnI.ge))
  change (M b).card + 1 ≤ 2 * (M a ∩ M b).card
  rw [← hnB, ← hnI]
  have ax := (ha.mark_bound hp hf ht).2 hs
  have hout : p a.1 ∉ A ∪ B := fun hm => ha.off _ le_rfl ha.ord (subX hm)
  have mask : ∀ z ∈ A ∪ B, G.Adj (p a.1) z ↔ z ∈ A := by
    intro z hz
    rw [adj_comm, show A = contacts G p Y a from rfl, mem_short ax, and_iff_right (sub hz)]
  have non := ha.outside_other hb hp heq
  by_cases hsingle : b.1 = b.2
  · have hne : p a.1 ≠ p b.1 := fun h => non (h.symm ▸ block_mem le_rfl hb.ord)
    have hbo : p b.1 ∉ A ∪ B := fun hm => hb.off _ le_rfl hb.ord (subX hm)
    refine star_overlap hc ht A B (p a.1) (p b.1) hne hout hbo mask ?_ hstable hnA hh'
    intro z hz
    rw [adj_comm, show B = contacts G p Y b from rfl, mem_short hsingle, and_iff_right (sub hz)]
  obtain ⟨Q, hQ, hsub, hy, hz⟩ := hb.spine hp
  have hne := line_ne hp (hb.ord.trans hb.lt.le) hb.lt.le hsingle
  have hd := (hb.off_block.mono_left hsub).mono_right subX
  refine long_overlap hc ht A B Q (p a.1) (p b.1) (p b.2)
    (fun hm => non (hsub hm)) hy hz hne hQ hout hd mask ?_ ?_ hstable hnA hh'
  · intro z h
    rw [adj_comm (u := p b.1), adj_comm (u := p b.2),
      show B = contacts G p Y b from rfl, mem_contacts, and_iff_right (sub h)]
  · exact fun z h v hv e => hb.contact_pair hp hsingle (subX h) (hsub hv) e

end Wow199

end

/- LabelCut -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {y : V} {f : V → I}

theorem label_cut (hp : Sealed G p n) (hf : Classes G (ends G p n) f)
    (ht : TreeBound G k) (hcut : CutBound G k) (ho : ¬On p n y) :
    k ≤ (((gaps p n (ends G p n)).filter
      (fun b => (marks G p (ends G p n) f b).card ≤ k)).biUnion (portals p)).card := by
  let X := ends G p n
  let B := gaps p n X
  let L := marks G p X f
  let U := B.filter (fun b => k < (L b).card)
  let D := B.filter (fun b => (L b).card ≤ k)
  let S := X ∪ U.biUnion (portals p)
  let C := D.biUnion (portals p)
  have hr : Reach G p n p := .base
  have hcover : ∀ z ∈ X, ∀ v, G.Adj z v → v ∈ S ∨ v ∈ C := by
    intro z hz v e
    by_cases hv : v ∈ X
    · exact Or.inl (mem_union_left _ hv)
    obtain ⟨b,hb,hm⟩ := at_port hp hz e hv
    rcases lt_or_ge k (L b).card with h | h
    · exact Or.inl (mem_union_right _ (mem_biUnion.mpr
        ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩))
    exact Or.inr (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩)
  have miss : ∀ T : Finset (ℕ × ℕ), T ⊆ B → y ∉ T.biUnion (portals p) := by
    intro T hT hy
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hy
    exact ho (((mem_gaps.mp (hT hb)).port_info h).2)
  have hyS : y ∉ S := fun h => (mem_union.mp h).elim (fun h' => ho (end_on h'))
    (miss U (filter_subset _ _))
  have hyC : y ∉ C := miss D (filter_subset _ _)
  have ha : p 0 ∈ S := mem_union_left _ hr.first
  have haC : p 0 ∉ C := by
    intro h
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    exact ((mem_gaps.mp (mem_filter.mp hb).1).port_info h).1 hr.first
  refine hcut C (closed_cut ha hyS haC hyC ?_)
  intro x hx v e
  rcases mem_union.mp hx with h | h
  · exact hcover x h v e
  by_cases hv : v ∈ X
  · exact Or.inl (mem_union_left _ hv)
  obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp h
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  obtain ⟨z,hz,ez⟩ := (mem_gaps.mp hb).mark_neighbour hp.toLine ht hf hs hx' e hv
  exact hcover z hz v ez

end Wow199

end

/- ClusterFree -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {w u : V} {f : V → I}

set_option maxHeartbeats 900000 in
/-- Even allowing distinct adjacent endpoints inside any number of
    mutually nonadjacent cliques does not permit a missed vertex. -/
theorem Sealed.no_classes (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hp : Sealed G p n)
    (ho : ¬On p n u) (hf : Classes G (ends G p n) f) : False := by
  have hl := hp.toLine
  have hr := hf.runs hl
  refine portal_count (labels (ends G p n) f) (gaps p n (ends G p n))
    (marks G p (ends G p n) f) (portals p) k hk (label_gap_size hf hr hl)
    (fun _ _ => marks_sub) (fun _ => label_degree hc hp ho hf hr hs)
    (fun _ hb => ((mem_gaps.mp hb).mark_bound hl hf ht).1)
    (fun a ha ha' b hb hb' => (mem_gaps.mp ha).mark_overlap
      (mem_gaps.mp hb) hc hl ht hf ha' hb')
    (label_cut hp hf ht hs ho) (fun _ _ => Finset.card_le_two) ?_
  intro hm b hb hp2
  have g := mem_gaps.mp hb
  have hne : b.1 < b.2 := lt_of_le_of_ne g.ord (by
    intro he
    simp [portals, he] at hp2)
  have hbound := g.mark_bound hl hf ht
  by_contra! hge
  have hsmall := lt_of_le_of_ne hbound.1
    (fun h => hne.ne (hbound.2 h))
  have heq := le_antisymm (Nat.le_of_lt_succ hsmall) hge
  exact (g.mark_few hl hr hne (fun _ => moving_many hc hp ho hf hr hs) hm
    (fun _ hx h => g.mark_full hl hf ht (.inr ⟨hne,heq⟩) hx h)).not_ge hge

theorem no_classes (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hp : Long G w p n)
    (ho : ¬On p n u) (hf : Classes G (ends G p n) f) : False :=
  Sealed.no_classes hc hk hs ht (.ofLong hp) ho hf

def HasThree (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ ¬G.Adj x z

omit [Fintype V] in
theorem classes_of_no_three {X : Finset V} (h : ¬HasThree G X) :
    Classes G X (fun x => X.filter (fun z => x = z ∨ G.Adj x z)) := by
  let r := fun a b => a = b ∨ G.Adj a b
  have tr : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, r a b → r b c → r a c := by
    intro a ha b hb c hc e e'
    rcases e with rfl | e
    · exact e'
    rcases e' with rfl | e'
    · exact Or.inr e
    by_cases eq : a = c
    · exact Or.inl eq
    exact Or.inr (by_contra fun hh => h ⟨a,ha,b,hb,c,hc,e,e',eq,hh⟩)
  intro a ha b hb
  constructor
  · intro eq
    have m : b ∈ X.filter (fun z => a = z ∨ G.Adj a z) := by
      change (X.filter (fun z => a = z ∨ G.Adj a z)) =
        (X.filter (fun z => b = z ∨ G.Adj b z)) at eq
      rw [eq]
      exact mem_filter.mpr ⟨hb, .inl rfl⟩
    exact (mem_filter.mp m).2
  intro e
  have e' : r b a := e.imp Eq.symm Adj.symm
  ext c
  simp only [mem_filter]
  exact ⟨fun t => ⟨t.1,tr b hb a ha c t.1 e' t.2⟩,
    fun t => ⟨t.1,tr a ha b hb c t.1 e t.2⟩⟩

/-- For every sealed path missing a vertex, its reachable endpoints
    contain three vertices inducing a path. -/
theorem sealed_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Sealed G p n) (ho : ¬On p n u) :
    HasThree G (ends G p n) := by
  by_contra hn
  exact Sealed.no_classes hc hk hs ht hp ho (classes_of_no_three hn)

theorem end_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    HasThree G (ends G p n) :=
  sealed_three hc hk hs ht (.ofLong hp) ho

theorem end_three_size (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    k+3 ≤ (ends G p n).card := by
  obtain ⟨x,hx,y,hy,z,hz,e,e',ne,_⟩ := end_three hc hk hs ht hp ho
  have h1 : ({x,z} : Finset V) ⊆ (ends G p n).filter (G.Adj y) :=
    insert_subset (mem_filter.mpr ⟨hx,e.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,e'⟩))
  have he := card_le_card h1
  rw [card_pair ne] at he
  have := fan_lower hc hs hp ho hy
  omega

theorem trace_of_no_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k)
    (hf : ∀ u : V, ¬HasThree G (univ.filter (fun x => x ≠ u ∧ ¬G.Adj u x))) :
    Trace G := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  have hsub : ends G p n ⊆ univ.filter (fun x => x ≠ u ∧ ¬G.Adj u x) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun e => ho (e ▸ end_on hx), end_avoids hp ho hx⟩
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := end_three hc hk hs ht hp ho
  exact hf u ⟨x,hsub hx,y,hsub hy,z,hsub hz,h⟩

end Wow199

end

/- Residual -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k : ℕ} {p : ℕ → V} {w u : V}

theorem large_order (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    2 * k + 4 ≤ Fintype.card V := by
  let F := insert u (G.neighborFinset u)
  have hd : Disjoint (ends G p n) F := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    rcases mem_insert.mp h with rfl | hm
    · exact ho (end_on hx)
    · exact end_avoids hp ho hx (Wow190.edge hm)
  have hu := card_le_univ (ends G p n ∪ F)
  rw [card_union_of_disjoint hd, show F.card = G.degree u + 1 by
    simp only [F, card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]] at hu
  have := end_three_size hc hk hs ht hp ho
  have := hs.degree u
  omega

theorem trace_up_to (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hn : Fintype.card V ≤ 2*k + 3) : Trace G := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G v
  apply hp.toLine.ham
  intro u
  by_contra ho
  have := large_order hc hk hs ht hp ho
  omega

def Remaining : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    2 * k + 4 ≤ Fintype.card V → G.Connected → CutBound G k →
    TreeBound G k → ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) → False

theorem forward : Frozen → Remaining := by
  intro h V _ _ _ G _ k hk hn hc hs ht w p n u hB _ _
  exact frozen_to_obstruction h V G k hk (by omega) hc hs ht w p n u hB

theorem backward : Remaining → Frozen := by
  intro h
  apply obstruction_to_frozen
  intro V _ _ _ G _ k hk _ hc hs ht w p n u hB
  have hpos : 0 < k := by omega
  have h1 := hB.path
  have h2 := hB.outside
  exact h V G k hk (large_order hc hpos hs ht h1 h2) hc hs ht w p n u hB
    (end_three_size hc hpos hs ht h1 h2) (end_three hc hpos hs ht h1 h2)

theorem reduced : Frozen ↔ Remaining := ⟨forward,backward⟩

end Wow199

end
