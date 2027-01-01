import PrescribedPaths.Reduction

/- An inclusion-maximal path may be chosen subject to any feasible
   collection of terminal requirements. Its vertex set is allowed to
   be smaller than that of a longest path. The path count and splice
   proofs here adapt the corresponding Wow190.Long lemmas in
   LeafBoundTraceability to require preservation of every old point. -/
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n i j m k b : ℕ}
  {u v w : V} {s : Finset V}

structure MaxLine (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  root : On p n w
  limit : ∀ {q m}, Line G q m → (∀ x, On p n x → On q m x) → m ≤ n

theorem MaxLine.ofLong (l : Long G w p n) : MaxLine G w p n :=
  ⟨l.toLine,l.root,fun {_ _} h sub => l.longest h (sub _ l.root)⟩

theorem MaxLine.extend [Fintype V] (l : Line G p n) (hw : On p n w) :
    ∃ q m, MaxLine G w q m ∧ (∀ x, On p n x → On q m x) := by
  classical
  let P := fun m => ∃ q, Line G q m ∧ ∀ x, On p n x → On q m x
  have h0 : P n := ⟨p,l,fun _ h => h⟩
  have bd := l.simple.length_le_card
  rw [List.length_ofFn] at bd
  obtain ⟨q,h,r⟩ := Nat.findGreatest_spec (show n ≤ Fintype.card V by omega) h0
  refine ⟨q,_,⟨h,r _ hw,?_⟩,r⟩
  intro z m a b
  have c := a.simple.length_le_card
  rw [List.length_ofFn] at c
  exact Nat.le_findGreatest (by omega) (show P m from ⟨z,a,fun x hx => b x (r x hx)⟩)

theorem MaxLine.mem (_l : MaxLine G w p n) (h : i ≤ n) : On p n (p i) :=
  ⟨_,h,rfl⟩

theorem MaxLine.ne (l : MaxLine G w p n) (a : i ≤ n) (c : j ≤ n) (h : i ≠ j) : p i ≠ p j :=
  fun e => h (l.inj a c e)

theorem MaxLine.again (l : MaxLine G w p n) (a : Line G q n)
    (same : ∀ v, On q n v ↔ On p n v) : MaxLine G w q n :=
  ⟨a,(same w).mpr l.root,fun {_ _} h sub => l.limit h fun x hx => sub x ((same x).mpr hx)⟩

theorem Reach.maxLine (h : Reach G p n q) (l : MaxLine G w p n) : MaxLine G w q n :=
  l.again (h.line l.toLine) (fun _ => h.same)

theorem MaxLine.flip (l : MaxLine G w p n) : MaxLine G w (rev p n) n :=
  (Reach.flip .base).maxLine l

theorem MaxLine.head (l : MaxLine G w p n) (o : ¬On p n v) : ¬G.Adj v (p 0) := by
  intro e
  let q := fun k => if k=0 then v else p (k-1)
  have a : Line G q (n+1) := by
    constructor
    · intro i j hi hj eq
      simp only [q] at eq
      split_ifs at eq
      · omega
      · exact (o ⟨_,by omega,eq.symm⟩).elim
      · exact (o ⟨_,by omega,eq⟩).elim
      · have := l.inj (by omega) (by omega) eq
        omega
    intro i hi
    by_cases h : i=0
    · simpa [q,h] using e
    simp only [q,ite_eq_right h,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using l.adj (i-1) (by omega)
  have over : n+1 ≤ n := by
    apply l.limit a
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,by simp [q]⟩
  omega

theorem MaxLine.tail (l : MaxLine G w p n) (o : ¬On p n v) : ¬G.Adj v (p n) := by
  simpa [rev] using l.flip.head (mt rev_on.mp o)

theorem MaxLine.head_on (l : MaxLine G w p n) (e : G.Adj (p 0) v) : On p n v :=
  by_contra fun h => l.head h e.symm

theorem MaxLine.prev (l : MaxLine G w p n) (o : ¬On p n u)
    (h : i < n) (e : G.Adj u (p i)) : ¬G.Adj (p 0) (p (i+1)) := by
  intro adj
  apply ((Reach.rotate .base h adj).maxLine l).head (mt (turn_on h).mp o)
  simpa [turn] using e

theorem MaxLine.toSealed (l : MaxLine G w p n) : Sealed G p n :=
  ⟨l.toLine,fun {_ _} hq same => (l.again hq same).head_on⟩

theorem MaxLine.end_avoids [Fintype V] (l : MaxLine G w p n) (ho : ¬On p n u)
    (hx : v ∈ ends G p n) : ¬G.Adj u v := l.toSealed.end_avoids ho hx

lemma MaxLine.splice (l : MaxLine G w p n) (a : Line G q m)
    (o : ∀ k, k ≤ m → ¬ On p n (q k))
    (rj : i < j) (jn : j < n)
    (left : G.Adj (q 0) (p i)) (right : G.Adj (q m) (p j))
    (link : G.Adj (p (i+1)) (p (j+1))) : False := by
  let z := i+m+1
  let f := fun k => if k ≤ i then p k else if k ≤ z then q (k-i-1)
    else if k ≤ z+(j-i) then p (j+z+1-k) else p (k-z+i)
  have line : Line G f (z+(n-i)) := by
    constructor
    · intro k t hk ht eq
      simp only [f] at eq
      split_ifs at eq <;> first
        | (have := l.inj (by omega) (by omega) eq; omega)
        | (have := a.inj (by omega) (by omega) eq; omega)
        | exact (o _ (by omega) ⟨_,by omega,eq⟩).elim
        | exact (o _ (by omega) ⟨_,by omega,eq.symm⟩).elim
    intro k hk
    simp only [f]
    split_ifs <;> try omega
    · exact l.adj _ (by omega)
    · rw [show k+1-i-1=0 by omega,show k=i by omega]
      exact left.symm
    · rw [show k+1-i-1=k-i-1+1 by omega]
      exact a.adj _ (by omega)
    · rw [show k-i-1=m by omega,show j+z+1-(k+1)=j by omega]
      exact right
    · rw [show j+z+1-k=j+z+1-(k+1)+1 by omega]
      exact (l.adj _ (by omega)).symm
    · rw [show j+z+1-k=i+1 by omega,show k+1-z+i=j+1 by omega]
      exact link
    rw [show k+1-z+i=k-z+i+1 by omega]
    exact l.adj _ (by omega)
  have rt : ∀ v, On p n v → On f (z+(n-i)) v := by
    rintro v ⟨k,hk,e⟩
    by_cases ki : k ≤ i
    · exact ⟨k,by omega,by simp [f,ki,e]⟩
    have kr : i < k := by omega
    by_cases kj : k ≤ j
    · refine ⟨j+z+1-k,by omega,?_⟩
      simp only [f]
      split_ifs <;> try omega
      rw [show j+z+1-(j+z+1-k)=k by omega,e]
    refine ⟨z+(k-i),by omega,?_⟩
    simp only [f]
    split_ifs <;> try omega
    rw [show z+(k-i)-z+i=k by omega,e]
  have := l.limit line rt
  omega

variable [DecidableEq V]

lemma MaxLine.ahead_size (l : MaxLine G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Ahead p n s).card = s.card := by
  let I := (range n).filter fun k => p k ∈ s
  have eq : I.image p = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,m,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp m).2
    intro hz
    obtain ⟨k,hk,rfl⟩ := on z hz
    have lt := lt_of_le_of_ne hk (by rintro rfl; contradiction)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,hz⟩,rfl⟩
  have h : ∀ k ∈ I, k < n := fun k m => mem_range.mp (mem_filter.mp m).1
  have a : (I.image p).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact l.inj (h i hi).le (h j hj).le e)
  have b : (Ahead p n s).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact Nat.succ.inj (l.inj (h i hi) (h j hj) e))
  rw [eq] at a
  exact b.trans a.symm

lemma MaxLine.plus_size (l : MaxLine G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Plus p n s).card = s.card + 1 := by
  rw [Plus,card_insert_of_notMem,l.ahead_size on nx]
  intro m
  obtain ⟨i,h,_,e⟩ := ahead.mp m
  have := l.inj h (by omega) e
  omega

lemma MaxLine.minus_size (l : MaxLine G w p n) (on : ∀ x ∈ s, On p n x) (ny : p 0 ∉ s) :
    (Minus p n s).card = s.card + 1 :=
  l.flip.plus_size (fun z hz => rev_on.mpr (on z hz)) (by simpa [rev] using ny)

lemma MaxLine.block_iff (l : MaxLine G w p n) (a : i ≤ n) (h : k ≤ n) :
    p k ∈ block p b i ↔ b ≤ k ∧ k ≤ i := by
  refine ⟨?_,fun e => block_mem e.1 e.2⟩
  intro e
  obtain ⟨j,t,f⟩ := mem_image.mp e
  have e' := mem_Icc.mp t
  rwa [l.inj (e'.2.trans a) h f] at e'

lemma MaxLine.block_con [Fintype V] (l : MaxLine G w p n) (a : b ≤ i) (h : i ≤ n) :
    (G.induce (block p b i : Set V)).Connected := by
  induction i, a using Nat.le_induction with
  | base =>
    have e : Icc b b = {b} := by ext x; simp only [mem_Icc,mem_singleton]; omega
    rw [block,e,image_singleton]
    exact one_con G (p b)
  | succ k bk ih =>
    have eq : block p b (k+1) = insert (p (k+1)) (block p b k) := by
      have iv : Icc b (k+1) = insert (k+1) (Icc b k) := by
        ext z
        simp only [mem_Icc,mem_insert]
        omega
      rw [block,iv,image_insert,block]
    rw [eq]
    exact Wow190.join (ih (by omega)) (block_mem bk le_rfl) (l.adj k h).symm

end Wow199
