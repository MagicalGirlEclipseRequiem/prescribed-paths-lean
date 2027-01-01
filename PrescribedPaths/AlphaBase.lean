import PrescribedPaths.OutsideStage

/- AlphaBase -/
section
/- Data preserved by all reorderings of the vertices of the longest
   path, in the case with one extra independent vertex. -/
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

structure Board {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : V)
    (p : ℕ → V) (n k : ℕ) (R S Y : Finset V) : Prop where
  path : Long G w p n
  sides : Sides G R S Y (Plus p n S)
  missed : ∀ z ∈ R, ¬On p n z
  onPath : ∀ s ∈ S, On p n s
  size : S.card = k
  four : 4 ≤ k
  bound : ∀ A ⊆ Y, Stable G A → A.card ≤ k+2

def Crossing {V : Type} (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (S : Finset V) : Prop :=
  ∃ i j, i < j ∧ j ≤ n ∧ p i ∈ S ∧ p j ∉ S ∧ G.Adj (p 0) (p j)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w x : V}
    {p q : ℕ → V} {n k i j : ℕ} {R S Y I H : Finset V}

namespace Board

omit [Fintype V] in
theorem inY (d : Board G w p n k R S Y) (hon : On p n x) (hout : x ∉ S) : x ∈ Y :=
  (d.sides.cover x).resolve_right (fun h => d.missed _ (h.resolve_left hout) hon)

omit [Fintype V] in
theorem attach (d : Board G w p n k R S Y) (hx : x ∈ S) : ∃ z ∈ R, G.Adj z x := by
  obtain ⟨z,hz,e⟩ := d.sides.hit x hx
  exact ⟨z,hz,e.symm⟩

omit [Fintype V] in
theorem first (d : Board G w p n k R S Y) : p 0 ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  exact d.path.head (d.missed _ hz) e

omit [Fintype V] in
theorem last (d : Board G w p n k R S Y) : p n ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  apply d.path.flip.head (v := z) (mt rev_on.mp (d.missed z hz))
  simpa [rev] using e

theorem pair (d : Board G w p n k R S Y) (hij : i < j) (hj : j ≤ n)
    (ha : p i ∈ S) (hb : p j ∈ S) :
    i+2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)) ∧ ¬G.Adj (p (i+1)) (p (j+1)) :=
  exterior_pair d.path d.sides.connected d.missed hij hj (d.attach ha) (d.attach hb)

theorem reorder (d : Board G w p n k R S Y) (l : Line G q n)
    (same : ∀ z, On q n z ↔ On p n z) : Board G w q n k R S Y := by
  have hp := d.path.again l ((same w).mpr d.path.root)
  have hm : ∀ z ∈ R, ¬On q n z := fun z hz => mt (same z).mp (d.missed z hz)
  have hon : ∀ z ∈ S, On q n z := fun z hz => (same z).mpr (d.onPath z hz)
  have first : q 0 ∉ S := by
    intro h
    obtain ⟨z,hz,e⟩ := d.attach h
    exact hp.head (hm _ hz) e
  have last : q n ∉ S := by
    intro h
    obtain ⟨z,hz,e⟩ := d.attach h
    apply hp.flip.head (v := z) (mt rev_on.mp (hm z hz))
    simpa [rev] using e
  have hh {i j : ℕ} (hij : i < j) (hj : j ≤ n) (ha : q i ∈ S) (hb : q j ∈ S) :=
    exterior_pair hp d.sides.connected hm hij hj (d.attach ha) (d.attach hb)
  refine ⟨hp,⟨d.sides.exterior,d.sides.connected,d.sides.hit,d.sides.split,
    d.sides.left,d.sides.right,d.sides.cover,?_,hp.plus_size hon last,?_⟩,
    hm,hon,d.size,d.four,d.bound⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact d.inY ((same _).mp (hp.mem (Nat.zero_le _))) first
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp hz
    refine d.inY ((same _).mp (hp.mem hi)) ?_
    intro h
    have := (hh (Nat.lt_succ_self i) hi hs h).1
    omega
  have miss {i : ℕ} (hi : i < n) (hs : q i ∈ S) : ¬G.Adj (q 0) (q (i+1)) := by
    obtain ⟨z,hz,e⟩ := d.attach hs
    exact hp.prev (hm z hz) hi e
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha
  · rcases mem_insert.mp hb with rfl | hb
    · exact e.ne rfl
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp hb
    exact miss hi hs e
  obtain ⟨i,hi,hs,rfl⟩ := ahead.mp ha
  rcases mem_insert.mp hb with rfl | hb
  · exact miss hi hs e.symm
  obtain ⟨j,hj,ht,rfl⟩ := ahead.mp hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hh h hj.le hs ht).2.2 e
  · exact e.ne rfl
  exact (hh h hi.le ht hs).2.2 e.symm

theorem reach (d : Board G w p n k R S Y) (h : Reach G p n q) : Board G w q n k R S Y :=
  d.reorder (h.line d.path.toLine) (fun _ => h.same)

theorem flip (d : Board G w p n k R S Y) : Board G w (rev p n) n k R S Y :=
  d.reach (.flip .base)

theorem rotate (d : Board G w p n k R S Y) (hj : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Board G w (turn p j) n k R S Y := d.reach (.rotate .base hj e)

theorem configuration (d : Board G w p n k R S Y) (hs : CutBound G k)
    (ht : TreeBound G k) :
    ∃ u H, Configuration G p n k u R S Y (Plus p n S) H := by
  obtain ⟨u,hu⟩ := d.sides.exterior
  obtain ⟨H,hH⟩ := d.sides.find_thin (by have := d.four; omega : 0 < k) hs ht
  exact ⟨u,H,d.sides,hu,d.missed,d.size.ge,d.onPath,rfl,hH⟩

end Board
end Wow199.Alpha

end

/- AlphaPin -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Alpha

/-- The first run Q ends at c and is followed by s. The nonempty
    portion W is all of Q or all but c. Its unique contact in the
    later runs is the interior vertex y. -/
structure Pin {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (p : ℕ → V) (n : ℕ) (S Y Q W : Finset V) (c s y : V) (r j : ℕ) : Prop where
  pos : 0 < r
  later : r < j
  inside : j < n
  run : Q = block p 0 (r-1)
  last : p (r-1) = c
  sep : p r = s
  root : s ∈ S
  sub : Q ⊆ Y
  clique : K3.Clique G Q
  portion : W = Q ∨ W = Q.erase c
  hit : Hits G y W
  contact : p j = y
  near : p (j-1) ∈ Y ∧ y ∈ Y ∧ p (j+1) ∈ Y
  only : ∀ v ∈ W, ∀ z ∈ Y, G.Adj v z → z ∈ Q ∨ z = y
  end_miss : Hits G s W → ∀ z ∈ Y, z ∉ Q → z ≠ y → ¬G.Adj c z
  singleton : W = Q → Q = {c}

end Wow199.Alpha

end
