import PrescribedPaths.AllTargets

/- Minimize the first inaccessible position among orders whose free
   endpoint has the prescribed color. -/
open SimpleGraph Finset Wow190
namespace Wow199.ShortHead

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p q r v : ℕ → V} {n m t j : ℕ} {f : V → I} {c : I}

private structure ColorMark (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (f : V → I) (c : I) (q : ℕ → V) (t : ℕ) : Prop where
  path : Line G p n
  reach : LeftReach G p n q
  pos : 0 < t
  le : t ≤ n
  out : q t ∉ moving G p n
  early : ∀ r, LeftReach G p n r → f (r 0) = c → ∀ i, i < t → r i ∈ moving G p n
  color : ∀ x ∈ front q t, f x = c

namespace ColorMark

private theorem select (hp : Line G p n) (hn : 0 < n)
    (agree : ∀ x ∈ moving G p n, ∀ y ∈ moving G p n, G.Adj x y → f x = f y)
    (used : ∃ x ∈ moving G p n, f x = c) : ∃ q t, ColorMark G p n f c q t := by
  classical
  obtain ⟨x,hx,cx⟩ := used
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  have hex : ∃ t, t ≤ n ∧ ∃ q, LeftReach G p n q ∧ f (q 0) = c ∧ q t ∉ moving G p n :=
    ⟨n,le_rfl,v,hv,cx,by rw [hv.last]; exact moving_last hp hn⟩
  obtain ⟨le,q,hq,hc,out⟩ := Nat.find_spec hex
  have pos : 0 < Nat.find hex := Nat.pos_of_ne_zero (by
    intro e
    rw [e] at out
    exact out hq.first)
  have early : ∀ r, LeftReach G p n r → f (r 0) = c →
      ∀ i, i < Nat.find hex → r i ∈ moving G p n := by
    intro r hr cr i hi
    exact by_contra (fun ho => Nat.find_min hex hi ⟨hi.le.trans le,r,hr,cr,ho⟩)
  have col : ∀ i, i < Nat.find hex → f (q i) = c := by
    intro i
    induction i with
    | zero => exact fun _ => hc
    | succ i ih =>
      intro hi
      have lt := (Nat.lt_succ_self i).trans hi
      have e := (hq.line hp).adj i (lt.trans_le le)
      exact (agree _ (early _ hq hc i lt) _ (early _ hq hc _ hi) e).symm.trans (ih lt)
  refine ⟨q,Nat.find hex,hp,hq,pos,le,out,early,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_front.mp hx
  exact col i hi

private theorem line (d : ColorMark G p n f c q t) : Line G q n := d.reach.line d.path

/-- A turn in the reversed interval either exposes the forbidden mark
    or starts at a vertex of the same color, where minimality applies. -/
private theorem ban (d : ColorMark G p n f c q t)
    (hr : LeftReach G p n r) (hv : LeftReach G q t v)
    (tj : t < j) (jn : j ≤ n) (back : ∀ i, i ≤ t → r (j-1-i) = v i) :
    ¬Hits G (r 0) (front q t) := by
  rintro ⟨x,hx,e⟩
  have same := front_same hv (line_part d.line d.le)
  rw [← same] at hx
  obtain ⟨i,hi,rfl⟩ := mem_front.mp hx
  have adj : G.Adj (r 0) (r (j-1-i)) := by rwa [back i hi.le]
  have rot := hr.rotate (by omega) adj
  have first : turn r (j-1-i) 0 = v (i+1) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,
      show j-1-i-1 = j-1-(i+1) by omega,back (i+1) hi]
  have lt : i+1 < t := lt_of_le_of_ne hi (by
    intro eq
    rw [eq,hv.last] at first
    exact d.out (first ▸ rot.first))
  have color : f (turn r (j-1-i) 0) = c := by
    rw [first]
    apply d.color
    rw [← same]
    exact mem_front.mpr ⟨_,lt,rfl⟩
  have hm := d.early _ rot color (t-1-i) (by omega)
  rw [turn,ite_eq_left (by omega),show j-1-i-1-(t-1-i) = j-1-t by omega,
    back t le_rfl,hv.last] at hm
  exact d.out hm

private theorem contact (d : ColorMark G p n f c q t) (tj : t < j) (jn : j ≤ n)
    (hit : Hits G (q j) (moving G q t)) :
    t < j-1 ∧ q (j-1) ∈ moving G p n ∧ ¬Hits G (q (j-1)) (front q t) ∧
      ∀ i, t < i → i < j → Hits G (q i) (moving G q t) →
        ¬G.Adj (q (i-1)) (q (j-1)) := by
  obtain ⟨x,hx,e⟩ := hit
  obtain ⟨v,hv,rfl⟩ := mem_moving.mp hx
  have adj : G.Adj (v 0) (v j) := by rw [hv.fixed tj.le]; exact e.symm
  have hr := (hv.extend d.le d.reach).rotate jn adj
  have first : turn v j 0 = q (j-1) := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,hv.fixed (by omega)]
  have en : q (j-1) ∈ moving G p n := first ▸ hr.first
  have gap : t < j-1 := lt_of_le_of_ne (by omega) (by
    intro eq
    rw [← eq] at en
    exact d.out en)
  have back : ∀ a, a ≤ t → turn v j (j-1-a) = v a := by
    intro a ha
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-a) = a by omega]
  refine ⟨gap,en,?_,?_⟩
  · rw [← first]
    exact d.ban hr hv tj jn back
  intro i ti ij contact' bad
  have adj' : G.Adj (turn v j 0) (turn v j (j-i)) := by
    rw [first,turn,ite_eq_left (by omega),show j-1-(j-i) = i-1 by omega,
      hv.fixed (by omega)]
    exact bad.symm
  have hr' := hr.rotate (by omega) adj'
  have first' : turn (turn v j) (j-i) 0 = q i := by
    rw [turn,ite_eq_left (by omega),Nat.sub_zero,turn,ite_eq_left (by omega),
      show j-1-(j-i-1) = i by omega,hv.fixed ti.le]
  apply d.ban hr' hv tj jn (fun a ha => by
    rw [turn,ite_eq_right (by omega),back a ha])
  rw [first']
  obtain ⟨y,hy,ey⟩ := contact'
  exact ⟨y,moving_front (line_part d.line d.le) d.pos hy,ey⟩

private theorem lift (d : ColorMark G p n f c q t) (h : ShortHead G q t r m) :
    ShortHead G p n r m := by
  have mt := h.le
  have tn := d.le
  have inside : moving G q t ⊆ front q t := moving_front h.path d.pos
  have far {a : ℕ} (ta : t < a) (ha : Hits G (r a) (front r m)) :
      Hits G (q a) (moving G q t) := by
    rw [h.reach.fixed ta.le] at ha
    obtain ⟨y,hy,e⟩ := ha
    exact ⟨y,h.inner hy,e⟩
  refine ⟨d.path,h.reach.extend tn d.reach,h.pos,mt.trans tn,h.free,?_,?_⟩
  · intro j mj jn hit
    rcases le_or_gt j t with jt | tj
    · obtain ⟨gap,en,miss⟩ := h.later j mj jt hit
      exact ⟨gap,d.reach.lift_moving tn en,miss⟩
    obtain ⟨gap,en,miss,_⟩ := d.contact tj jn (far tj hit)
    rw [h.reach.fixed gap.le]
    refine ⟨mt.trans_lt gap,en,?_⟩
    rintro ⟨y,hy,e⟩
    exact miss ⟨y,inside (h.inner hy),e⟩
  intro i j mi ij jn hit₁ hit₂
  rcases le_or_gt j t with jt | tj
  · exact h.pair i j mi ij jt hit₁ hit₂
  obtain ⟨gap,_,miss,sep⟩ := d.contact tj jn (far tj hit₂)
  rw [h.reach.fixed gap.le]
  rcases le_or_gt i t with it | ti
  · have en := (h.later i mi it hit₁).2.1
    exact fun e => miss ⟨_,inside en,e.symm⟩
  rw [h.reach.fixed (by omega : t ≤ i-1)]
  exact sep i ti ij (far ti hit₁)

end ColorMark

/-- Choose a locally exposable first interval of any color attained by
    a reachable endpoint, provided adjacent reachable endpoints agree. -/
theorem choose_color (hp : Line G p n) (hn : 0 < n)
    (agree : ∀ x ∈ moving G p n, ∀ y ∈ moving G p n, G.Adj x y → f x = f y)
    (used : ∃ x ∈ moving G p n, f x = c) :
    ∃ q t, ∃ a : ShortHead G p n q t, ∀ x ∈ a.D, f x = c := by
  obtain ⟨q,t,d⟩ := ColorMark.select hp hn agree used
  obtain ⟨r,m,h⟩ := ShortHead.choose (line_part d.line d.le) d.pos
  refine ⟨r,m,d.lift h,?_⟩
  intro x hx
  exact d.color _ (moving_front h.path d.pos (h.inner hx))

end Wow199.ShortHead
