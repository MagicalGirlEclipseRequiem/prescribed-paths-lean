import PrescribedPaths.Reduction
import PrescribedPaths.K3.Defs

/- Circuit -/
section
/- Work on a cyclic order with vertices 0 through n. A rotation chooses a
   new cut but does not reverse the order. -/
open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {i j n m : ℕ} {x y z : V}

def Arc (p : ℕ → V) (n : ℕ) (x y : V) : Prop :=
  (∃ i, i < n ∧ p i = x ∧ p (i+1) = y) ∨ (p n = x ∧ p 0 = y)

theorem Arc.on (h : Arc p n x y) : On p n x ∧ On p n y := by
  rcases h with ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨i,hi.le,rfl⟩,i+1,hi,rfl⟩
  exact ⟨⟨n,le_rfl,rfl⟩,0,Nat.zero_le _,rfl⟩

theorem Arc.rev_iff : Arc (rev p n) n x y ↔ Arc p n y x := by
  constructor
  · rintro (⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl ⟨n-(i+1),by omega,rfl,congrArg p (by omega)⟩
    exact .inr (by simp [rev])
  rintro (⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact .inl ⟨n-(i+1),by omega,congrArg p (by omega),congrArg p (by omega)⟩
  exact .inr (by simp [rev])

structure Circuit (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  close : G.Adj (p n) (p 0)

namespace Circuit

theorem arc_adj (h : Circuit G p n) (e : Arc p n x y) : G.Adj x y := by
  rcases e with ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.adj _ hi
  exact h.close

theorem rev (h : Circuit G p n) : Circuit G (Wow190.rev p n) n :=
  ⟨Reach.line (Reach.flip .base) h.toLine,by simpa [Wow190.rev] using h.close.symm⟩

theorem out_eq (h : Circuit G p n) (e : Arc p n x y) (e' : Arc p n x z) : y = z := by
  rcases e with ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases e' with ⟨j,hj,eq,rfl⟩ | ⟨eq,rfl⟩
  · rw [h.inj hj.le hi.le eq]
  · exact (hi.ne (h.inj le_rfl hi.le eq).symm).elim
  · exact (hj.ne (h.inj hj.le le_rfl eq)).elim
  rfl

theorem in_eq (h : Circuit G p n) (e : Arc p n y x) (e' : Arc p n z x) : y = z :=
  h.rev.out_eq (Arc.rev_iff.mpr e) (Arc.rev_iff.mpr e')

theorem next (_h : Circuit G p n) (hx : On p n x) : ∃ y, Arc p n x y := by
  obtain ⟨i,hi,rfl⟩ := hx
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact ⟨_,.inl ⟨_,hlt,rfl,rfl⟩⟩
  exact ⟨_,.inr ⟨rfl,rfl⟩⟩

theorem prev (h : Circuit G p n) (hx : On p n x) : ∃ y, Arc p n y x := by
  obtain ⟨y,hy⟩ := h.rev.next (rev_on.mpr hx)
  exact ⟨y,Arc.rev_iff.mp hy⟩

/-- Open the cycle immediately after a specified vertex. -/
theorem cut (h : Circuit G p n) (hx : On p n x) :
    ∃ q, Circuit G q n ∧ q n = x ∧ (∀ v, On q n v ↔ On p n v) ∧
      ∀ a b, Arc q n a b ↔ Arc p n a b := by
  obtain ⟨i,hi,rfl⟩ := hx
  let f := fun j => if i+j<n then i+j+1 else i+j-n
  let g := fun j => if j ≤ i then n-i+j else j-i-1
  let q := p ∘ f
  have hfn : ∀ j, j ≤ n → f j ≤ n := by
    intro j hj
    unfold f
    split <;> omega
  have hgn : ∀ j, j ≤ n → g j ≤ n := by
    intro j hj
    unfold g
    split <;> omega
  have hfg : ∀ j, j ≤ n → f (g j) = j := by
    intro j hj
    unfold f g
    split_ifs <;> omega
  have hgf : ∀ j, j ≤ n → g (f j) = j := by
    intro j hj
    unfold g f
    split_ifs <;> omega
  have hlast : q n = p i := by
    simp only [q,Function.comp_apply,f,ite_eq_right (by omega : ¬i+n<n),Nat.add_sub_cancel]
  have hwrap : Arc p n (q n) (q 0) := by
    rw [hlast]
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact .inl ⟨i,hlt,rfl,by simp [q,f,hlt]⟩
    exact .inr ⟨rfl,by simp [q,f]⟩
  have hstep (j : ℕ) (hj : j < n) : Arc p n (q j) (q (j+1)) := by
    rcases lt_trichotomy (i+j+1) n with hl | he | hg
    · refine .inl ⟨i+j+1,hl,?_,?_⟩
      · simp [q,f,show i+j<n by omega]
      simp [q,f,← Nat.add_assoc,hl]
    · refine .inr ⟨?_,?_⟩
      · simp [q,f,show i+j<n by omega,he]
      simp [q,f,← Nat.add_assoc,he]
    refine .inl ⟨i+j-n,by omega,?_,?_⟩
    · simp [q,f,show ¬i+j<n by omega]
    simp only [q,Function.comp_apply,f,ite_eq_right (show ¬i+(j+1)<n by omega)]
    exact congrArg p (by omega)
  have hc : Circuit G q n := by
    refine ⟨⟨?_,fun j hj => h.arc_adj (hstep j hj)⟩,h.arc_adj hwrap⟩
    intro j k hj hk e
    have h1 := h.inj (hfn j hj) (hfn k hk) e
    exact (hgf j hj).symm.trans ((congrArg g h1).trans (hgf k hk))
  have hm : ∀ v, On q n v ↔ On p n v := by
    intro v
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,hfn j hj,rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨_,hgn j hj,congrArg p (hfg _ hj)⟩
  have he : ∀ a b, Arc q n a b → Arc p n a b := by
    rintro a b (⟨j,hj,rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hstep _ hj
    exact hwrap
  refine ⟨q,hc,hlast,hm,fun a b => ⟨he a b,?_⟩⟩
  intro e
  obtain ⟨v,hv⟩ := hc.next ((hm a).mpr e.on.1)
  exact h.out_eq (he _ _ hv) e ▸ hv

end Circuit
end Wow199

end

/- Gate -/
section
/- A component H can be left along the base cycle only through S.
   A new path between two points of S is forbidden if it covers the
   cycle and its only extra vertices are in H. -/

open Wow190 SimpleGraph Finset
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V}
  {n m i : ℕ} {x y : V} {S H : Finset V}

structure Gate (G : SimpleGraph V) (p : ℕ → V) (n : ℕ)
    (S H : Finset V) : Prop extends Circuit G p n where
  split : Disjoint H S
  border : ∀ a ∈ H, ∀ b, On p n b → G.Adj a b → b ∈ H ∨ b ∈ S
  blocked : ∀ (q : ℕ → V) (m : ℕ), Line G q m → (∀ z, On p n z → On q m z) →
    (∀ z, On q m z → On p n z ∨ z ∈ H) → q 0 ∈ S → q m ∈ S → False

noncomputable def openers (p : ℕ → V) (n : ℕ) (S H : Finset V) : Finset V := by
  classical
  exact H.filter (fun a => ∃ s ∈ S, Arc p n s a)

theorem mem_openers : x ∈ openers p n S H ↔ x ∈ H ∧ ∃ s ∈ S, Arc p n s x := by
  classical
  rw [openers,mem_filter]

theorem opener_sub : openers p n S H ⊆ H := fun _ hx => (mem_openers.mp hx).1

theorem opener_on (hx : x ∈ openers p n S H) : On p n x := by
  obtain ⟨_,_,_,h⟩ := mem_openers.mp hx
  exact h.on.2

theorem mem_closers : x ∈ openers (rev p n) n S H ↔ x ∈ H ∧ ∃ s ∈ S, Arc p n x s := by
  simp only [mem_openers,Arc.rev_iff]

namespace Gate

theorem reverse (d : Gate G p n S H) : Gate G (rev p n) n S H :=
  ⟨d.toCircuit.rev, d.split, fun a ha b hb => d.border a ha b (rev_on.mp hb),
    fun q m hq h1 h2 => d.blocked q m hq (fun z h => h1 z (rev_on.mpr h))
      (fun z h => (h2 z h).imp_left rev_on.mp)⟩

theorem cut (d : Gate G p n S H) (hx : On p n x) :
    ∃ q, Gate G q n S H ∧ q n = x ∧
      (∀ v, On q n v ↔ On p n v) ∧
      (∀ a b, Arc q n a b ↔ Arc p n a b) ∧
      openers q n S H = openers p n S H ∧
      openers (rev q n) n S H = openers (rev p n) n S H := by
  obtain ⟨q,hq,hx',ho,he⟩ := d.toCircuit.cut hx
  have hg : Gate G q n S H := by
    refine ⟨hq,d.split,fun a ha b hb => d.border a ha b ((ho b).mp hb),?_⟩
    intro r m hr h1 h2
    exact d.blocked r m hr (fun z h => h1 z ((ho z).mpr h))
      (fun z h => (h2 z h).imp_left (ho z).mp)
  refine ⟨q,hg,hx',ho,he,?_,?_⟩
  · ext a
    simp only [mem_openers,he]
  ext a
  simp only [mem_closers,he]

theorem forbid (d : Gate G p n S H) (hq : Reach G p n q)
    (ha : q 0 ∈ S) (hb : q n ∈ S) : False :=
  d.blocked q n (hq.line d.toLine) (fun _ => hq.same.mpr)
    (fun _ h => .inl (hq.same.mp h)) ha hb

end Gate
end Wow199

end

/- GateCount -/
section
open Wow190 SimpleGraph Finset
namespace Wow199.Gate
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V}
  {n m i j : ℕ} {x y s : V} {S H : Finset V}

/-- A run starting before a later separator must end at a vertex of
    the component immediately before a separator. -/
theorem tail_before (d : Gate G p n S H) (hi : p i ∈ H) (hij : i ≤ j)
    (hj : j ≤ n) (hs : p j ∈ S) :
    ∃ t, i ≤ t ∧ t < j ∧ (∀ v, i ≤ v → v ≤ t → p v ∈ H) ∧ p (t+1) ∈ S := by
  induction hij using Nat.decreasingInduction with
  | self => exact (Finset.disjoint_left.mp d.split hi hs).elim
  | of_succ i hij ih =>
    have he := d.adj i (by omega)
    rcases d.border _ hi _ ⟨i+1, by omega, rfl⟩ he with h | h
    · obtain ⟨t,ht,ht',hl,hr⟩ := ih h
      refine ⟨t,by omega,ht',?_,hr⟩
      intro v hv hvt
      rcases eq_or_lt_of_le hv with rfl | hlt
      · exact hi
      exact hl v hlt hvt
    exact ⟨i,le_rfl,hij,fun v hv hv' => (le_antisymm hv hv') ▸ hi,h⟩

theorem opener_position (_d : Gate G p n S H) (h : x ∈ openers p n S H)
    (hne : x ≠ p 0) :
    ∃ j, j < n ∧ p j ∈ S ∧ p (j+1) = x := by
  obtain ⟨_,s,hs,he⟩ := mem_openers.mp h
  rcases he with ⟨i,hi,rfl,rfl⟩ | ⟨_,e⟩
  · exact ⟨i,hi,hs,rfl⟩
  exact (hne e.symm).elim

theorem opener_at (d : Gate G p n S H) (h : x ∈ openers p n S H)
    (hx : p i = x) (hi : i ≤ n) (hp : 0 < i) : p (i-1) ∈ S := by
  obtain ⟨_,s,hs,he⟩ := mem_openers.mp h
  have ha : Arc p n (p (i-1)) x :=
    .inl ⟨i-1,by omega,rfl,by rw [Nat.sub_add_cancel hp,hx]⟩
  exact (d.toCircuit.in_eq he ha) ▸ hs

theorem opener_cut (d : Gate G p n S H) (h : x ∈ openers p n S H) :
    ∃ q, Gate G q n S H ∧ q 0 = x ∧ q n ∈ S ∧
      (∀ v, On q n v ↔ On p n v) ∧ openers q n S H = openers p n S H ∧
      openers (rev q n) n S H = openers (rev p n) n S H := by
  obtain ⟨_,s,hs,he⟩ := mem_openers.mp h
  obtain ⟨q,dq,hq,ho,ha,hl,hr⟩ := d.cut he.on.1
  have hnext : Arc p n s (q 0) := (ha _ _).mp (.inr ⟨hq,rfl⟩)
  exact ⟨q,dq,d.toCircuit.out_eq hnext he,hq.symm ▸ hs,ho,hl,hr⟩

theorem start_le_end_at_cut (d : Gate G p n S H) (hn : p n ∈ S) :
    (openers p n S H).card ≤ (openers (rev p n) n S H).card := by
  classical
  have aux (x) (hx : x ∈ openers p n S H) : ∃ i t : ℕ, i ≤ t ∧ t < n ∧ p i = x ∧
      (∀ v, i ≤ v → v ≤ t → p v ∈ H) ∧ p (t+1) ∈ S := by
    obtain ⟨i,hi,rfl⟩ := opener_on hx
    obtain ⟨t,hit,ht,hseg,hs⟩ := d.tail_before (opener_sub hx) hi le_rfl hn
    exact ⟨i,t,hit,ht,rfl,hseg,hs⟩
  choose! a b hab hb he hl hr using aux
  have ne (x) (hx : x ∈ openers p n S H) (y) (hy : y ∈ openers p n S H)
      (hlt : a x < a y) (ht : b x = b y) : False := by
    have h₁ := hab x hx
    have h₂ := hab y hy
    have h₃ := hb y hy
    have hs := d.opener_at hy (he y hy) (by omega) (by omega)
    exact Finset.disjoint_left.mp d.split (hl x hx (a y-1) (by omega) (by omega)) hs
  refine card_le_card_of_injOn (fun x => p (b x)) ?_ ?_
  · intro x hx
    exact mem_closers.mpr ⟨hl x hx _ (hab x hx) le_rfl,_,hr x hx,
      .inl ⟨_,hb x hx,rfl,rfl⟩⟩
  intro x hx y hy hxy
  have ht : b x = b y := d.inj (hb x hx).le (hb y hy).le hxy
  rcases lt_trichotomy (a x) (a y) with h | h | h
  · exact (ne x hx y hy h ht).elim
  · exact (he x hx).symm.trans ((congrArg p h).trans (he y hy))
  exact (ne y hy x hx h ht.symm).elim

theorem start_le_end (d : Gate G p n S H) :
    (openers p n S H).card ≤ (openers (rev p n) n S H).card := by
  by_cases h : (openers p n S H).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨q,dq,_,hn,_,hl,hr⟩ := d.opener_cut hx
    rw [← hl,← hr]
    exact dq.start_le_end_at_cut hn
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem equal_tips (d : Gate G p n S H) :
    (openers (rev p n) n S H).card = (openers p n S H).card := by
  have hr := d.reverse.start_le_end
  have he : openers (rev (rev p n) n) n S H = openers p n S H := by
    ext v
    simp only [mem_openers,Arc.rev_iff]
  rw [he] at hr
  exact le_antisymm hr d.start_le_end

end Wow199.Gate

end

/- GateTurn -/
section
open Wow190 SimpleGraph Finset
namespace Wow199.Gate
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V}
  {n m i j : ℕ} {x y z : V} {S H : Finset V}

theorem independent (d : Gate G p n S H) : Stable G (openers p n S H) := by
  intro x hx y hy e
  obtain ⟨q,dq,rfl,he,_,ho,_⟩ := d.opener_cut hx
  obtain ⟨i,hi,hs,rfl⟩ := dq.opener_position (ho.symm ▸ hy) e.ne.symm
  have h : Reach G q n (turn q (i+1)) := .rotate .base hi e
  apply dq.forbid h
  · simpa [turn] using hs
  simpa [turn,Nat.not_lt.mpr hi] using he

private theorem add_before (h : Line G p n) (e : G.Adj x (p 0)) (ho : ¬On p n x) :
    ∃ q, Line G q (n+1) ∧ q 0 = x ∧ (∀ i, q (i+1) = p i) ∧
      ∀ z, On q (n+1) z ↔ z = x ∨ On p n z := by
  let q := fun i => if i = 0 then x else p (i-1)
  have h0 : q 0 = x := rfl
  have h1 (i : ℕ) : q (i+1) = p i := by simp [q]
  refine ⟨q,⟨?_,?_⟩,h0,h1,?_⟩
  · intro a b ha hb he
    cases a <;> cases b
    · rfl
    · rw [h0,h1] at he
      exact (ho ⟨_,by omega,he.symm⟩).elim
    · rw [h0,h1] at he
      exact (ho ⟨_,by omega,he⟩).elim
    rw [h1,h1] at he
    exact congrArg Nat.succ (h.inj (by omega) (by omega) he)
  · intro i hi
    rw [h1]
    cases i with
    | zero => exact e
    | succ j => rw [h1]; exact h.adj j (by omega)
  intro z
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact .inl h0
    | succ j => exact .inr ⟨j,by omega,(h1 j).symm⟩
  rintro (rfl | ⟨i,hi,rfl⟩)
  · exact ⟨0,Nat.zero_le _,h0⟩
  exact ⟨i+1,by omega,h1 i⟩

/-- Two starts cannot be connected through an unused vertex. -/
theorem shared_on (d : Gate G p n S H) (hx : x ∈ H)
    (hy : y ∈ openers p n S H) (hz : z ∈ openers p n S H)
    (hne : y ≠ z) (ey : G.Adj x y) (ez : G.Adj x z) : On p n x := by
  by_contra h
  obtain ⟨q,dq,hq,he,ho,hl,_⟩ := d.opener_cut hy
  obtain ⟨i,hi,hs,hz'⟩ := dq.opener_position (hl.symm ▸ hz)
    (fun e => hne (hq.symm.trans e.symm))
  obtain ⟨r,hr,h0,h1,hm⟩ := add_before dq.toLine (hq.symm ▸ ey) (mt (ho x).mp h)
  have e : G.Adj (r 0) (r (i+2)) := by rwa [h0,h1,hz']
  have t : Reach G r (n+1) (turn r (i+2)) := .rotate .base (by omega) e
  apply dq.blocked _ _ (t.line hr)
  · intro v hv
    exact t.same.mpr ((hm v).mpr (.inr hv))
  · intro v hv
    rcases (hm v).mp (t.same.mp hv) with rfl | hh
    · exact .inr hx
    exact .inl hh
  · simpa [turn,h1] using hs
  simpa [turn,show ¬ n+1 < i+2 by omega,h1] using he

/-- After a turn reaches a separator at its first end, a second turn at
    the other end cannot expose another separator. -/
theorem no_second_turn (d : Gate G p n S H) (h : Reach G p n q)
    (hs : q 0 ∈ S) (hi : i < n) (ht : q (i+1) ∈ S) : ¬ G.Adj (q n) (q i) := by
  intro e
  have edge : G.Adj (rev q n 0) (rev q n (n-i)) := by
    simpa [rev,Nat.sub_sub_self hi.le] using e
  have hr := h.flip.rotate (Nat.sub_le _ _) edge
  apply d.forbid hr
  · simpa only [turn,ite_eq_left (by omega : 0 < n-i),Nat.sub_zero,rev,
      show n-(n-i-1)=i+1 by omega] using ht
  simpa [turn,rev,show ¬ n < n-i by omega] using hs

/-- When x is the final vertex of the opened cycle, its successor is
    the initial vertex. If x sees every tip in the component, then its
    successor misses every start as soon as two runs are present. -/
theorem successor_free (d : Gate G p n S H)
    (hx : p n ∈ H)
    (hl : ∀ a ∈ openers p n S H, G.Adj (p n) a)
    (hr : ∀ a ∈ openers (rev p n) n S H, G.Adj (p n) a)
    (hb : 2 ≤ (openers p n S H).card)
    (hy : y ∈ openers p n S H) : ¬G.Adj (p 0) y := by
  intro e
  have hi : p n ∉ S := Finset.disjoint_left.mp d.split hx
  have hno (v) (hv : v ∈ openers p n S H) : v ≠ p 0 := by
    intro he
    obtain ⟨_,s,hs,he'⟩ := mem_openers.mp hv
    exact hi ((d.toCircuit.in_eq he' (.inr ⟨rfl,he.symm⟩)) ▸ hs)
  obtain ⟨j,hj,hjs,rfl⟩ := d.opener_position hy (hno _ hy)
  have hq : Reach G p n (turn p (j+1)) := .rotate .base hj e
  have hstart : turn p (j+1) 0 ∈ S := by simpa [turn] using hjs
  have hend : turn p (j+1) n = p n := by simp [turn,Nat.not_lt.mpr hj]
  obtain ⟨v,hv,hne⟩ := exists_mem_ne hb (p (j+1))
  obtain ⟨i,hii,his,rfl⟩ := d.opener_position hv (hno _ hv)
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (by rw [h])) with hij | hij
  · have h1 : turn p (j+1) (j-i-1) = p (i+1) := by
      rw [turn,ite_eq_left (by omega),show j+1-1-(j-i-1)=i+1 by omega]
    have h2 : turn p (j+1) (j-i-1+1) = p i := by
      rw [turn,ite_eq_left (by omega),show j+1-1-(j-i-1+1)=i by omega]
    exact d.no_second_turn hq hstart (by omega : j-i-1 < n)
      (h2.symm ▸ his) (by rw [hend,h1]; exact hl _ hv)
  obtain ⟨t,ht,ht',hseg,hs⟩ := d.tail_before (opener_sub hy) hij hii.le his
  have htip : p t ∈ openers (rev p n) n S H :=
    mem_closers.mpr ⟨hseg _ ht le_rfl, _,hs,.inl ⟨_,by omega,rfl,rfl⟩⟩
  apply d.no_second_turn hq hstart (by omega : t < n)
  · rwa [turn,ite_eq_right (by omega)]
  rw [hend,turn,ite_eq_right (by omega)]
  exact hr _ htip

end Wow199.Gate

end

/- GateGain -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n : ℕ}
  {x y : V} {S H : Finset V}

/-- A vertex that sees both tip sets forces an independent set larger
    than the number of runs. The witness is its successor together with
    all the starts. -/
theorem Gate.gain (d : Gate G p n S H) (hx : x ∈ H)
    (hl : ∀ a ∈ openers p n S H, G.Adj x a)
    (hr : ∀ a ∈ openers (rev p n) n S H, G.Adj x a)
    (hb : 2 ≤ (openers p n S H).card) :
    ∃ A ⊆ H, Stable G A ∧ (openers p n S H).card + 1 ≤ A.card := by
  classical
  obtain ⟨a,ha,b,hb',hne⟩ := one_lt_card.mp hb
  obtain ⟨q,dq,hq,_,_,h1,h2⟩ := d.cut (d.shared_on hx ha hb' hne (hl _ ha) (hl _ hb'))
  rw [← hq, ← h1] at hl
  rw [← hq, ← h2] at hr
  rw [← h1] at hb ⊢
  rw [← hq] at hx
  have hu : q 0 ∈ H := by
    rcases dq.border (q n) hx (q 0) ⟨0,Nat.zero_le _,rfl⟩ dq.close with h | h
    · exact h
    exact ((hr _ (mem_closers.mpr ⟨hx,_,h,.inr ⟨rfl,rfl⟩⟩)).ne rfl).elim
  have ho : q 0 ∉ openers q n S H := by
    intro h
    obtain ⟨_,s,hs,he⟩ := mem_openers.mp h
    have eq := dq.toCircuit.in_eq he (.inr ⟨rfl,rfl⟩)
    exact Finset.disjoint_left.mp dq.split hx (eq ▸ hs)
  have free := fun y hy => dq.successor_free hx hl hr hb (y := y) hy
  refine ⟨insert (q 0) (openers q n S H), insert_subset hu opener_sub, ?_,
    (card_insert_of_notMem ho).ge⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact e.ne rfl
  · exact free _ hb e
  · exact free _ ha e.symm
  exact dq.independent _ ha _ hb e

theorem some_stable [DecidableEq V] {A : Finset V} :
    Stable (K3.plus G) (A.image some) ↔ Stable G A := by
  constructor
  · intro h a ha b hb e
    exact h _ (mem_image_of_mem some ha) _ (mem_image_of_mem some hb) e
  intro h a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact h x hx y hy

theorem take_some [DecidableEq V] {A : Finset (Option V)} (h : A ⊆ H.image some) :
    ∃ B ⊆ H, A = B.image some ∧ A.card = B.card := by
  let B := H.filter fun x => some x ∈ A
  have he : A = B.image some := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (h ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,ha⟩ : x ∈ B)
    intro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  exact ⟨B,filter_subset _ _,he,by rw [he,card_image_of_injective _ (Option.some_injective V)]⟩

end Wow199

end
