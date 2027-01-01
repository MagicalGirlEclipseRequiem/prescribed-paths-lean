import PrescribedPaths.ShortHead
import PrescribedPaths.WideCross

/- AlphaOneGame -/
section
/- Keep five runs in their order, starting from the moving end. Runs
   not selected may occur between them. Three of the five are marked
   on one side. At least three of the four cuts after the second through
   fifth runs must be available. A right mark forbids the cut after
   its own run. A cut reverses both the order and the marks of the runs
   through the cut. -/

namespace Wow199.Alpha.One

inductive Sign
  | plain
  | left
  | right

namespace Sign

def flip : Sign → Sign
  | plain => plain
  | left => right
  | right => left

def marked : Sign → ℕ
  | plain => 0
  | left => 1
  | right => 1

def openSide : Sign → Bool
  | right => false
  | _ => true

theorem allowed {x : Sign} (h : x ≠ right) : x.openSide = true := by
  cases x <;> first | rfl | exact (h rfl).elim

end Sign

def Three (a b c d : Prop) : Prop :=
  (a ∨ b) ∧ (a ∨ c) ∧ (a ∨ d) ∧ (b ∨ c) ∧ (b ∨ d) ∧ (c ∨ d)

theorem Three.map {a b c d a' b' c' d' : Prop} (h : Three a b c d)
    (fa : a → a') (fb : b → b') (fc : c → c') (fd : d → d') : Three a' b' c' d' := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  exact ⟨ab.imp fa fb,ac.imp fa fc,ad.imp fa fd,bc.imp fb fc,bd.imp fb fd,cd.imp fc fd⟩

def Rule (P : Sign → Sign → Sign → Sign → Sign → Prop) : Prop :=
  ∀ a b c d e, P a b c d e →
    Three (b ≠ .right ∧ P b.flip a.flip c d e)
      (c ≠ .right ∧ P c.flip b.flip a.flip d e)
      (d ≠ .right ∧ P d.flip c.flip b.flip a.flip e)
      (e ≠ .right ∧ P e.flip d.flip c.flip b.flip a.flip)

def three (a b c d : Bool) : Bool :=
  if a then (if b then c || d else c && d) else b && c && d

theorem Three.test {a b c d : Bool} (h : Three (a = true) (b = true) (c = true) (d = true)) :
    three a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Three,three]

/-- A necessary condition after a given number of rounds. -/
def survives : ℕ → Sign → Sign → Sign → Sign → Sign → Bool
  | 0, _, _, _, _, _ => true
  | n+1, a, b, c, d, e =>
    three (b.openSide && survives n b.flip a.flip c d e)
      (c.openSide && survives n c.flip b.flip a.flip d e)
      (d.openSide && survives n d.flip c.flip b.flip a.flip e)
      (e.openSide && survives n e.flip d.flip c.flip b.flip a.flip)

theorem Rule.survive {P : Sign → Sign → Sign → Sign → Sign → Prop}
    (rule : Rule P) (n : ℕ) {a b c d e : Sign} (h : P a b c d e) :
    survives n a b c d e = true := by
  induction n generalizing a b c d e with
  | zero => rfl
  | succ n ih =>
    rw [survives]
    exact Three.test ((rule a b c d e h).map
      (fun s => by rw [Sign.allowed s.1,ih s.2]; rfl)
      (fun s => by rw [Sign.allowed s.1,ih s.2]; rfl)
      (fun s => by rw [Sign.allowed s.1,ih s.2]; rfl)
      (fun s => by rw [Sign.allowed s.1,ih s.2]; rfl))

def weight (a b c d e : Sign) : ℕ :=
  a.marked + b.marked + c.marked + d.marked + e.marked

def check (a b c d e : Sign) : Bool :=
  if weight a b c d e = 3 then !(survives 5 a b c d e) else true

private theorem test (a b c d e : Sign) : check a b c d e = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem Rule.exclude {P : Sign → Sign → Sign → Sign → Sign → Prop}
    (rule : Rule P) {a b c d e : Sign} (h : P a b c d e) (w : weight a b c d e = 3) : False := by
  have ok := test a b c d e
  rw [check,ite_eq_left w,rule.survive 5 h] at ok
  contradiction

end Wow199.Alpha.One

end

/- AlphaOneTiles -/
section
/- The end at index n stays fixed. A run occupies [a,b), with the
   separator b a candidate pivot. We never need to identify a single
   inaccessible tip throughout all the orderings. The mark on a side
   records that if that tip is reachable then so is the opposite tip.
   For a run with an inaccessible vertex this rules out exposing the
   marked side, by the filling lemma. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha.One

variable {V : Type} {G : SimpleGraph V} {p q r s : ℕ → V}
  {a b c i j l n t k : ℕ} {S E R Y : Finset V} {x w z : V} {u : Sign}

structure Span (q : ℕ → V) (n : ℕ) (S : Finset V) (a b : ℕ) : Prop where
  left : a = 0 ∨ q (a-1) ∈ S
  lt : a < b
  le : b ≤ n
  endS : q b ∈ S
  inside : ∀ i, a ≤ i → i < b → q i ∉ S

def Bad (q : ℕ → V) (E : Finset V) (a b : ℕ) : Prop :=
  ∃ i, a ≤ i ∧ i < b ∧ q i ∉ E

def Tag (q : ℕ → V) (E : Finset V) (a b : ℕ) : Sign → Prop
  | .plain => True
  | .left => Bad q E a b ∧ (q a ∈ E → q (b-1) ∈ E)
  | .right => Bad q E a b ∧ (q (b-1) ∈ E → q a ∈ E)

structure Tile (q : ℕ → V) (n : ℕ) (S E : Finset V) (a b : ℕ) (u : Sign) : Prop
    extends Span q n S a b where
  tag : Tag q E a b u

theorem Span.earlier (h : Span q n S a b) (hj : j < b) (sj : q j ∈ S) : j < a :=
  lt_of_not_ge fun aj => h.inside _ aj hj sj

theorem Span.order (h : Span q n S a b) (h' : Span q n S i j) (bj : b < j) : a < i :=
  h.lt.trans (h'.earlier bj h.endS)

theorem Span.turn (h : Span q n S a b) (bj : b ≤ j) (jn : j ≤ n) (sj : q j ∈ S) :
    Span (Wow190.turn q j) n S (j-b) (j-a) := by
  have ab := h.lt
  refine ⟨?_,by omega,by omega,?_,?_⟩
  · rcases bj.eq_or_lt with rfl | lt
    · exact .inl (Nat.sub_self _)
    right
    rw [Wow190.turn,ite_eq_left (by omega),show j-1-(j-b-1) = b by omega]
    exact h.endS
  · rcases h.left with rfl | ha
    · simpa [Wow190.turn] using sj
    by_cases az : a = 0
    · simpa [Wow190.turn,az] using sj
    rw [Wow190.turn,ite_eq_left (by omega),show j-1-(j-a) = a-1 by omega]
    exact ha
  intro i hi hi'
  rw [Wow190.turn,ite_eq_left (by omega)]
  exact h.inside _ (by omega) (by omega)

theorem Tile.reverse (h : Tile q n S E a b u) (bj : b ≤ j) (jn : j ≤ n) (sj : q j ∈ S) :
    Tile (turn q j) n S E (j-b) (j-a) u.flip := by
  have ab := h.lt
  have left : turn q j (j-b) = q (b-1) := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-b) = b-1 by omega]
  have right : turn q j (j-a-1) = q a := by
    rw [turn,ite_eq_left (by omega),show j-1-(j-a-1) = a by omega]
  have bad : Bad q E a b → Bad (turn q j) E (j-b) (j-a) := by
    rintro ⟨i,ai,ib,off⟩
    refine ⟨j-1-i,by omega,by omega,?_⟩
    rw [turn,ite_eq_left (by omega),show j-1-(j-1-i) = i by omega]
    exact off
  refine ⟨h.toSpan.turn bj jn sj,?_⟩
  cases u with
  | plain => trivial
  | left =>
    change Bad _ _ _ _ ∧ (turn q j (j-a-1) ∈ E → turn q j (j-b) ∈ E)
    rw [right,left]
    exact ⟨bad h.tag.1,h.tag.2⟩
  | right =>
    change Bad _ _ _ _ ∧ (turn q j (j-b) ∈ E → turn q j (j-a-1) ∈ E)
    rw [right,left]
    exact ⟨bad h.tag.1,h.tag.2⟩

theorem Tile.keep (h : Tile q n S E a b u) (fix : ∀ i, a-1 ≤ i → r i = q i) :
    Tile r n S E a b u := by
  have ab := h.lt
  have left : a = 0 ∨ r (a-1) ∈ S := by rw [fix _ le_rfl]; exact h.left
  have bad : Bad q E a b → Bad r E a b := by
    rintro ⟨i,ai,ib,off⟩
    exact ⟨i,ai,ib,by rwa [fix _ (by omega)]⟩
  refine ⟨⟨left,ab,h.le,by rw [fix _ (by omega)]; exact h.endS,?_⟩,?_⟩
  · intro i ai ib
    rw [fix i (by omega)]
    exact h.inside i ai ib
  cases u with
  | plain => trivial
  | left =>
    change Bad _ _ _ _ ∧ (r a ∈ E → r (b-1) ∈ E)
    rw [fix a (by omega),fix (b-1) (by omega)]
    exact ⟨bad h.tag.1,h.tag.2⟩
  | right =>
    change Bad _ _ _ _ ∧ (r (b-1) ∈ E → r a ∈ E)
    rw [fix a (by omega),fix (b-1) (by omega)]
    exact ⟨bad h.tag.1,h.tag.2⟩

/-- Preparatory rotations may change the first run but keep every
    position from the first separator onward. -/
def Locked (q s : ℕ → V) (S : Finset V) : Prop :=
  ∀ i, q i ∈ S → ∀ j, i ≤ j → s j = q j

def Can (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (S : Finset V) (j : ℕ) : Prop :=
  ∃ s, Reach G p n s ∧ Locked q s S ∧ G.Adj (s 0) (s j)

variable [Fintype V] [DecidableEq V]

theorem first_allowed (d : Quiet G w p n k R S Y x z) (h : Reach G p n q)
    (hx : q n = x) (g : Tile q n S (ends G p n) 0 b u) : u ≠ .left := by
  rintro rfl
  obtain ⟨⟨i,_,hi,off⟩,imp⟩ := (show Bad q (ends G p n) 0 b ∧
    (q 0 ∈ ends G p n → q (b-1) ∈ ends G p n) from g.tag)
  exact off (d.fill h hx g.le g.endS (fun j hj => g.inside j (Nat.zero_le _) hj)
    (by omega) (imp h.first) (by omega))

theorem Tile.adjust (g : Tile q n S (ends G p n) a b u)
    (d : Quiet G w p n k R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hs : Reach G p n s) (fix : Locked q s S) : Tile s n S (ends G p n) a b u := by
  rcases g.left with rfl | prev
  · have eq := fix b g.endS
    have ln := g.le
    have old := h.line d.board.path.toLine
    have new := hs.line d.board.path.toLine
    have span : Span s n S 0 b := by
      refine ⟨.inl rfl,g.lt,ln,by rw [eq _ le_rfl]; exact g.endS,?_⟩
      intro i hi ib st
      obtain ⟨j,jn,ej⟩ := h.same.mpr (hs.same.mp (show On s n (s i) from ⟨i,by omega,rfl⟩))
      have sj : q j ∈ S := by rwa [ej]
      have ji := new.inj jn (by omega) ((fix _ sj j le_rfl).trans ej)
      exact g.inside j (Nat.zero_le _) (by omega) sj
    refine ⟨span,?_⟩
    cases u with
    | plain => trivial
    | left => exact (first_allowed d h hx g rfl).elim
    | right =>
      obtain ⟨i,hi,ib,off⟩ := (show Bad q (ends G p n) 0 b from g.tag.1)
      obtain ⟨j,jn,ej⟩ := hs.same.mpr (h.same.mp (show On q n (q i) from ⟨i,by omega,rfl⟩))
      have jb : j < b := by
        by_contra! bj
        have := old.inj jn (by omega) ((eq j bj).symm.trans ej)
        omega
      exact ⟨⟨j,Nat.zero_le _,jb,by rwa [ej]⟩,fun _ => hs.first⟩
  exact g.keep (fix _ prev)

/-- A usable pivot reverses every selected run through its position
    and keeps all selected runs further along the line. -/
theorem Can.act (m : Can G p q n S j) (d : Quiet G w p n k R S Y x z)
    (h : Reach G p n q) (hx : q n = x) (jn : j ≤ n) (sj : q j ∈ S) :
    ∃ r, Reach G p n r ∧ r n = x ∧
      (∀ ⦃a b u⦄, Tile q n S (ends G p n) a b u → b ≤ j →
        Tile r n S (ends G p n) (j-b) (j-a) u.flip) ∧
      (∀ ⦃a b u⦄, Tile q n S (ends G p n) a b u → j < b →
        Tile r n S (ends G p n) a b u) := by
  obtain ⟨s,hs,fix,e⟩ := m
  have ss : s j ∈ S := by rwa [fix _ sj _ le_rfl]
  refine ⟨_,hs.rotate jn e,?_,?_,?_⟩
  · rw [turn,ite_eq_right (by omega),fix _ sj _ jn,hx]
  · intro a b u tile bj
    exact (tile.adjust d h hx hs fix).reverse bj jn ss
  intro a b u tile jb
  have ja := tile.toSpan.earlier jb sj
  apply tile.keep
  intro i hi
  rw [turn,ite_eq_right (by omega),fix _ sj _ (by omega)]

/-- If two distinct later pivots both failed, the movable initial
    segment would be separated from the omitted vertices by at most
    k-1 vertices. This counts the next vertex of the segment even when
    it is itself the nearest separator. -/
theorem alternatives (d : Quiet G w p n (k+1) R S Y x z)
    (h : Reach G p n q) (hx : q n = x) (hs : CutBound G k)
    (ti : t < i) (ij : i < j) (jn : j ≤ n)
    (st : q t ∈ S) (si : q i ∈ S) (sj : q j ∈ S) :
    Can G p q n S i ∨ Can G p q n S j := by
  have b := d.board.reach h
  have hex : ∃ l, q l ∈ S := ⟨t,st⟩
  let l := Nat.find hex
  have sl : q l ∈ S := Nat.find_spec hex
  have lt : l ≤ t := Nat.find_min' hex st
  have ln : l ≤ n := by omega
  obtain ⟨m,ml,expose,stop⟩ := d.mobile h hx ln sl (fun _ u => Nat.find_min hex u)
  by_contra no
  have avoid {a u : ℕ} (am : a ≤ m) (later : i = u ∨ j = u) : ¬G.Adj (q a) (q u) := by
    intro e
    obtain ⟨r,hr,er,fix⟩ := expose a am
    have lock : Locked q r S := by
      intro c sc v cv
      have lc : l ≤ c := Nat.find_min' hex sc
      exact fix v (by omega)
    have can : Can G p q n S u :=
      ⟨r,hr,lock,by rwa [er,fix u (by omega)]⟩
    rcases later with rfl | rfl
    · exact no (.inl can)
    exact no (.inr can)
  let W := (range (m+1)).image q
  let B := ((S.erase (q l)).erase (q i)).erase (q j)
  let C := insert (q (m+1)) B
  have into : B ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans (erase_subset ..))
  have i' : q i ∈ S.erase (q l) :=
    mem_erase.mpr ⟨b.path.ne (by omega) ln (by omega),si⟩
  have j' : q j ∈ (S.erase (q l)).erase (q i) := mem_erase.mpr
    ⟨b.path.ne jn (by omega) (by omega),mem_erase.mpr ⟨b.path.ne jn ln (by omega),sj⟩⟩
  have small : C.card < k := by
    have bound := card_insert_le (q (m+1)) B
    have card : B.card = k+1-1-1-1 := by
      unfold B
      rw [card_erase_of_mem j',card_erase_of_mem i',card_erase_of_mem sl,b.size]
    have := b.four
    unfold C
    omega
  apply small.not_ge
  apply hs
  obtain ⟨v,hv⟩ := b.sides.exterior
  have off := b.missed v hv
  have first : q 0 ∈ W := mem_image_of_mem _ (mem_range.mpr (by omega))
  have vW : v ∉ W := by
    intro h'
    obtain ⟨a,ha,eq⟩ := mem_image.mp h'
    have := mem_range.mp ha
    exact off ⟨a,by omega,eq⟩
  have firstC : q 0 ∉ C := by
    intro h'
    rcases mem_insert.mp h' with eq | h'
    · exact b.path.ne (Nat.zero_le _) (by omega) (by omega) eq
    exact b.first (into h')
  have vC : v ∉ C := by
    intro h'
    rcases mem_insert.mp h' with eq | h'
    · exact off ⟨m+1,by omega,eq.symm⟩
    exact off (b.onPath _ (into h'))
  refine closed_cut first vW firstC vC ?_
  intro y hy z e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  have am : a ≤ m := Nat.le_of_lt_succ (mem_range.mp ha)
  obtain ⟨r,hr,er,_⟩ := expose a am
  have en : q a ∈ ends G p n := er ▸ hr.first
  have on : On q n z := h.same.mpr (hr.same.mp ((d.board.reach hr).path.head_on
    (show G.Adj (r 0) z by rwa [er])))
  obtain ⟨u,un,rfl⟩ := on
  by_cases um : u ≤ m
  · exact .inl (mem_image_of_mem _ (mem_range.mpr (by omega)))
  by_cases eq : u = m+1
  · subst u
    exact .inr (mem_insert_self ..)
  have lu : l < u := lt_of_not_ge (fun le => stop _ am _ (by omega) le e)
  have su : q u ∈ S := by_contra (fun o => d.across h en un (by omega) lu sl o e)
  have ui : q u ≠ q i := fun eq => avoid am (.inl (b.path.inj un (by omega) eq).symm) e
  have uj : q u ≠ q j := fun eq => avoid am (.inr (b.path.inj un jn eq).symm) e
  exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨uj,mem_erase.mpr
    ⟨ui,mem_erase.mpr ⟨b.path.ne un ln (by omega),su⟩⟩⟩))

end Wow199.Alpha.One

end

/- AlphaOneBoard -/
section
/- A reachable order realizes five signs if those signs can be assigned
   to five runs in increasing order. They need not be consecutive. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha.One

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p q : ℕ → V} {n k : ℕ} {S R Y : Finset V} {x w z : V}

def Lives (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (S : Finset V)
    (x : V) (a b c d e : Sign) : Prop :=
  ∃ q i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ i₅ j₅, Reach G p n q ∧ q n = x ∧
    Tile q n S (ends G p n) i₁ j₁ a ∧ Tile q n S (ends G p n) i₂ j₂ b ∧
    Tile q n S (ends G p n) i₃ j₃ c ∧ Tile q n S (ends G p n) i₄ j₄ d ∧
    Tile q n S (ends G p n) i₅ j₅ e ∧ j₁ < j₂ ∧ j₂ < j₃ ∧ j₃ < j₄ ∧ j₄ < j₅

theorem rule (board : Quiet G w p n (k+1) R S Y x z) (hs : CutBound G k) :
    Rule (Lives G p n S x) := by
  rintro a b c d e ⟨q,i₁,j₁,i₂,j₂,i₃,j₃,i₄,j₄,i₅,j₅,h,hx,A,B,C,D,E,ab,bc,cd,de⟩
  have la := A.toSpan.order B.toSpan ab
  have lb := B.toSpan.order C.toSpan bc
  have lc := C.toSpan.order D.toSpan cd
  have ld := D.toSpan.order E.toSpan de
  have ha := A.lt
  have hb := B.lt
  have hc := C.lt
  have hd := D.lt
  have he := E.lt
  have enough : Three (Can G p q n S j₂) (Can G p q n S j₃)
      (Can G p q n S j₄) (Can G p q n S j₅) :=
    ⟨alternatives board h hx hs ab bc C.le A.endS B.endS C.endS,
     alternatives board h hx hs ab (by omega) D.le A.endS B.endS D.endS,
     alternatives board h hx hs ab (by omega) E.le A.endS B.endS E.endS,
     alternatives board h hx hs (by omega) cd D.le A.endS C.endS D.endS,
     alternatives board h hx hs (by omega) (by omega) E.le A.endS C.endS E.endS,
     alternatives board h hx hs (by omega) de E.le A.endS D.endS E.endS⟩
  apply enough.map
  · intro m
    obtain ⟨r,hr,xr,back,keep⟩ := m.act board h hx B.le B.endS
    have tip := back B le_rfl
    rw [Nat.sub_self] at tip
    have ok : b ≠ .right := by rintro rfl; exact first_allowed board hr xr tip rfl
    exact ⟨ok,r,_,_,_,_,_,_,_,_,_,_,hr,xr,tip,back A ab.le,
      keep C bc,keep D (by omega),keep E (by omega),by omega,by omega,cd,de⟩
  · intro m
    obtain ⟨r,hr,xr,back,keep⟩ := m.act board h hx C.le C.endS
    have tip := back C le_rfl
    rw [Nat.sub_self] at tip
    have ok : c ≠ .right := by rintro rfl; exact first_allowed board hr xr tip rfl
    exact ⟨ok,r,_,_,_,_,_,_,_,_,_,_,hr,xr,tip,back B bc.le,back A (by omega),
      keep D cd,keep E (by omega),by omega,by omega,by omega,de⟩
  · intro m
    obtain ⟨r,hr,xr,back,keep⟩ := m.act board h hx D.le D.endS
    have tip := back D le_rfl
    rw [Nat.sub_self] at tip
    have ok : d ≠ .right := by rintro rfl; exact first_allowed board hr xr tip rfl
    exact ⟨ok,r,_,_,_,_,_,_,_,_,_,_,hr,xr,tip,back C cd.le,back B (by omega),
      back A (by omega),keep E de,by omega,by omega,by omega,by omega⟩
  intro m
  obtain ⟨r,hr,xr,back,_⟩ := m.act board h hx E.le E.endS
  have tip := back E le_rfl
  rw [Nat.sub_self] at tip
  have ok : e ≠ .right := by rintro rfl; exact first_allowed board hr xr tip rfl
  exact ⟨ok,r,_,_,_,_,_,_,_,_,_,_,hr,xr,tip,back D de.le,back C (by omega),
    back B (by omega),back A (by omega),by omega,by omega,by omega,by omega⟩

/-- Every separator ends one of the runs on which the five signs may
    be placed. -/
theorem before_separator (b : Board G w q n k R S Y) {j : ℕ}
    (jn : j ≤ n) (sj : q j ∈ S) : ∃ a, Span q n S a j := by
  classical
  have pos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact b.first sj)
  have prev : q (j-1) ∉ S := by
    intro h
    have := (b.pair (by omega) jn h sj).1
    omega
  have hex : ∃ a, a < j ∧ ∀ i, a ≤ i → i < j → q i ∉ S := by
    refine ⟨j-1,by omega,?_⟩
    intro i le lt
    rw [show i = j-1 by omega]
    exact prev
  obtain ⟨aj,inside⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,?_,aj,jn,sj,inside⟩
  by_cases z : Nat.find hex = 0
  · exact .inl z
  right
  by_contra off
  apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  refine ⟨by omega,?_⟩
  intro i hi ij
  rcases hi.eq_or_lt with rfl | h
  · exact off
  exact inside i (by omega) ij

private theorem peel {F : Finset ℕ} {m : ℕ} (size : F.card = m+1) :
    ∃ i U, F = insert i U ∧ i ∉ U ∧ U.card = m ∧ ∀ j ∈ U, i < j := by
  obtain ⟨i,hi,small⟩ := F.exists_min_image id (card_pos.mp (by omega))
  refine ⟨i,F.erase i,(insert_erase hi).symm,fun hm => (mem_erase.mp hm).1 rfl,?_,?_⟩
  · rw [card_erase_of_mem hi,size,Nat.add_sub_cancel]
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (small j mem) ne.symm

/-- Three defective runs and two other runs suffice for the finite
    obstruction. The two others may be defective as well. -/
theorem no_three (board : Quiet G w p n (k+1) R S Y x z)
    (h : Reach G p n q) (hx : q n = x) (hk : 4 ≤ k) (hs : CutBound G k)
    {K : Finset ℕ} (many : 3 ≤ K.card)
    (bad : ∀ j ∈ K, ∃ a, Span q n S a j ∧ Bad q (ends G p n) a j) : False := by
  have b := board.board.reach h
  let L := (range (n+1)).filter (fun j => q j ∈ S)
  have sub : S ⊆ L.image q := by
    intro s sm
    obtain ⟨j,jn,rfl⟩ := b.onPath s sm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),sm⟩)
  have large : 5 ≤ L.card := by
    have le := (card_le_card sub).trans card_image_le
    rw [b.size] at le
    omega
  obtain ⟨J,jk,jc⟩ := exists_subset_card_eq many
  have jl : J ⊆ L := by
    intro j hj
    obtain ⟨a,sp,_⟩ := bad _ (jk hj)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le sp.le),sp.endS⟩
  obtain ⟨F,jf,fl,fc⟩ := exists_subsuperset_card_eq jl (by omega : J.card ≤ 5) large
  let f := fun j => if j ∈ J then 1 else 0
  have sum : ∑ j ∈ F, f j = 3 := by
    have eq : F.filter (fun j => j ∈ J) = J := by
      ext j
      rw [mem_filter]
      exact ⟨And.right,fun m => ⟨jf m,m⟩⟩
    unfold f
    rw [← sum_filter,eq,sum_const,Nat.nsmul_eq_mul,jc,Nat.mul_one]
  have tile : ∀ j ∈ F, ∃ i u, Tile q n S (ends G p n) i j u ∧ u.marked = f j := by
    intro j hj
    by_cases marked : j ∈ J
    · obtain ⟨i,sp,off⟩ := bad _ (jk marked)
      by_cases e : q i ∈ ends G p n
      · exact ⟨i,.right,⟨sp,off,fun _ => e⟩,by simp [Sign.marked,f,marked]⟩
      exact ⟨i,.left,⟨sp,off,fun hi => (e hi).elim⟩,by simp [Sign.marked,f,marked]⟩
    obtain ⟨jn,sj⟩ := mem_filter.mp (fl hj)
    obtain ⟨i,sp⟩ := before_separator b (Nat.le_of_lt_succ (mem_range.mp jn)) sj
    exact ⟨i,.plain,⟨sp,trivial⟩,by simp [Sign.marked,f,marked]⟩
  obtain ⟨j₁,U,rfl,h₁,cu,l₁⟩ := peel (m := 4) fc
  obtain ⟨j₂,W,rfl,h₂,cw,l₂⟩ := peel (m := 3) cu
  obtain ⟨j₃,Z,rfl,h₃,cz,l₃⟩ := peel (m := 2) cw
  obtain ⟨j₄,Q,rfl,h₄,cq,l₄⟩ := peel (m := 1) cz
  obtain ⟨j₅,rfl⟩ := card_eq_one.mp cq
  rw [sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_insert h₄,sum_singleton] at sum
  obtain ⟨i₁,a,A,wa⟩ := tile j₁ (by simp)
  obtain ⟨i₂,b,B,wb⟩ := tile j₂ (by simp)
  obtain ⟨i₃,c,C,wc⟩ := tile j₃ (by simp)
  obtain ⟨i₄,d,D,wd⟩ := tile j₄ (by simp)
  obtain ⟨i₅,e,E,we⟩ := tile j₅ (by simp)
  have life : Lives G p n S x a b c d e :=
    ⟨q,i₁,j₁,i₂,j₂,i₃,j₃,i₄,j₄,i₅,j₅,h,hx,A,B,C,D,E,l₁ _ (mem_insert_self ..),
      l₂ _ (mem_insert_self ..),l₃ _ (mem_insert_self ..),l₄ _ (mem_singleton_self _)⟩
  apply (rule board hs).exclude life
  rw [weight,wa,wb,wc,wd,we]
  omega

end Wow199.Alpha.One

end

/- AlphaOne -/
section
/- With one more separator than the connectivity parameter, the
   freedom to miss one later pivot still bounds each component by
   three visits. A fourth visit would mark three runs before the
   exceptional final run. -/

open SimpleGraph Finset Wow190
namespace Wow199.Alpha
namespace One

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {S T R Y : Finset V}
  {n k a b i j u : ℕ} {x w z : V}

theorem Span.unique (h : Span q n S a b) (g : Span q n S i b) : a = i := by
  have ab := h.lt
  have ib := g.lt
  rcases lt_trichotomy a i with e | e | e
  · rcases g.left with eq | s
    · omega
    exact (h.inside (i-1) (by omega) (by omega) s).elim
  · exact e
  rcases h.left with eq | s
  · omega
  exact (g.inside (a-1) (by omega) (by omega) s).elim

def insideRun (q : ℕ → V) (a b : ℕ) (v : V) : Prop :=
  ∃ i, a ≤ i ∧ i < b ∧ q i = v

theorem Span.index (g : Span q n S a b) (line : Line G q n) (hi : i ≤ n) :
    insideRun q a b (q i) ↔ a ≤ i ∧ i < b := by
  refine ⟨?_,fun h => ⟨i,h.1,h.2,rfl⟩⟩
  rintro ⟨j,aj,jb,eq⟩
  exact line.inj (jb.le.trans g.le) hi eq ▸ And.intro aj jb

theorem Span.band (g : Span q n S a b) (line : Line G q n) :
    Band q n S (insideRun q a b) := by
  intro i hi off off'
  rw [g.index line hi.le,g.index line hi]
  have lo : i+1 ≠ a := by
    rintro rfl
    rcases g.left with eq | hs
    · omega
    exact off hs
  have up : i+1 ≠ b := by rintro rfl; exact off' g.endS
  omega

variable [Fintype V] [DecidableEq V]

/-- An interval meeting a component which also occurs later contains
    at least one vertex that is not an attainable endpoint. Otherwise
    the entire interval would be closed in the component. -/
theorem Span.defect (g : Span q n S a b) (d : Quiet G w p n k R S Y x z)
    (h : Reach G p n q) (part : Piece G Y T) (ta : q a ∈ T)
    (bu : b ≤ u) (un : u ≤ n) (tu : q u ∈ T) : Bad q (ends G p n) a b := by
  by_contra no
  have board := d.board.reach h
  have step : ∀ v y : (T : Set V), (G.induce (T : Set V)).Adj v y →
      insideRun q a b v.val → insideRun q a b y.val := by
    intro v y e hv
    have en : v.val ∈ ends G p n := by
      obtain ⟨i,ai,ib,eq⟩ := hv
      rw [← eq]
      exact by_contra (fun off => no ⟨i,ai,ib,off⟩)
    have out : y.val ∉ S := Finset.disjoint_left.mp board.sides.left (part.sub y.property)
    exact (d.follows h en out e (g.band board.path.toLine)).2.mp hv
  have ins : insideRun q a b (q u) := WowRadius84.spread part.connected
    (fun y : (T : Set V) => insideRun q a b y.val) step
    ⟨q a,ta⟩ ⟨a,le_rfl,g.lt,rfl⟩ ⟨q u,tu⟩
  exact bu.not_gt ((g.index board.path.toLine un).mp ins).2

omit [Fintype V] in
theorem start_info (board : Board G w q n k R S Y) (hi : i ≤ n) (h : q i ∈ Plus q n S) :
    q i ∉ S ∧ (i = 0 ∨ q (i-1) ∈ S) := by
  refine ⟨Finset.disjoint_left.mp board.sides.left (board.sides.inner h),?_⟩
  rcases mem_insert.mp h with eq | h
  · exact .inl (board.path.inj hi (Nat.zero_le _) eq)
  obtain ⟨r,hr,sr,eq⟩ := ahead.mp h
  rw [← board.path.inj hr hi eq]
  exact .inr sr

/-- Each visit before the last visit to T occupies one of the marked
    runs. Associate to it the first subsequent separator. -/
theorem early_visit (d : Quiet G w p n k R S Y x z)
    (h : Reach G p n q) (part : Piece G Y T) (au : a < u) (un : u ≤ n)
    (ta : q a ∈ Plus q n S ∩ T) (tu : q u ∈ Plus q n S ∩ T) :
    ∃ j, Span q n S a j ∧ Bad q (ends G p n) a j := by
  have board := d.board.reach h
  obtain ⟨off,left⟩ := start_info board (au.le.trans un) (mem_inter.mp ta).1
  have su := (start_info board un (mem_inter.mp tu).1).2.resolve_left (by omega)
  have hex : ∃ j, a ≤ j ∧ q j ∈ S := ⟨u-1,by omega,su⟩
  obtain ⟨aj,sj⟩ := Nat.find_spec hex
  have ju := Nat.find_min' hex (show a ≤ u-1 ∧ q (u-1) ∈ S from ⟨by omega,su⟩)
  have lt : a < Nat.find hex := lt_of_le_of_ne aj (fun eq => off (eq.symm ▸ sj))
  have g : Span q n S a (Nat.find hex) := ⟨left,lt,by omega,sj,
    fun i ai ij si => Nat.find_min hex ij ⟨ai,si⟩⟩
  exact ⟨_,g,g.defect d h part (mem_inter.mp ta).2 (by omega) un (mem_inter.mp tu).2⟩

theorem few (d : Quiet G w p n (k+1) R S Y x z) (h : Reach G p n q) (hx : q n = x)
    (hk : 4 ≤ k) (hs : CutBound G k) (part : Piece G Y T) : (Plus q n S ∩ T).card < 4 := by
  by_contra! many
  have b := d.board.reach h
  let A := (range (n+1)).filter (fun i => q i ∈ Plus q n S ∩ T)
  have sub : Plus q n S ∩ T ⊆ A.image q := by
    intro y hy
    have hon : On q n y := by
      rcases mem_insert.mp (mem_inter.mp hy).1 with rfl | m
      · exact b.path.mem (Nat.zero_le _)
      obtain ⟨i,hi,_,rfl⟩ := ahead.mp m
      exact b.path.mem hi
    obtain ⟨i,hi,rfl⟩ := hon
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hy⟩)
  have wide : 4 ≤ A.card := many.trans ((card_le_card sub).trans card_image_le)
  obtain ⟨u,hu,upper⟩ := A.exists_max_image id (card_pos.mp (by omega))
  have un : u ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu).1)
  have witnesses : ∀ a ∈ A.erase u, ∃ j, Span q n S a j ∧ Bad q (ends G p n) a j := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    have au := lt_of_le_of_ne (show a ≤ u from upper a ha) ne
    exact early_visit d h part au un (mem_filter.mp ha).2 (mem_filter.mp hu).2
  choose! f hf using witnesses
  have inj : Set.InjOn f (A.erase u : Finset ℕ) := by
    intro a ha i hi eq
    have g := (hf _ ha).1
    rw [eq] at g
    exact g.unique (hf _ hi).1
  apply no_three d h hx hk hs (K := (A.erase u).image f)
  · rw [card_image_of_injOn inj,card_erase_of_mem hu]
    omega
  intro j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  exact ⟨a,hf _ ha⟩

end One

/-- A missed component with k+1 neighbors and at most k+3 independent
    vertices on the other side still forces a cross edge in some order. -/
theorem Board.find_cross_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V} {p : ℕ → V} {n k : ℕ} {R S Y : Finset V}
    (d : Board G w p n (k+1) R S Y) (hk : 4 ≤ k)
    (hc : G.Connected) (hs : CutBound G k) (ht : TreeBound G k)
    (h3 : HasThree G (ends G p n)) :
    ∃ q, Board G w q n (k+1) R S Y ∧ Crossing G q n S := by
  by_contra no
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,diff,miss⟩ := h3
  have quiet : Quiet G w p n (k+1) R S Y x z :=
    ⟨d,fun q h e => no ⟨q,d.reach h,e⟩,hx,hz,diff,miss,y,hy,xy,yz⟩
  obtain ⟨r,hr,er⟩ := mem_ends.mp hx
  have h := hr.flip
  have last : rev r n n = x := by simpa [rev] using er
  have b := d.reach h
  obtain ⟨u,hu⟩ := b.sides.exterior
  obtain ⟨H,hH⟩ := b.sides.find_thin (by omega : 0 < k) hs ht
  have c : Configuration G (rev r n) n k u R S Y (Plus (rev r n) n S) H :=
    ⟨b.sides,hu,b.missed,by rw [b.size]; omega,b.onPath,rfl,hH⟩
  have hn := (Sealed.ofLong b.path).pos hc (b.missed _ hu)
  obtain ⟨T,t⟩ := c.joint b.path hn hk hs ht
  exact (One.few quiet h last hk hs t.part).not_ge t.four

end Wow199.Alpha

end

/- OneResult -/
section
/- If at most four independent vertices beyond k are available, every
   missed component is a clique attached to exactly k vertices. -/
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem Configuration.gain_at_next (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (size : S.card = k+1) :
    ∃ A ⊆ Y, Stable G A ∧ k+4 ≤ A.card := by
  by_contra! fail
  have h3 := sealed_three hc (by omega) hs ht (Sealed.ofLong hp) (d.missed u d.outside)
  have b : Alpha.Board G w p n (k+1) R S Y :=
    ⟨hp,by rw [← d.indices]; exact d.toSides,d.missed,d.onPath,size,by omega,
      fun _ h hi => Nat.le_of_lt_succ (fail _ h hi)⟩
  obtain ⟨q,dq,hq⟩ := b.find_cross_one hk hc hs ht h3
  exact dq.no_cross hk hs ht hq

theorem Configuration.tight_at_four (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hc : G.Connected) (hk : 4 ≤ k) (hs : CutBound G k)
    (ht : TreeBound G k) (ha : ∀ A, Stable G A → A.card ≤ k+4) :
    K3.Clique G R ∧ S.card = k ∧ K3.independenceNumber G Y = k+3 ∧
    K3.independenceNumber G univ = k+4 ∧
    K3.independenceNumber G (univ \ block p 0 n) ≤ 3 := by
  obtain ⟨cl,sz,b⟩ := d.omitted_at_four hp hc hk hs ht ha
  have lo := d.wide
  have exact_size : S.card = k := by
    by_contra ne
    obtain ⟨A,sub,hi,h⟩ := d.gain_at_next hp hc hk hs ht (by omega)
    have := b _ sub hi
    omega
  obtain ⟨A,sub,hi,h⟩ := d.gain_at_minimum hp hc hk hs ht exact_size
  obtain ⟨B,subB,hB,eqB⟩ := maximum_stable G Y
  have inside := le_antisymm (eqB ▸ b B subB hB : K3.independenceNumber G Y ≤ k+3)
    (h.trans (stable_le_independence sub hi))
  obtain ⟨C,hC,h'⟩ := d.four_above hp hc hk hs ht
  obtain ⟨D,_,hD,eqD⟩ := maximum_stable G univ
  have total := le_antisymm (eqD ▸ ha D hD : K3.independenceNumber G univ ≤ k+4)
    (h'.trans (stable_le_independence (subset_univ C) hC))
  have mov := moving_independence hp (d.missed _ d.outside) hs
  have sum := (Sealed.ofLong hp).moving_total hc (d.missed _ d.outside)
  exact ⟨cl,exact_size,inside,total,by omega⟩

end Wow199

end
