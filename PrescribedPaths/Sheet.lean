import PrescribedPaths.SurplusStage

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199.Bank
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {H S R Y I B E : Finset V}
    {x y : V} {k b : ℕ}

/-- Real rows have flag false. A real row may have at most one further
    row. Several components are allowed to contribute to that row. -/
def rows (S E : Finset V) : Finset (V × Bool) :=
  (S ×ˢ {false}) ∪ (E ×ˢ {true})

structure Sheet (V : Type) where
  n : ℕ
  f : Fin n → V × Bool → ℕ
  more : Finset V
  credit : ℕ

namespace Sheet

def wt (p : Sheet V) (x : V × Bool) : ℕ := ∑ i, p.f i x
def gap (p : Sheet V) (x y : V × Bool) : ℕ := ∑ i, Nat.dist (p.f i x) (p.f i y)
def total (p : Sheet V) (S E : Finset V) : ℕ := ∑ i, ∑ r ∈ rows S E, p.f i r
noncomputable def top (p : Sheet V) (k : ℕ) (S E : Finset V) : ℕ :=
  ∑ i, topLoad (rows S E) k (p.f i)
def spread (p : Sheet V) (S E : Finset V) : ℕ := ∑ i, rowSpread (rows S E) (p.f i)

end Sheet

def Extendible (G : SimpleGraph V) (H : Finset V) (x y : V) (a : ℕ) : Prop :=
  ∀ B, Sprout G B → x ∈ B → y ∈ B → Disjoint H B →
    (∀ v ∈ H, ∀ z ∈ B, G.Adj v z → z = x ∨ z = y) →
    ∃ T ⊆ H, Sprout G (B ∪ T) ∧ a ≤ T.card

structure Sound (G : SimpleGraph V) (S H : Finset V) (p : Sheet V) : Prop where
  more : p.more ⊆ S
  zero : ∀ x ∉ p.more, ∀ i, p.f i (x,true) = 0
  charge : ∀ x ∈ S, p.wt (x,false) + p.wt (x,true) ≤ capacity G x H
  single : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Extendible G H x y (p.gap (x,false) (y,false))
  pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Extendible G H x y
    (p.gap (x,false) (y,false) + p.gap (x,true) (y,false) - capacity G y H)

structure Scored (S : Finset V) (k b : ℕ) (p : Sheet V) : Prop where
  limit : p.more.card ≤ p.credit
  score : ∀ E, p.more ⊆ E → E ⊆ S →
    (2*k-1)*k*b + k*p.credit ≤ 2*(k-1)*p.total S E + 2*p.top k S E

/-- A charged tree is large enough to pay a row and is anticomplete
    to every class absent from the combined support at that row. -/
structure Ticket (G : SimpleGraph V) (k : ℕ) (S H : Finset V) (b : ℕ) where
  C : Fin b → Finset V
  z : V → Fin b → ℕ
  E : Finset V
  classes : Budget.Classes G H C
  sub : E ⊆ S
  size : E.card ≤ b
  zero : ∀ x ∉ E, ∀ j, z x j = 0
  quota : ∀ j, k ≤ (piecesAt G (C j) S).card + ∑ x ∈ E, z x j
  tree : ∀ x ∈ S, ∃ A ⊆ H, Sprout G (insert x A) ∧
    Budget.demand G C x + (∑ j, z x j) ≤ A.card ∧
    ∀ j, ¬Hits G x (C j) → z x j = 0 → Apart G (C j) A

namespace Ticket

noncomputable def form (t : Ticket G k S H b) : Sheet V where
  n := b
  more := t.E
  credit := b
  f := fun j r => if r.2 then t.z r.1 j else
    if j ∈ Budget.tags G t.C r.1 then 1 else 0

end Ticket

end Wow199.Bank
