import PrescribedPaths.Layout

/- Ready -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

def lastIn (l : Loom G H S b) (m : Fin b → ℕ) (j : Fin b) := l.f j (m j + 1)

def Opens (l : Loom G H S b) (m : Fin b → ℕ) (j : Fin b) (x : V) : Prop :=
  ∃ p : Shift l m j x, p.free

structure Ready (l : Loom G H S b) (m : Fin b → ℕ) : Prop where
  valid : l.allows m
  bound : l.tight
  classes : Classes G H (l.top m)
  avail : ∀ i, Nonempty (Shift l m i (lastIn l m i))

def Shift.clear (p : Shift l m j x) : Prop :=
  ∀ i a v, v ∈ p.bin i a → Opens l m j v

def Compatible (p : Shift l m j x) (q : Shift l m h y) : Prop :=
  ∀ i a, (p.bin i a).Nonempty → ¬(q.bin i a).Nonempty

def Separate (l : Loom G H S b) (m : Fin b → ℕ) :=
  ∀ i j, i ≠ j → Disjoint (l.top m i) (l.top m j)

theorem Opens.of_route {U : Finset V} {z : V}
    (sub : l.raw m j ⊆ U) (hU : U ⊆ l.top m j)
    (r : Six.Route G U x z) (e : G.Adj z (l.f j (m j))) : Opens l m j x := by
  refine ⟨⟨U,fun _ _ => ∅,.inr ⟨z,r,e⟩,fun _ _ hn => (not_nonempty_empty hn).elim,
    hU,fun _ _ => empty_subset _,fun _ _ => disjoint_empty_right _,
    fun _ _ _ _ _ => disjoint_empty_left _,fun _ hv => .inl (sub hv)⟩,fun _ _ => rfl⟩

theorem Loom.last_raw (l : Loom G H S b) (hm : l.allows m) (j : Fin b) :
    lastIn l m j ∈ l.raw m j :=
  l.mem_raw.mpr ⟨_,Nat.lt_succ_self _,hm j,rfl⟩

theorem Loom.last_edge (l : Loom G H S b) (hm : l.allows m) (j : Fin b) :
    G.Adj (lastIn l m j) (l.f j (m j)) := ((l.path j).adj _ (hm j)).symm

theorem Loom.raw_path (l : Loom G H S b) (hm : l.allows m) (j : Fin b) :
    Six.Route G (l.raw m j) (l.first j) (lastIn l m j) := by
  have he : l.raw m j = block (l.f j) (m j+1) (l.n j) := by
    ext v
    simp only [l.mem_raw,block,mem_image,mem_Icc,and_assoc]
    rfl
  rw [he]
  exact (block_route (l.path j) (hm j : m j + 1 ≤ l.n j) le_rfl).back

theorem Loom.stay (l : Loom G H S b) (hm : l.allows m) (j : Fin b) :
    Opens l m j (l.first j) :=
  Opens.of_route (Subset.refl _) subset_union_left (l.raw_path hm j) (l.last_edge hm j)

namespace Ready

theorem apart (d : Ready l m) : Separate l m := fun _ _ ne => (d.classes.2.2 _ _ ne).1

theorem member (d : Ready l m) (i : Fin b) : lastIn l m i ∈ l.top m i :=
  mem_union_left _ (l.last_raw d.valid i)

theorem clique (d : Ready l m) (i : Fin b) : K3.Clique G (l.top m i) :=
  d.classes.clique d.bound i

theorem first_free (d : Ready l m) (hx : x ∈ l.top m i) (ne : x ≠ lastIn l m i) :
    Opens l m i x :=
  Opens.of_route subset_union_left (Subset.refl _) (clique_ends (d.clique i) hx (d.member i) ne)
    (l.last_edge d.valid i)

theorem expose (d : Ready l m) (hx : x ∈ l.top m i) :
    ∃ p : Shift l m i x, p.clear := by
  by_cases e : x = lastIn l m i
  · subst x
    obtain ⟨p⟩ := d.avail i
    have he := p.mem (d.member i) (l.away le_rfl d.valid i)
    exact ⟨p,fun j a v hv => d.first_free (p.bin_sub j a hv)
      (fun eq => Finset.disjoint_left.mp (p.sep j a) he (eq ▸ hv))⟩
  obtain ⟨p,hp⟩ := d.first_free hx e
  exact ⟨p,fun j a v hv => (notMem_empty v ((hp j a) ▸ hv)).elim⟩

end Ready

theorem Shift.no_bins (p : Shift l m j x) (h : p.free) : p.clear := by
  intro i a v hv
  rw [h i a] at hv
  simp at hv

theorem Shift.compat_of_free (p : Shift l m j x) (q : Shift l m h y) (f : q.free) :
    Compatible p q := by
  intro i a _ he
  rw [f i a] at he
  exact not_nonempty_empty he

end Wow199.Budget

end

/- ShiftPair -/
section
/- Realize one shift, or a compatible pair of shifts, among otherwise
   unchanged runs. The choices retain the specified tips and all the
   insertion sets, without equating dependent witnesses. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {j h : Fin b} {x y : V}
    {l : Loom G H S b} {m : Fin b → ℕ}

theorem Shift.solo_with (p : Shift l m j x) (hm : l.allows m) (hd : Separate l m) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j}, (∀ i, u.stop i 0 = l.exit i) ∧ u.tip j = x := by
  have pick : ∀ k, ∃ z, ∃ r : Shift l m k z,
      (k = j → z = x) ∧ (k ≠ j → z = l.first k ∧ r.free) := by
    intro k
    by_cases e : k = j
    · subst k
      exact ⟨x,p,fun _ => rfl,fun hn => (hn rfl).elim⟩
    obtain ⟨r,hr⟩ := l.stay hm k
    exact ⟨_,r,fun h => (e h).elim,fun _ => ⟨rfl,hr⟩⟩
  choose X A hj hb using pick
  have only (i : Fin b) (a : ℕ) (k : Fin b) (hn : ((A k).bin i a).Nonempty) :
      k = j := by
    by_contra he
    rw [(hb k he).2 i a] at hn
    exact not_nonempty_empty hn
  have t : Team l m {j} X A :=
    ⟨hm,fun k hk => (hb k (mt mem_singleton.mpr hk)).1,hd,
     fun i a k s hk hs => (only i a k hk).trans (only i a s hs).symm⟩
  obtain ⟨u,ends,_,hu,_,_⟩ := t.layout_with
  exact ⟨u,ends,(hu j).trans (hj j rfl)⟩

theorem Shift.solo (p : Shift l m j x) (hm : l.allows m) (hd : Separate l m) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j}, u.tip j = x := by
  obtain ⟨u,_,hu⟩ := p.solo_with hm hd
  exact ⟨u,hu⟩

theorem Shift.dual_with (p : Shift l m j x) (q : Shift l m h y)
    (hm : l.allows m) (hd : Separate l m) (ne : j ≠ h) (co : Compatible p q) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j,h}, (∀ i, u.stop i 0 = l.exit i) ∧
      u.d = m ∧ u.tip j = x ∧ u.tip h = y ∧
      (∀ i a, 0 < a → a ≤ m i → u.stop i a = l.f i a) ∧
      (∀ i a, a < m i → p.bin i a = ∅ → q.bin i a = ∅ → u.start i a = l.f i a) := by
  have pick : ∀ k, ∃ z, ∃ r : Shift l m k z,
      (k = j → z = x ∧ r.bin = p.bin) ∧ (k = h → z = y ∧ r.bin = q.bin) ∧
      (k ≠ j → k ≠ h → z = l.first k ∧ r.free) := by
    intro k
    by_cases ej : k = j
    · subst k
      exact ⟨x,p,fun _ => ⟨rfl,rfl⟩,fun e => (ne e).elim,fun hn => (hn rfl).elim⟩
    by_cases eh : k = h
    · subst k
      exact ⟨y,q,fun e => (ne e.symm).elim,fun _ => ⟨rfl,rfl⟩,fun _ hn => (hn rfl).elim⟩
    obtain ⟨r,hr⟩ := l.stay hm k
    exact ⟨_,r,fun e => (ej e).elim,fun e => (eh e).elim,fun _ _ => ⟨rfl,hr⟩⟩
  choose X A hj hh hb using pick
  have source (i : Fin b) (a : ℕ) (k : Fin b) (hn : ((A k).bin i a).Nonempty) :
      (k = j ∧ (p.bin i a).Nonempty) ∨ (k = h ∧ (q.bin i a).Nonempty) := by
    by_cases ej : k = j
    · exact .inl ⟨ej,by rwa [(hj k ej).2] at hn⟩
    by_cases eh : k = h
    · exact .inr ⟨eh,by rwa [(hh k eh).2] at hn⟩
    rw [(hb k ej eh).2 i a] at hn
    exact (not_nonempty_empty hn).elim
  have t : Team l m {j,h} X A := by
    refine ⟨hm,?_,hd,?_⟩
    · intro k hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact (hb k hk.1 hk.2).1
    intro i a k s hk hs
    rcases source i a k hk with ⟨ek,hk'⟩ | ⟨ek,hk'⟩ <;>
      rcases source i a s hs with ⟨es,hs'⟩ | ⟨es,hs'⟩
    · exact ek.trans es.symm
    · exact (co i a hk' hs').elim
    · exact (co i a hs' hk').elim
    exact ek.trans es.symm
  obtain ⟨u,ends,hu,ht,hstop,hstart⟩ := t.layout_with
  refine ⟨u,ends,hu,(ht j).trans (hj j rfl).1,(ht h).trans (hh h rfl).1,hstop,?_⟩
  intro i a ha hp hq
  apply hstart i a ha
  intro k
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  rcases source i a k hn with ⟨_,h₁⟩ | ⟨_,h₂⟩
  · exact h₁.ne_empty hp
  exact h₂.ne_empty hq

theorem Shift.dual (p : Shift l m j x) (q : Shift l m h y)
    (hm : l.allows m) (hd : Separate l m) (ne : j ≠ h) (co : Compatible p q) :
    ∃ u : Layout G l.P (l.P ∪ H) l.seps {j,h}, u.d = m ∧ u.tip j = x ∧ u.tip h = y ∧
      (∀ i a, 0 < a → a ≤ m i → u.stop i a = l.f i a) ∧
      (∀ i a, a < m i → p.bin i a = ∅ → q.bin i a = ∅ → u.start i a = l.f i a) := by
  obtain ⟨u,_,hu⟩ := p.dual_with q hm hd ne co
  exact ⟨u,hu⟩

end Wow199.Budget

end

/- ReadyStart -/
section
/- The initial raw prefixes are singletons. Every additional point can be
   prepended to its raw path without any insertions on the other runs.
   Simultaneous free exposures give the required separation of the classes. -/

open SimpleGraph Finset
namespace Wow199.Budget.Loom
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
  {H S : Finset V} {m : Fin b → ℕ} {i j : Fin b} {x y : V}

private theorem free_distinct (l : Loom G H S b) (hm : l.allows m)
    (hne : i ≠ j) (hx : Opens l m i x) (hy : Opens l m j y) : ¬ G.Adj x y := by
  let X := fun k => if k = i then x else if k = j then y else l.first k
  have freely (k : Fin b) : Opens l m k (X k) := by
    by_cases h : k = i
    · subst k
      simpa only [X,ite_true] using hx
    by_cases h' : k = j
    · subst k
      simpa only [X,ite_eq_right h,ite_true] using hy
    simpa only [X,ite_eq_right h,ite_eq_right h'] using l.stay hm k
  choose A hA using freely
  have team : Team l m {i,j} X A := by
    refine ⟨hm,?_,fun _ _ ne => l.top_disjoint m ne,?_⟩
    · intro k hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp only [X,ite_eq_right hk.1,ite_eq_right hk.2]
    intro k a r s hr _
    rw [hA r k a] at hr
    exact (not_nonempty_empty hr).elim
  obtain ⟨layout,_,tips,_⟩ := team.layout
  intro e
  apply layout.two l.two hne
  rw [tips,tips]
  simpa [X,hne.symm] using e

theorem extra_open (l : Loom G H S b) (hm : l.allows m) (hx : x ∈ l.extra i) :
    Opens l m i x := by
  obtain ⟨⟨_,hoff⟩,e⟩ := l.mem_extra.mp hx
  have hn : x ∉ l.raw m i := fun h => hoff (l.raw_used _ _ h)
  exact Opens.of_route (subset_insert _ _)
    (insert_subset (mem_union_right _ hx) subset_union_left)
    ((l.raw_path hm i).before hn e.symm) (l.last_edge hm i)

private theorem start_allows (l : Loom G H S b) : l.allows (fun k => l.n k - 1) := by
  intro k
  exact Nat.sub_lt (l.pos k) (Nat.succ_pos 0)

theorem extra_apart (l : Loom G H S b) (hne : i ≠ j) :
    Apart G (l.extra i) (l.extra j) :=
  ⟨l.extras hne,fun _ hx _ hy => l.free_distinct l.start_allows hne
    (l.extra_open l.start_allows hx) (l.extra_open l.start_allows hy)⟩

theorem begin_ready (l : Loom G H S b) (ht : l.tight) :
    Ready l (fun i => l.n i - 1) := by
  let m := fun i => l.n i - 1
  have hm : l.allows m := l.start_allows
  have all (i : Fin b) (x : V) (hx : x ∈ l.top m i) : Opens l m i x := by
    rcases mem_union.mp hx with hr | he
    · obtain ⟨a,ha,ha',rfl⟩ := l.mem_raw.mp hr
      have eq : a = l.n i := by unfold m at ha; omega
      rw [eq]
      exact l.stay hm i
    exact l.extra_open hm he
  have nonempty (i : Fin b) : (l.top m i).Nonempty :=
    ⟨_,mem_union_left _ (l.last_raw hm i)⟩
  refine ⟨hm,ht,⟨fun i => l.top_sub i m,nonempty,?_⟩,?_⟩
  · intro i j ne
    exact ⟨l.top_disjoint m ne,fun x hx y hy =>
      l.free_distinct hm ne (all i x hx) (all j y hy)⟩
  intro i
  obtain ⟨s,_⟩ := all i _ (mem_union_left _ (l.last_raw hm i))
  exact ⟨s⟩

/-- Minimal total remaining length rules out any strict simultaneous
    advance of prefixes that keeps all the readiness conditions. -/
theorem best (l : Loom G H S b) (ht : l.tight) :
    ∃ m, Ready l m ∧ ∀ m', Ready l m' → (∀ i, m' i ≤ m i) → ∀ i, m i ≤ m' i := by
  classical
  have hex : ∃ n : ℕ, ∃ m, Ready l m ∧ (∑ i, m i) = n :=
    ⟨_,_,l.begin_ready ht,rfl⟩
  obtain ⟨m,hm,hmin⟩ := Nat.find_spec hex
  refine ⟨m,hm,?_⟩
  intro m' hm' hle i
  have le : ∀ i ∈ (univ : Finset (Fin b)), m' i ≤ m i := fun i _ => hle i
  have he : (∑ i, m' i) = ∑ i, m i := by
    refine le_antisymm (sum_le_sum le) ?_
    rw [hmin]
    exact Nat.find_min' hex ⟨m',hm',rfl⟩
  exact ((sum_eq_sum_iff_of_le le).mp he i (mem_univ i)).ge

end Wow199.Budget.Loom

end

/- ReadyDown -/
section
/- Shortening a suffix only enlarges the corresponding initial class.
   Transfers from other classes persist if the newly absorbed vertices
   miss them. A transfer of the entire growing class keeps one new tip. -/

open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {j h : Fin b} {c : ℕ} {x : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

theorem Loom.raw_unchanged (l : Loom G H S b) (m : Fin b → ℕ) (c : ℕ) (ne : j ≠ h) :
    l.raw (Function.update m j c) h = l.raw m h := by
  rw [raw,Function.update_of_ne ne.symm]
  rfl

theorem Loom.top_unchanged (l : Loom G H S b) (m : Fin b → ℕ) (c : ℕ) (ne : j ≠ h) :
    l.top (Function.update m j c) h = l.top m h := by
  rw [top,l.raw_unchanged m c ne]
  rfl

theorem Loom.raw_update (l : Loom G H S b) (hm : l.allows m) (hc : c < m j) :
    l.raw (Function.update m j c) j = l.raw m j ∪ block (l.f j) (c+1) (m j) := by
  ext v
  rw [l.mem_raw,Function.update_self,mem_union,l.mem_raw,block,mem_image]
  constructor
  · rintro ⟨a,ha,hb,rfl⟩
    rcases le_or_gt a (m j) with h | h
    · exact .inr ⟨a,mem_Icc.mpr ⟨ha,h⟩,rfl⟩
    exact .inl ⟨a,h,hb,rfl⟩
  rintro (⟨a,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩)
  · exact ⟨a,hc.trans ha,hb,rfl⟩
  obtain ⟨ha,hb⟩ := mem_Icc.mp ha
  exact ⟨a,ha,hb.trans (hm j).le,rfl⟩

theorem Loom.top_update (l : Loom G H S b) (hm : l.allows m) (hc : c < m j) :
    l.top (Function.update m j c) j = l.top m j ∪ block (l.f j) (c+1) (m j) := by
  rw [top,l.raw_update hm hc,top]
  ac_rfl

theorem Shift.restrict (p : Shift l m h x) (ne : j ≠ h) (hc : c < m j)
    (avoid : ∀ a, c < a → a ≤ m j → ¬ Hits G (l.f j a) (l.top m h)) :
    Nonempty (Shift l (Function.update m j c) h x) := by
  refine ⟨⟨p.keep,p.bin,?_,?_,?_,?_,p.sep,p.diff,?_⟩⟩
  · rw [Function.update_of_ne ne.symm]
    exact p.initial
  · intro i a hb
    obtain ⟨ih,ha,y,z,hr,ey,ez⟩ := p.active i a hb
    refine ⟨ih,?_,y,z,hr,ey,ez⟩
    by_cases hij : i = j
    · subst i
      rw [Function.update_self,← min_eq_right hc.le]
      refine lt_min ha ?_
      by_contra! hca
      exact avoid (a+1) (by omega) ha ⟨y,p.bin_sub j a hr.first,ey⟩
    rwa [Function.update_of_ne hij]
  · rw [l.top_unchanged m c ne]
    exact p.keep_sub
  · rw [l.top_unchanged m c ne]
    exact p.bin_sub
  rw [l.raw_unchanged m c ne]
  exact p.full

theorem Shift.promote (p : Shift l m j (l.f j (m j))) (he : p.keep = ∅)
    (hm : l.allows m) (hp : 0 < m j) :
    Nonempty (Shift l (Function.update m j (m j-1)) j (l.f j (m j))) := by
  have hc : m j-1 < m j := by omega
  have step : m j-1+1 = m j := by omega
  have piece : block (l.f j) (m j-1+1) (m j) = {l.f j (m j)} := by
    rw [step,block,Icc_self,image_singleton]
  have top := l.top_update hm hc
  have raw := l.raw_update hm hc
  rw [piece] at top raw
  refine ⟨⟨{l.f j (m j)},p.bin,.inr ⟨_,Six.Route.one G _,?_⟩,?_,?_,?_,?_,p.diff,?_⟩⟩
  · rw [Function.update_self]
    have e := (l.path j).adj (m j-1) (hc.trans (hm j))
    rw [step] at e
    exact e.symm
  · intro i a hb
    obtain ⟨hne,ha,hr⟩ := p.active i a hb
    exact ⟨hne,by rwa [Function.update_of_ne hne],hr⟩
  · rw [top]
    exact subset_union_right
  · rw [top]
    exact fun i a => (p.bin_sub i a).trans subset_union_left
  · intro i a
    exact disjoint_singleton_left.mpr (fun h => l.away le_rfl hm j (p.bin_sub i a h))
  rw [raw]
  intro v hv
  rcases mem_union.mp hv with old | new
  · exact .inr ((p.full v old).resolve_left (by rw [he]; simp))
  exact .inl new

end Wow199.Budget

end

/- ReadyOrder -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

theorem Shift.clear_edge {p : Shift l m j x} (hp : p.clear) (hb : (p.bin i a).Nonempty) :
    (∃ v, Opens l m j v ∧ G.Adj (l.f i a) v) ∧
    (∃ v, Opens l m j v ∧ G.Adj (l.f i (a+1)) v) := by
  obtain ⟨_,_,⟨u,hu,eu⟩,v,hv,ev⟩ := p.slot hb
  exact ⟨⟨v,hp _ _ _ hv,ev⟩,u,hp _ _ _ hu,eu⟩

namespace Ready

theorem cut_contact (d : Ready l m) (ht : Hits G x (l.top m j))
    (side : x = l.f i a ∨ x = l.f i (a+1)) :
    ∃ y, ∃ q : Shift l m j y, q.clear ∧ G.Adj x y ∧ q.bin i a = ∅ := by
  obtain ⟨y,hy,e⟩ := ht
  obtain ⟨p,hp⟩ := d.expose hy
  rcases (p.bin i a).eq_empty_or_nonempty with he | he
  · exact ⟨y,p,hp,e,he⟩
  have contacts := Shift.clear_edge hp he
  have moved : ∃ v, Opens l m j v ∧ G.Adj x v := by
    rcases side with rfl | rfl
    · exact contacts.1
    exact contacts.2
  obtain ⟨v,⟨q,hq⟩,ev⟩ := moved
  exact ⟨v,q,q.no_bins hq,ev,hq i a⟩

theorem compare (d : Ready l m) (p : Shift l m j x) (q : Shift l m h y)
    (ne : j ≠ h) (co : Compatible p q) (ha : a < m i)
    (ep : p.bin i a = ∅) (eq : q.bin i a = ∅)
    (ex : G.Adj (l.f i a) x) (ey : G.Adj (l.f i (a+1)) y) :
    rankAt i j ≤ rankAt i h := by
  obtain ⟨u,ud,uj,uh,ustop,ustart⟩ := p.dual q d.valid d.apart ne co
  apply u.ordered l.two (i := i) (a := a) (by rw [ud]; exact ha)
  · rwa [uj,ustart i a ha ep eq]
  rwa [uh,ustop i (a+1) (Nat.succ_pos _) ha]

theorem against_open (d : Ready l m) (ne : j ≠ h) (ha : a < m i)
    (u : Hits G (l.f i a) (l.top m j)) (v : Hits G (l.f i (a+1)) (l.top m j))
    (p : ∃ x, Opens l m h x ∧ G.Adj (l.f i a) x)
    (q : ∃ x, Opens l m h x ∧ G.Adj (l.f i (a+1)) x) : False := by
  obtain ⟨w,pw,_,ew,hw⟩ := d.cut_contact u (i := i) (a := a) (.inl rfl)
  obtain ⟨y,py,_,ey,hy⟩ := d.cut_contact v (i := i) (a := a) (.inr rfl)
  obtain ⟨s,⟨ps,hs⟩,es⟩ := p
  obtain ⟨t,⟨pt,ht⟩,et⟩ := q
  have h1 := d.compare pw pt ne (pw.compat_of_free pt ht) ha hw (ht _ _) ew et
  have h2 := d.compare ps py ne.symm
    (fun i a hi => by rw [hs i a] at hi; exact (not_nonempty_empty hi).elim)
    ha (hs _ _) hy es ey
  exact ne (rankAt_inj i (le_antisymm h1 h2))

theorem compatible (d : Ready l m) (p : Shift l m j x) {q : Shift l m h y}
    (hq : q.clear) (ne : j ≠ h) : Compatible p q := by
  intro i a h1 h2
  obtain ⟨_,ha,⟨u,hu,eu⟩,v,hv,ev⟩ := p.slot h1
  obtain ⟨hs,ht⟩ := Shift.clear_edge hq h2
  exact d.against_open ne ha ⟨v,p.bin_sub _ _ hv,ev⟩ ⟨u,p.bin_sub _ _ hu,eu⟩ hs ht

theorem mono (d : Ready l m) (ha : a < m i) (j h : Fin b)
    (ex : Hits G (l.f i a) (l.top m j)) (ey : Hits G (l.f i (a+1)) (l.top m h)) :
    rankAt i j ≤ rankAt i h := by
  by_cases ne : j = h
  · exact ne ▸ le_rfl
  obtain ⟨x,p,_,hx,he⟩ := d.cut_contact ex (i := i) (a := a) (.inl rfl)
  obtain ⟨y,q,hq,hy,hf⟩ := d.cut_contact ey (i := i) (a := a) (.inr rfl)
  exact d.compare p q ne (d.compatible p hq ne) ha he hf hx hy

theorem avoids (d : Ready l m) (p : Shift l m j x) (ne : j ≠ h) :
    ¬Hits G x (l.top m h) := by
  rintro ⟨y,hy,e⟩
  obtain ⟨q,hq⟩ := d.expose hy
  obtain ⟨u,_,uj,uh,_⟩ := p.dual q d.valid d.apart ne (d.compatible p hq ne)
  exact u.two l.two ne (by rwa [uj,uh])

end Ready
end Wow199.Budget

end

/- ReadyGrow -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

def Shortest (l : Loom G H S b) (m : Fin b → ℕ) : Prop :=
  ∀ m', Ready l m' → (∀ i, m' i ≤ m i) → ∀ i, m i ≤ m' i

theorem rankAt_end (i : Fin b) : rankAt i i = b-1 := by
  have e : i - (i+1) = -1 := by abel
  rw [rankAt,e]
  cases b with
  | zero => exact Fin.elim0 i
  | succ n => exact Fin.coe_neg_one

theorem rankAt_last (e : rankAt i i ≤ rankAt i j) : i = j := by
  apply rankAt_inj i
  have ht : rankAt i j < b := Fin.isLt _
  have : rankAt i i = b-1 := rankAt_end i
  omega

namespace Ready

theorem full (d : Ready l m) (ha : 0 < a) (hb : a ≤ m i) : ∃ j, Full G (l.f i a) (l.top m j) :=
  d.classes.dominates d.bound (l.inward i _ ha (hb.trans (d.valid i).le))
    (l.away hb d.valid)

theorem later (d : Ready l m) (ha : a ≤ c) (hc : c ≤ m i)
    (e : Hits G (l.f i a) (l.top m i)) : Hits G (l.f i c) (l.top m i) := by
  induction c, ha using Nat.le_induction with
  | base => exact e
  | succ c h ih =>
    obtain ⟨j,hj⟩ := d.full (Nat.succ_pos _) hc
    have hit : Hits G (l.f i (c+1)) (l.top m j) :=
      ⟨_,d.member j,hj _ (d.member j)⟩
    have eq := rankAt_last (d.mono hc i j (ih (by omega)) hit)
    subst j
    exact hit

theorem side_free (d : Ready l m) (ha : a < c) (hc : c ≤ m i)
    (e : Hits G (l.f i a) (l.top m i)) (ne : i ≠ j) :
    ¬Hits G (l.f i c) (l.top m j) := by
  intro hj
  have h : a ≤ c-1 := by omega
  have hu := d.later h (by omega) e
  have he : c-1+1 = c := by omega
  exact ne (rankAt_last (d.mono (by omega : c-1 < m i) i j hu (by rwa [he])))

theorem step_valid (d : Ready l m) (ha : a < m i) : l.allows (Function.update m i a) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact ha.trans (d.valid i)
  rw [Function.update_of_ne h]
  exact d.valid j

theorem enlarge (d : Ready l m) (ha : a < m i)
    (avoid : ∀ j, i ≠ j → ∀ c, a < c → c ≤ m i → ¬Hits G (l.f i c) (l.top m j)) :
    Classes G H (l.top (Function.update m i a)) := by
  let m' := Function.update m i a
  have hv := d.step_valid ha
  have same {j : Fin b} (ne : i ≠ j) : l.top m' j = l.top m j := l.top_unchanged m a ne
  have sep {j : Fin b} (ne : i ≠ j) :
      ∀ v ∈ l.top m' i, ∀ w ∈ l.top m' j, ¬G.Adj v w := by
    rw [same ne]
    change ∀ v ∈ l.top (Function.update m i a) i, _
    rw [l.top_update d.valid ha]
    intro v h w hw e
    rcases mem_union.mp h with h | h
    · exact (d.classes.2.2 i j ne).2 _ h _ hw e
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact avoid _ ne c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 ⟨w,hw,e⟩
  refine ⟨fun j => l.top_sub j m',fun j => ⟨_,mem_union_left _ (l.first_mem hv j)⟩,?_⟩
  intro j h ne
  refine ⟨l.top_disjoint m' ne,?_⟩
  by_cases ej : i = j
  · subst j
    exact sep ne
  by_cases eh : i = h
  · subst h
    exact fun v hv w hw e => sep ej w hw v hv e.symm
  rw [l.top_unchanged m a ej,l.top_unchanged m a eh]
  exact (d.classes.2.2 j h ne).2

theorem shrink (d : Ready l m) (minimal : Shortest l m) (ha : a < m i)
    (avoid : ∀ j, i ≠ j → ∀ c, a < c → c ≤ m i → ¬Hits G (l.f i c) (l.top m j))
    (start : Nonempty (Shift l (Function.update m i a) i (l.f i (a+1)))) : False := by
  let m' := Function.update m i a
  have new : Ready l m' := by
    refine ⟨d.step_valid ha,d.bound,d.enlarge ha avoid,?_⟩
    intro j
    by_cases h : i = j
    · subst j
      rw [lastIn,show m' i = a from Function.update_self ..]
      exact start
    obtain ⟨p⟩ := d.avail j
    rw [lastIn,show m' j = m j from Function.update_of_ne (Ne.symm h) ..]
    exact p.restrict h ha (avoid j h)
  have lower : ∀ j, m' j ≤ m j := by
    intro j
    by_cases h : j = i
    · subst j
      unfold m'
      rw [Function.update_self]
      exact ha.le
    unfold m'
    rw [Function.update_of_ne h]
  have le := minimal _ new lower i
  rw [show m' i = a from Function.update_self ..] at le
  exact ha.not_ge le

theorem own (d : Ready l m) (minimal : Shortest l m) (ha : a < m i) :
    ¬Hits G (l.f i a) (l.top m i) := by
  intro hit
  have avoid : ∀ j, i ≠ j → ∀ c, a < c → c ≤ m i → ¬Hits G (l.f i c) (l.top m j) :=
    fun _ ne _ ha' hc => d.side_free ha' hc hit ne
  apply d.shrink minimal ha avoid
  have d' := d.enlarge ha avoid
  obtain ⟨x,hx,ex⟩ := hit
  let m' := Function.update m i a
  have e : m' i = a := Function.update_self ..
  have ha' : l.f i (a+1) ∈ l.top m' i := by
    rw [← e]
    exact mem_union_left _ (l.last_raw (d.step_valid ha) i)
  have hx' : x ∈ l.top m' i := by
    unfold m'
    rw [l.top_update d.valid ha]
    exact mem_union_left _ hx
  have ne : l.f i (a+1) ≠ x := fun eq => l.away ha d.valid i (eq.symm ▸ hx)
  have rt := clique_ends (d'.clique d.bound i) ha' hx' ne
  have eat : G.Adj x (l.f i (m' i)) := by rwa [e,G.adj_comm]
  obtain ⟨p,_⟩ := Opens.of_route (l := l) (m := m') (j := i)
    subset_union_left (Subset.refl _) rt eat
  exact ⟨p⟩

theorem fixed (d : Ready l m) (minimal : Shortest l m)
    (p : Shift l m j (l.f j (m j))) (he : p.keep = ∅) : False := by
  by_cases hz : m j = 0
  · obtain ⟨u,hu⟩ := p.solo d.valid d.apart
    apply u.one l.two
    rw [hu,hz]
    exact mem_union_right _ (mem_image_of_mem (fun i => l.f i 0) (mem_univ j))
  have hp : 0 < m j := Nat.pos_of_ne_zero hz
  apply d.shrink minimal (show m j-1 < m j by omega)
  · intro h ne c h1 h2
    rw [show c = m j by omega]
    exact d.avoids p ne
  rw [show m j-1+1 = m j by omega]
  exact p.promote he d.valid hp

end Ready
end Wow199.Budget

end

/- ReadyRibbon -/
section
open SimpleGraph Finset Wow190
namespace Wow199.Budget
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {b : ℕ} [NeZero b]
    {H S : Finset V} {i j h : Fin b} {a c : ℕ} {x y : V}
variable {l : Loom G H S b} {m : Fin b → ℕ}

namespace Ready

/-- At the two cuts of a shortcut choose an exposure which does
    not insert into either of the edges being cut. -/
theorem recover (d : Ready l m) (target : Hits G x (l.top m j))
    (ok : Full G x (l.top m j) ∨ (x = l.f i (a+1) ∧ x = l.f i c)) :
    ∃ y, ∃ p : Shift l m j y, p.clear ∧ G.Adj x y ∧
      p.bin i a = ∅ ∧ p.bin i c = ∅ := by
  obtain ⟨v,hv,ev⟩ := target
  obtain ⟨p,hp⟩ := d.expose hv
  by_cases h : p.bin i a = ∅ ∧ p.bin i c = ∅
  · exact ⟨v,p,hp,ev,h⟩
  have good : ∃ w, Opens l m j w ∧ G.Adj x w := by
    rcases ok with all | ⟨ea,ec⟩
    · have hex : ∃ t, (p.bin i t).Nonempty := by
        by_contra! hn
        exact h ⟨hn a,hn c⟩
      obtain ⟨t,w,hw⟩ := hex
      exact ⟨w,hp _ _ _ hw,all _ (p.bin_sub _ _ hw)⟩
    by_cases h1 : p.bin i a = ∅
    · rw [ec]
      exact (Shift.clear_edge hp (nonempty_iff_ne_empty.mpr (fun e => h ⟨h1,e⟩))).1
    rw [ea]
    exact (Shift.clear_edge hp (nonempty_iff_ne_empty.mpr h1)).2
  obtain ⟨w,⟨q,hq⟩,ew⟩ := good
  exact ⟨w,q,q.no_bins hq,ew,hq i a,hq i c⟩

theorem chord (d : Ready l m) (hac : a+1 < c) (hc : c ≤ m i)
    (e : G.Adj (l.f i a) (l.f i c))
    (j h : Fin b) (x : Hits G (l.f i (a+1)) (l.top m j)) (y : Hits G (l.f i (c-1)) (l.top m h))
    (both : (Full G (l.f i (a+1)) (l.top m j) ∧ Full G (l.f i (c-1)) (l.top m h)) ∨ a+2 = c) :
    j = h := by
  by_contra ne
  obtain ⟨v,p,_,ev,pa,pc⟩ := d.recover (i := i) (a := a) (c := c-1) x (by
    rcases both with H | h
    · exact .inl H.1
    exact .inr ⟨rfl,congrArg _ (by omega)⟩)
  obtain ⟨w,q,hq,ew,qa,qc⟩ := d.recover (i := i) (a := a) (c := c-1) y (by
    rcases both with H | h
    · exact .inl H.2
    exact .inr ⟨congrArg _ (by omega),rfl⟩)
  obtain ⟨u,ud,uj,uh,us,ut⟩ := p.dual q d.valid d.apart ne (d.compatible p hq ne)
  apply u.bypass l.two ne hac (i := i) (by rwa [ud])
  · rw [us _ _ (by omega) hc,ut _ _ (by omega) pa qa]
    exact e.symm
  · rwa [us _ _ (by omega) (by omega),uj]
  rwa [ut _ _ (by omega) pc qc,uh]

theorem shared (d : Ready l m) (minimal : Shortest l m) (ha : a < m i)
    (hx : x ∈ l.top m j) (hy : y ∈ l.top m j)
    (ex : G.Adj (l.f i a) x) (ey : G.Adj (l.f i (a+1)) y) : x = y := by
  by_contra ne
  have neq : i ≠ j := by
    rintro rfl
    exact d.own minimal ha ⟨_,hx,ex⟩
  obtain ⟨p,he⟩ := transfer_one d.valid (d.clique j) neq ha hy hx (Ne.symm ne) ey ex
  exact d.fixed minimal p he

theorem survives (d : Ready l m) (minimal : Shortest l m) (j : Fin b) :
    ∃ x ∈ l.top m j, ∀ i a, a < m i → G.Adj (l.f i a) x → ¬G.Adj (l.f i (a+1)) x := by
  by_contra! fail
  have candidates : ∀ x ∈ l.top m j, ∃ i a, i ≠ j ∧ a < m i ∧
      G.Adj (l.f i (a+1)) x ∧ G.Adj (l.f i a) x := by
    intro x hx
    obtain ⟨i,a,ha,hx',hy'⟩ := fail x hx
    have ne : i ≠ j := by
      rintro rfl
      exact d.own minimal ha ⟨_,hx,hx'⟩
    exact ⟨i,a,ne,ha,hy',hx'⟩
  obtain ⟨p,he⟩ := transfer_all d.valid candidates
    (fun _ _ _ ha _ hx _ hy => d.shared minimal ha hx hy)
  exact d.fixed minimal p he

theorem ribbon_labeled (d : Ready l m) (minimal : Shortest l m) :
    ∃ r : Ribbon G H S b, r.f = l.f ∧ r.B = l.top m := by
  refine ⟨⟨l.top m,l.f,m,rankAt,d.classes,
    fun i => ⟨fun _ _ ha hb => (l.path i).inj (ha.trans (d.valid i).le)
      (hb.trans (d.valid i).le),fun a ha => (l.path i).adj a (ha.trans (d.valid i))⟩,
    l.out,fun i a ha hb => l.inward i a ha (hb.trans (d.valid i).le),
    fun _ _ ha => l.away ha d.valid,?_,l.inj,l.top_cover d.bound d.valid,
    fun _ _ => d.full,rankAt_inj,fun _ _ => d.mono,
    fun _ _ ha _ _ hx _ hy => d.shared minimal ha hx hy,d.survives minimal,?_,?_⟩,rfl,rfl⟩
  · intro i hi
    by_contra hn
    exact d.own minimal hi ⟨_,d.member i,l.real i hn _ (l.top_sub _ _ (d.member i))⟩
  · intro i a c ha hc e j h x y
    exact d.chord (by omega) hc e j h ⟨_,d.member j,x _ (d.member j)⟩
      ⟨_,d.member h,y _ (d.member h)⟩ (.inl ⟨x,y⟩)
  intro i a ha e j h x y
  apply d.chord (by omega) ha e j h x _ (.inr rfl)
  rwa [show a+2-1 = a+1 by omega]

theorem ribbon_with (d : Ready l m) (minimal : Shortest l m) :
    ∃ r : Ribbon G H S b, r.f = l.f := by
  obtain ⟨r,h,_⟩ := d.ribbon_labeled minimal
  exact ⟨r,h⟩

theorem ribbon (d : Ready l m) (minimal : Shortest l m) :
    Nonempty (Ribbon G H S b) := by
  obtain ⟨r,_⟩ := d.ribbon_with minimal
  exact ⟨r⟩

end Ready

theorem Loom.ribbon (l : Loom G H S b) (ht : l.tight) : Nonempty (Ribbon G H S b) := by
  obtain ⟨m,r,d⟩ := l.best ht
  exact r.ribbon d

end Wow199.Budget

end

/- SurplusStage -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u x : V} {n k : ℕ} {R S Y I H T F : Finset V}

/-- Equality in the independence lower bound gives a decomposition
    charged only to genuine separator vertices. -/
theorem Configuration.ordered_of_tight (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (t : Piece G Y T) (hb : 2 ≤ (I ∩ T).card)
    (ht : ∀ J ⊆ T, Stable G J → J.card ≤ (I ∩ T).card) :
    Budget.Admits G S T (I ∩ T).card := by
  have : NeZero (I ∩ T).card := ⟨by omega⟩
  obtain ⟨l⟩ := Budget.make_loom d hp hn t hb
  exact l.ribbon (Budget.lift_indep ht)

theorem Configuration.tight_load (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k) (t : Piece G Y T)
    (ht : ∀ J ⊆ T, Stable G J → J.card ≤ (I ∩ T).card) :
    k*(I ∩ T).card ≤ loadAt G S T := by
  by_cases hb : 2 ≤ (I ∩ T).card
  · exact (d.ordered_of_tight hp hn t hb ht).lower d.toSides t hs
  have he := t.boundary d.exterior d.split d.left d.right d.cover hs
  exact le_trans (show k*(I ∩ T).card ≤ k by simpa using Nat.mul_le_mul_left k (show (I ∩ T).card ≤ 1 by omega))
    (he.trans (contact_load G T S))

def Surplus (G : SimpleGraph V) (I T : Finset V) : Prop :=
  ∃ J ⊆ T, Stable G J ∧ (I ∩ T).card < J.card

/-- This strict improvement applies to each ordinary deficient
    component, even if the path does not contain the entire component. -/
theorem Configuration.surplus (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k)
    (t : Piece G Y T) (hl : loadAt G S T < (I ∩ T).card * k) : Surplus G I T := by
  by_contra h
  have hi : ∀ J ⊆ T, Stable G J → J.card ≤ (I ∩ T).card :=
    fun J hJ h' => le_of_not_gt fun hlt => h ⟨J,hJ,h',hlt⟩
  rw [Nat.mul_comm] at hl
  exact hl.not_ge (d.tight_load hp hn hs t hi)

theorem Configuration.tall_alternative (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (hn : 0 < n) (hs : CutBound G k)
    (t : Tall G k S Y I T) :
    Surplus G I T ∨
      (7 ≤ (I ∩ T).card ∧ 2*peakLoad G k S T < k*(I ∩ T).card ∧
       ∀ A ⊆ T, Sprout G A → A.card < (I ∩ T).card) := by
  by_cases h : Surplus G I T
  · exact .inl h
  have r := d.ordered_of_tight hp hn t.part (by have := t.four; omega)
    (fun J hJ h' => le_of_not_gt fun hlt => h ⟨J,hJ,h',hlt⟩)
  have peak := t.budget_peak d.toSides hs r
  refine .inr ⟨t.budget_seven d.toSides hs r,peak,?_⟩
  intro A ha ha'
  by_contra! large
  have lower : k*A.card ≤ 2*peakLoad G k S T := by
    let r' := (A.card+1)/2
    have hh : k*r' ≤ peakLoad G k S T := by
      apply peak_lower t.boundary
      intro s hs' hit
      have ho : s ∉ T := fun hz => Finset.disjoint_left.mp d.left (t.part.sub hz) hs'
      have := half_capacity t.part.connected ho hit ha ha'
      unfold r'
      omega
    have le := Nat.mul_le_mul_left k (show A.card ≤ 2*r' by unfold r'; omega)
    rw [show k*(2*r') = 2*(k*r') by ring] at le
    omega
  have := Nat.mul_le_mul_left k large
  omega

def SurplusCase : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    2*k + 7 ≤ Fintype.card V → 7*k+14 ≤ 3*Fintype.card V →
    G.Connected → CutBound G k → TreeBound G k →
    ∀ w p n u, Barrier G k w p n u →
    k + 3 ≤ (ends G p n).card → HasThree G (ends G p n) →
    2*k + 4 ≤ n+1 → ∀ R S Y I H, Configuration G p n k u R S Y I H →
    ∀ A B, Shadow G k A B → Frontier G k p n R S Y I →
    Surplus G I H → ∀ T, Tall G k S Y I T →
    (Surplus G I T ∨
      (7 ≤ (I ∩ T).card ∧ 2*peakLoad G k S T < k*(I ∩ T).card ∧
       ∀ A ⊆ T, Sprout G A → A.card < (I ∩ T).card)) → False

theorem to_surplus (h : Frozen) : SurplusCase := by
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f _ T t _
  exact to_tall h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t

theorem of_surplus (h : SurplusCase) : Frozen := by
  apply of_tall
  intro V _ _ _ G _ k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f T t
  exact h V G k hk hn ho hc hs ht w p n u d he hh hl R S Y I H c A B sh f
    (c.surplus d.path (by omega) hs c.thin.part c.thin.deficit)
    T t (c.tall_alternative d.path (by omega) hs t)

theorem surplus_iff : Frozen ↔ SurplusCase := ⟨to_surplus,of_surplus⟩

end Wow199

end
