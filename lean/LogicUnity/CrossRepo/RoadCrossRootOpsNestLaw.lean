import LogicUnity.CrossRepo.RoadCrossRootOpsNestSeq
/-!
# CROSS-ROOT: depth and number of a row

* `dep g n`: the depth of row `n` in the tree of the main references `pt`; `lvl g t`: the level of a head; `num W g n`: 0 for `R`, 1 for `N`, the level of the label plus 1 for `S`, `W+2` for `K` and `F`, `W+3` for `V`.
* `WL W g n`: between a label `t` and a row `S t z` there are only rows with at least the number of that row (on the path, and before it).
* **`NL.cop`**: a copy of rows, as rules 4 and 5 make it, keeps `SL (dep g) (num W g)` and `WL`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open Kd
open Nest (Cd Mat SL)
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z st en x l j p i W L : ℕ}

/-- The depth of a row in the tree of references. -/
def dep (g : ℕ → Kd) (n : ℕ) : ℕ := if _h : pt g n < n then dep g (pt g n)+1 else 0
termination_by n
/-- The level of a head. -/
def lvl (g : ℕ → Kd) (t : ℕ) : ℕ :=
  match g t with
  | K y => match g y with
    | S s _ => if _h : s < t then lvl g s+1 else 1
    | _ => 1
  | _ => 0
termination_by t
/-- The number of a row. -/
def num (W : ℕ) (g : ℕ → Kd) (n : ℕ) : ℕ :=
  match g n with
  | B => 0 | R => 0 | N _ => 1 | S t _ => lvl g t+1 | K _ => W+2 | F _ => W+2 | V => W+3

theorem num_N (e : g n = N a) : num W g n = 1 := by unfold num; rw [e]
theorem num_R (e : g n = R) : num W g n = 0 := by unfold num; rw [e]
theorem num_S (e : g n = S t a) : num W g n = lvl g t+1 := by unfold num; rw [e]
theorem num_K (e : g n = K a) : num W g n = W+2 := by unfold num; rw [e]
theorem num_F (e : g n = F a) : num W g n = W+2 := by unfold num; rw [e]
theorem num_V (e : g n = V) : num W g n = W+3 := by unfold num; rw [e]

theorem dep_succ (l : pt g n < n) : dep g n = dep g (pt g n)+1 := by conv_lhs => rw [dep,dif_pos l]
theorem dep_old (E : ∀ i ≤ n, h i = g i) : ∀ i ≤ n, dep h i = dep g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a
    have p : pt h i = pt g i := pt_congr (E i a)
    by_cases c : pt g i < i
    · rw [dep_succ (p.trans_lt c),dep_succ c,p,ih _ c (by omega)]
    · have z : ∀ {f : ℕ → Kd}, ¬ pt f i < i → dep f i = 0 := fun c => by rw [dep,dif_neg c]
      rw [z c,z (by rw [p]; exact c)]
theorem Lev.lvl (H : Lev g t l) (G : Good g (n+1)) (a : 1 ≤ t) (b : t ≤ n) : lvl g t = l := by
  induction H with
  | one e f => rw [Shape.lvl,e]; dsimp only; rw [f]
  | up e f _ ih =>
    have := ref_K G a b e; have := ref_S G (by omega) (by omega) f
    rw [Shape.lvl,e]; dsimp only; rw [f]; dsimp only
    rw [dif_pos (by omega),ih (by omega) (by omega)]
theorem S_lev (G : Good g (n+1)) (a : 1 ≤ m) (b : m ≤ n) (e : g m = S t z) : ∃ l, Lev g t l := by
  have := (law_S e).mp (G m a (by omega))
  exact key_lev G t (by omega) (by omega) this.2.2.2.1
theorem num_old (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a : 1 ≤ i) (b : i ≤ n) : num W h i = num W g i := by
  cases e : g i with
  | S t z =>
    have r := ref_S G a b e
    obtain ⟨l,L⟩ := S_lev G a b e
    rw [num_S e,num_S ((E i b).trans e),L.lvl G (by omega) (by omega),(L.old G E (by omega) (by omega)).lvl (n:=n) (G.congr fun i l => E i (by omega)) (by omega) (by omega)]
  | _ => unfold num; rw [E i b,e]

/-- Rows that refer to `st` or later are deeper than `st`. -/
theorem dep_ov (o : ∀ i, st < i → i ≤ m → st ≤ pt g i ∧ pt g i < i) : ∀ i, st < i → i ≤ m → dep g st < dep g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a b
    have := o i a b
    rw [dep_succ this.2]
    rcases this.1.eq_or_lt with c|c
    · rw [← c]; omega
    · have := ih _ this.2 c (by omega); omega

theorem CoreL.top (C : CoreL W g n) (a : 1 ≤ m) (b : m ≤ n) (e : g m = S t z) : num W g m ≤ W+1 := by
  have r := ref_S C.good a b e
  obtain ⟨l,L⟩ := S_lev C.good a b e
  have := C.wt t 0 l r.1 (by omega) L (fun j h => by omega)
  rw [num_S e,L.lvl C.good (by omega) (by omega)]; omega
/-- The rows after row `z` and before a reference to `z` are deeper than `z`. -/
theorem CoreL.deep (C : CoreL W g n) (a : 1 ≤ m) (b : m ≤ n) (e : link (g m) = some z) : ∀ i, z < i → i ≤ m → dep g z < dep g i := by
  refine dep_ov fun i x y => ?_
  have l := pt_lt (C.good m a (by omega)) a
  rw [pt_link e] at l
  have := pt_lt (C.good i (by omega) (by omega)) (by omega)
  rcases y.eq_or_lt with rfl|y
  · rw [pt_link e]; omega
  · exact ⟨C.refs m z a b e i x y,this⟩
/-- If row `m` is `K b`, then every row between them that is not deeper than row `m` and the rows between them is a `K b`. -/
theorem CoreL.kids (C : CoreL W g n) (a : 1 ≤ m) (b' : m ≤ n) (e : g m = K b) (x : b < i) (y : i < m) (d : dep g i ≤ dep g b+1) : g i = K b := by
  have D := C.deep a b' (z:=b) (by rw [e]; rfl)
  have o := C.refs m b a b' (by rw [e]; rfl) i x y
  have l := pt_lt (C.good i (by omega) (by omega)) (by omega)
  refine C.keyK m b a b' e i x y ?_
  rw [dep_succ l] at d
  rcases o.eq_or_lt with q|q
  · exact q.symm
  · have := D _ q (by omega); omega

/-- Between a label and its row there are only rows with at least the number of that row. -/
def WL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop := ∀ m t z, 1 ≤ m → m ≤ n → g m = S t z → ∀ r, t < r → r < m →
  (∀ r', r < r' → r' ≤ m → dep g r ≤ dep g r') → num W g m ≤ num W g r
theorem WL.congr (H : WL W g n) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) : WL W h n := fun m t z a b e r x y lw => by
  have := ref_S G a b ((E m b).symm.trans e)
  rw [num_old G E a b,num_old G E (by omega) (by omega)]
  refine H m t z a b ((E m b).symm.trans e) r x y fun r' u v => ?_
  have := lw r' u v; rwa [dep_old E _ (by omega),dep_old E _ (by omega)] at this

section
variable (C : CoreL W g n) (X : Cop g h st en n d)
include C X
theorem Cop.dep_sh : ∀ i, st ≤ i → i < en → dep h (i+d)+dep g st = dep g i+dep h (n+1) := by
  have sh := X.sh; have le := X.le; have three := X.three
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a b
    rcases a.eq_or_lt with rfl|a
    · rw [sh]; omega
    · obtain ⟨z,e,z1,z2⟩ := X.linked C a b
      have p : pt h (i+d) = z+d := pt_link (by rw [X.new i a b,link_up (a:=st) _ e d,up_ge z1])
      have p' : pt g i = z := pt_link e
      rw [dep_succ (g:=h) (n:=i+d) (by omega),dep_succ (g:=g) (n:=i) (by omega),p,p']
      have := ih z z2 z1 (by omega); omega
theorem Cop.num_sh (sim : Sim (g st) (h (n+1))) (H : Good h (n+(en-st)+1)) : ∀ i, st ≤ i → i < en → num W h (i+d) = num W g i := by
  have sh := X.sh; have le := X.le; have three := X.three; have lt := X.lt
  have G := C.good
  have old : ∀ s, 1 ≤ s → s ≤ n → ∀ l, Lev h s l → lvl h s = lvl g s := fun s a b l L => by
    rw [L.lvl H a (by omega),((X.lev C sim L).1 a b).lvl G a b]
  intro i a b
  rcases a.eq_or_lt with rfl|a
  · rw [sh]
    rcases sim with ⟨x,x',e,e'⟩|⟨s,x,x',e,e'⟩|e
    · rw [num_N e,num_N e']
    · obtain ⟨l,L⟩ := S_lev H (by omega) (by omega) e'
      have := ref_S G (by omega) (by omega) e
      rw [num_S e,num_S e',old s (by omega) (by omega) l L]
    · cases f : g st with
      | S s x =>
        obtain ⟨l,L⟩ := S_lev H (m:=n+1) (by omega) (by omega) (e.trans f)
        have := ref_S G (by omega) (by omega) f
        rw [num_S f,num_S (e.trans f),old s (by omega) (by omega) l L]
      | _ => unfold num; rw [e,f]
  · have e' := X.new i a b
    cases f : g i with
    | S s x =>
      rw [f,Kd.up] at e'
      obtain ⟨l,L⟩ := S_lev H (by omega) (by omega) e'
      have r := ref_S G (by omega) (by omega) f
      have q := X.lev C sim L
      rw [num_S f,num_S e']
      rcases Nat.lt_or_ge s st with w|w
      · rw [up_lt w] at L q ⊢; rw [old s (by omega) (by omega) l L]
      · rw [up_ge w] at L q ⊢; rw [L.lvl H (by omega) (by omega),(q.2 s w (by omega) rfl).lvl G (by omega) (by omega)]
    | _ => rw [f] at e'; unfold num; rw [f,e']; rfl

/-- **A copy keeps the order of the subtrees.** -/
theorem NL.cop (T : SL (dep g) (num W g) n) (w : WL W g n) (H : Good h (n+(en-st)+1)) (sim : Sim (g st) (h (n+1)))
    (hd1 : ∀ r, st < r → r ≤ n → dep g st ≤ dep g r) (hd : ∀ r, st < r → r < en → dep g st < dep g r) (hn : dep g st ≤ dep h (n+1))
    (hv : ∀ p q i, 3 ≤ p → p < q → q ≤ n → q+i = n+1 → Cd (dep g) (num W g) p q → Mat (dep g) (num W g) p q i → dep g q < dep h (n+1) →
      dep h (n+1)+dep g p < dep g (p+i)+dep g q ∨ dep h (n+1)+dep g p = dep g (p+i)+dep g q ∧ num W g st < num W g (p+i))
    (hr : ∀ r, st < r → r ≤ n → (∀ r', r < r' → r' ≤ n → dep g r ≤ dep g r') → dep g r ≤ dep h (n+1) → num W g st ≤ num W g r ∧
      (num W g r = num W g st → ∀ j, r+j ≤ n+(en-st) → dep h (r+j) = dep h (st+j) ∧ num W h (r+j) = num W h (st+j))) :
    SL (dep h) (num W h) (n+(en-st)) ∧ WL W h (n+(en-st)) := by
  have sh := X.sh; have le := X.le; have three := X.three; have lt := X.lt
  have G := C.good
  have D := X.dep_sh C
  have M := X.num_sh C sim H
  have od : ∀ i ≤ n, dep h i = dep g i := dep_old X.old
  have on : ∀ i, 1 ≤ i → i ≤ n → num W h i = num W g i := fun i a b => num_old G X.old a b
  obtain ⟨c,hc⟩ : ∃ c, dep h (n+1) = dep g st+c := ⟨dep h (n+1)-dep g st,by omega⟩
  constructor
  · refine T.copy (c:=c) (d:=d) (st:=st) (en:=en) three lt le sh (fun i a b => ⟨od i b,on i (by omega) b⟩) (fun i a b => ⟨by have := D i a b; omega,M i a b⟩) ?_
      hd1 hd ?_ ?_
    · rw [← hc]; exact hv
    · exact fun p a b lw e => (hr p a b lw (by omega)).1
    · exact fun p q a b lw e1 a1 a2 e2 e3 _ j jl => by
        have K := hr p a b lw (by omega)
        exact K.2 (by omega) j jl
  · intro m t z m1 mn e r tr rm lw
    rcases Nat.lt_or_ge n m with c1|c1
    swap
    · -- an old row
      have := w.congr G X.old
      exact this m t z m1 c1 e r tr rm lw
    obtain ⟨m0,rfl⟩ : ∃ m0, m = m0+d := ⟨m-d,by omega⟩
    have m0a : st ≤ m0 := by omega
    have m0b : m0 < en := by omega
    rw [M m0 m0a m0b]
    -- the row before the copy
    obtain ⟨t0,z0,e0,ht⟩ : ∃ t0 z0, g m0 = S t0 z0 ∧ (t = t0 ∧ t0 < st ∨ st ≤ t0 ∧ t = t0+d) := by
      rcases m0a.eq_or_lt with rfl|m0a
      · rw [sh] at e
        obtain ⟨x,e'⟩ := sim.inv_S e
        have := ref_S G (by omega) (by omega) e'
        exact ⟨t,x,e',.inl ⟨rfl,by omega⟩⟩
      · rw [X.new m0 m0a m0b] at e
        obtain ⟨y,x,e1,rfl,_⟩ := up_S e
        refine ⟨y,x,e1,?_⟩
        rcases Nat.lt_or_ge y st with w|w
        · exact .inl ⟨up_lt w,w⟩
        · exact .inr ⟨w,up_ge w⟩
    have B := w m0 t0 z0 (by omega) (by omega) e0
    have rt := ref_S G (by omega) (by omega) e0
    rcases Nat.lt_or_ge n r with c2|c2
    · obtain ⟨r0,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
      rw [M r0 (by omega) (by omega)]
      refine B r0 (by omega) (by omega) fun r' u v => ?_
      have := lw (r'+d) (by omega) (by omega)
      have := D r0 (by omega) (by omega); have := D r' (by omega) (by omega); omega
    · rw [on r (by omega) c2]
      have lw' : ∀ r', r < r' → r' ≤ n → dep g r ≤ dep g r' := fun r' u v => by
        have := lw r' u (by omega); rwa [od r c2,od r' v] at this
      have l1 := lw (n+1) (by omega) (by omega)
      rw [od r c2] at l1
      have tt : t = t0 ∧ t0 < st := ht.resolve_right (by omega)
      have B1 : num W g m0 ≤ num W g st := by
        rcases m0a.eq_or_lt with rfl|m0a
        · exact le_rfl
        · exact B st (by omega) m0a fun r' u v => hd1 r' u (by omega)
      rcases Nat.lt_trichotomy r st with v|rfl|v
      · exact B r (by omega) (by omega) fun r' u v => lw' r' u (by omega)
      · exact B1
      · exact B1.trans (hr r v c2 lw' l1).1
end
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.NL.cop
