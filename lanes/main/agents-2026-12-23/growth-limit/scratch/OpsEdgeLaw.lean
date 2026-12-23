import LogicUnity.CrossRepo.RoadCrossRootOpsGrowStep
/-!
# CROSS-ROOT: a law with a bound on the tapes below the seed

Tapes are given by their shapes `g`. A head is a row `K y` over a row `N` or `S`; its level is `Lev`. `CoreL W g n`: a list of laws on the first `n` rows, among them
* `lab`: the label `t` of a row `S t z` is one of the labels `Bs`, `AncL` that `z` allows;
* `next`: after a pair `F t`, `K` the next row refers to `t` or to an earlier row;
* `run`: the pairs of a head stand directly after it, one after the other;
* `wt`: the level of a head and the number of its pairs are together at most `W`.
**`CoreL.cop`**: a copy of rows, as rules 4 and 5 make it, keeps these laws.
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
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b d q r s t y z st en x l j p i W N' : ℕ}

/-- The level of a head: 1 over a row `N`, one more than the level of `s` over a row `S s _`. -/
inductive Lev (g : ℕ → Kd) : ℕ → ℕ → Prop
  | one {t y a : ℕ} : g t = K y → g y = N a → Lev g t 1
  | up {t y a s l : ℕ} : g t = K y → g y = S s a → Lev g s l → Lev g t (l+1)
/-- `t` is ancestor number `j` of the head `s`. -/
inductive AncL (g : ℕ → Kd) : ℕ → ℕ → ℕ → Prop
  | self (s : ℕ) : AncL g s 0 s
  | up {s y a s' j t : ℕ} : g s = K y → g y = S s' a → AncL g s' j t → AncL g s (j+1) t
/-- The first label that row `z` allows. -/
inductive Bs (g : ℕ → Kd) : ℕ → ℕ → Prop
  | here {z t : ℕ} : g z = F t → Bs g z t
  | head {z y s a : ℕ} : g z = K y → g y = S s a → Bs g z s
  | node {z a s : ℕ} : g z = N a → Bs g a s → Bs g z s
  | side {z x a s : ℕ} : g z = S x a → Bs g a s → Bs g z s
/-- `p` pairs `F t`, `K` directly after row `t`. -/
def RunL (g : ℕ → Kd) (t p : ℕ) : Prop := ∀ j < p, g (t+1+2*j) = F t ∧ g (t+2+2*j) = K (t+1+2*j)

/-- The laws on the first `n` rows, with the bound `W`. -/
structure CoreL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Good g (n+1)
  noV : ∀ m, 1 ≤ m → m ≤ n → g m ≠ V
  refs : ∀ m z, 1 ≤ m → m ≤ n → link (g m) = some z → ∀ i, z < i → i < m → z ≤ pt g i
  keyK : ∀ m b, 1 ≤ m → m ≤ n → g m = K b → ∀ i, b < i → i < m → pt g i = b → g i = K b
  lab : ∀ m t z, 1 ≤ m → m ≤ n → g m = S t z → ∃ s j, Bs g z s ∧ AncL g s j t
  next : ∀ q t, 1 ≤ q → q+2 ≤ n → g q = F t → g (q+1) = K q → pt g (q+2) ≤ t
  run : ∀ q t, 1 ≤ q → q+1 ≤ n → g q = F t → g (q+1) = K q → ∃ p, q = t+1+2*p ∧ RunL g t p
  wt : ∀ t p l, 3 ≤ t → t+2*p ≤ n → Lev g t l → RunL g t p → l+p ≤ W

/-! ## Looking back only -/

theorem ref_K (G : Good g (n+1)) (p : 1 ≤ m) (l : m ≤ n) (e : g m = K b) : 3 ≤ b ∧ b < m := by
  have := (law_K e).mp (G m p (by omega)); exact ⟨this.1,this.2.1⟩
theorem ref_F (G : Good g (n+1)) (p : 1 ≤ m) (l : m ≤ n) (e : g m = F b) : 3 ≤ b ∧ b < m := by
  have := (law_F e).mp (G m p (by omega)); exact ⟨this.1,this.2.1⟩
theorem ref_N (G : Good g (n+1)) (p : 1 ≤ m) (l : m ≤ n) (e : g m = N b) : 3 ≤ b ∧ b < m := by
  have := (law_N e).mp (G m p (by omega)); exact ⟨this.1,this.2.1⟩
theorem ref_S (G : Good g (n+1)) (p : 1 ≤ m) (l : m ≤ n) (e : g m = S t b) : 3 ≤ t ∧ t < b ∧ b < m := by
  have := (law_S e).mp (G m p (by omega)); exact ⟨this.1,this.2.1,this.2.2.1⟩

theorem Lev.old (H : Lev g t l) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a : 1 ≤ t) (b : t ≤ n) : Lev h t l := by
  induction H with
  | one e f => have := ref_K G a b e; exact .one (by rw [E _ b,e]) (by rw [E _ (by omega),f])
  | up e f _ ih =>
    have := ref_K G a b e; have := ref_S G (by omega) (by omega) f
    exact .up (by rw [E _ b,e]) (by rw [E _ (by omega),f]) (ih (by omega) (by omega))
theorem AncL.old (H : AncL g s j t) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a : 1 ≤ s) (b : s ≤ n) : AncL h s j t := by
  induction H with
  | self => exact .self _
  | up e f _ ih =>
    have := ref_K G a b e; have := ref_S G (by omega) (by omega) f
    exact .up (by rw [E _ b,e]) (by rw [E _ (by omega),f]) (ih (by omega) (by omega))
theorem Bs.lt (H : Bs g z s) (G : Good g (n+1)) (a : 1 ≤ z) (b : z ≤ n) : 3 ≤ s ∧ s < z := by
  induction H with
  | here e => exact ref_F G a b e
  | head e f => have := ref_K G a b e; have := ref_S G (by omega) (by omega) f; omega
  | node e _ ih => have := ref_N G a b e; have := ih (by omega) (by omega); omega
  | side e _ ih => have := ref_S G a b e; have := ih (by omega) (by omega); omega
theorem Bs.old (H : Bs g z s) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a : 1 ≤ z) (b : z ≤ n) : Bs h z s := by
  induction H with
  | here e => exact .here (by rw [E _ b,e])
  | head e f => have := ref_K G a b e; exact .head (by rw [E _ b,e]) (by rw [E _ (by omega),f])
  | node e _ ih => have := ref_N G a b e; exact .node (by rw [E _ b,e]) (ih (by omega) (by omega))
  | side e _ ih => have := ref_S G a b e; exact .side (by rw [E _ b,e]) (ih (by omega) (by omega))
theorem AncL.le (H : AncL g s j t) (G : Good g (n+1)) (a : 3 ≤ s) (b : s ≤ n) : 3 ≤ t ∧ t ≤ s := by
  induction H with
  | self => omega
  | up e f _ ih => have := ref_K G (by omega) b e; have := ref_S G (by omega) (by omega) f; have := ih (by omega) (by omega); omega
theorem AncL.trans {i j : ℕ} (H : AncL g s i t) (H' : AncL g t j x) : ∃ k, AncL g s k x := by
  induction H with
  | self => exact ⟨_,H'⟩
  | up e f _ ih => obtain ⟨k,w⟩ := ih H'; exact ⟨_,.up e f w⟩

theorem CoreL.pre (C : CoreL W g n) (l : m ≤ n) : CoreL W g m :=
  ⟨C.good.mono (by omega),fun i a b => C.noV i a (by omega),fun i z a b => C.refs i z a (by omega),fun i z a b => C.keyK i z a (by omega),
    fun i t z a b => C.lab i t z a (by omega),fun q t a b => C.next q t a (by omega),fun q t a b => C.run q t a (by omega),
    fun t p l a b => C.wt t p l a (by omega)⟩

/-! ## A copy of the rows from `st` to `en-1` -/

/-- `h` has the first `n` rows of `g`, then a row `n+1`, then the rows `st+1, …, en-1` of `g`, moved by `d`. -/
structure Cop (g h : ℕ → Kd) (st en n d : ℕ) : Prop where
  three : 3 ≤ st
  lt : st < en
  le : en ≤ n+1
  sh : st+d = n+1
  old : ∀ i ≤ n, h i = g i
  new : ∀ i, st < i → i < en → h (i+d) = (g i).up st d
  ov : ∀ i, st < i → i < en → st ≤ pt g i

/-- The two rows have the same kind and the same label. -/
def Sim (k k' : Kd) : Prop := (∃ a a', k = N a ∧ k' = N a') ∨ (∃ s a a', k = S s a ∧ k' = S s a') ∨ k' = k

theorem Sim.inv_N (H : Sim k k') (e : k' = N a) : ∃ a', k = N a' := by
  rcases H with ⟨x,_,f,_⟩|⟨_,_,_,_,f⟩|f
  · exact ⟨x,f⟩
  · rw [f] at e; cases e
  · exact ⟨a,by rw [← f,e]⟩
theorem Sim.inv_S (H : Sim k k') (e : k' = S s a) : ∃ a', k = S s a' := by
  rcases H with ⟨_,_,_,f⟩|⟨_,x,_,f,f'⟩|f
  · rw [f] at e; cases e
  · rw [f'] at e; cases e; exact ⟨x,f⟩
  · exact ⟨a,by rw [← f,e]⟩
theorem Sim.inv_K (H : Sim k k') (e : k' = K a) : k = K a := by
  rcases H with ⟨_,_,_,f⟩|⟨_,x,_,f,f'⟩|f
  · rw [f] at e; cases e
  · rw [f'] at e; cases e
  · rw [← f,e]
theorem Sim.to_S (H : Sim k k') (e : k = S s a) : ∃ a', k' = S s a' := by
  rcases H with ⟨_,_,f,_⟩|⟨_,_,x,f,f'⟩|f
  · rw [f] at e; cases e
  · rw [f] at e; cases e; exact ⟨x,f'⟩
  · exact ⟨a,by rw [f,e]⟩
theorem Sim.to_K (H : Sim k k') (e : k = K a) : k' = K a := by
  rcases H with ⟨_,_,f,_⟩|⟨_,_,_,f,_⟩|f
  · rw [f] at e; cases e
  · rw [f] at e; cases e
  · rw [f,e]

theorem up_N (e : k.up a d = N b) : ∃ x, k = N x ∧ b = up a d x := by cases k <;> cases e; exact ⟨_,rfl,rfl⟩
theorem up_K (e : k.up a d = K b) : ∃ x, k = K x ∧ b = up a d x := by cases k <;> cases e; exact ⟨_,rfl,rfl⟩
theorem up_F (e : k.up a d = F b) : ∃ x, k = F x ∧ b = up a d x := by cases k <;> cases e; exact ⟨_,rfl,rfl⟩
theorem up_S (e : k.up a d = S s b) : ∃ y x, k = S y x ∧ s = up a d y ∧ b = up a d x := by cases k <;> cases e; exact ⟨_,_,rfl,rfl,rfl⟩
theorem up_V (e : k.up a d = V) : k = V := by cases k <;> cases e; rfl

section
variable (C : CoreL W g n) (X : Cop g h st en n d)
include C X

theorem Cop.linked (a : st < i) (b : i < en) : ∃ z, link (g i) = some z ∧ st ≤ z ∧ z < i := by
  have L := C.good i (by omega) (by have := X.le; omega)
  have o := X.ov i a b
  have := X.three
  have v := C.noV i (by omega) (by have := X.le; omega)
  have lt := pt_lt L (by omega)
  cases e : g i with
  | B => have := (law_B e).mp L; omega
  | R => rw [pt_R e] at o; omega
  | V => exact absurd e v
  | N z => rw [pt_N e] at o lt; exact ⟨z,rfl,o,lt⟩
  | K z => rw [pt_K e] at o lt; exact ⟨z,rfl,o,lt⟩
  | F z => rw [pt_F e] at o lt; exact ⟨z,rfl,o,lt⟩
  | S t z => rw [pt_S e] at o lt; exact ⟨z,rfl,o,lt⟩

theorem Cop.ptn (a : st < i) (b : i < en) : pt h (i+d) = pt g i+d := by
  obtain ⟨z,e,u,_⟩ := X.linked C a b
  have := link_up (a:=st) _ e d
  rw [← X.new i a b] at this
  rw [pt_link this,pt_link e,up_ge u]


omit C in
/-- A row of the new part. -/
theorem Cop.split (_ : 1 ≤ m) (b : m ≤ n+(en-st)) : m ≤ n ∨ m = n+1 ∨ ∃ i, st < i ∧ i < en ∧ m = i+d := by
  have := X.sh; have := X.lt; have := X.le
  rcases Nat.lt_trichotomy m (n+1) with c|c|c
  · exact .inl (by omega)
  · exact .inr (.inl c)
  · exact .inr (.inr ⟨m-d,by omega,by omega,by omega⟩)

theorem Cop.lev (sim : Sim (g st) (h (n+1))) (H : Lev h x l) :
    (1 ≤ x → x ≤ n → Lev g x l) ∧ ∀ t, st ≤ t → t < en → x = t+d → Lev g t l := by
  have sh := X.sh; have lt := X.lt; have le := X.le; have three := X.three
  have G := C.good
  induction H with
  | @one x y a e f =>
    refine ⟨fun p q => ?_,fun t p q r => ?_⟩
    · rw [X.old x q] at e
      have := ref_K G p q e
      rw [X.old y (by omega)] at f
      exact .one e f
    · subst r
      rcases p.eq_or_lt with rfl|p
      · rw [sh] at e
        have e := sim.inv_K e
        have := ref_K G (by omega) (by omega) e
        rw [X.old y (by omega)] at f
        exact .one e f
      · rw [X.new t p q] at e
        obtain ⟨y0,e0,rfl⟩ := up_K e
        have o := X.ov t p q; rw [pt_K e0] at o
        have := ref_K G (by omega) (by omega) e0
        rw [up_ge o] at f
        rcases o.eq_or_lt with rfl|o
        · rw [sh] at f; obtain ⟨_,f⟩ := sim.inv_N f; exact .one e0 f
        · rw [X.new y0 o (by omega)] at f; obtain ⟨_,f,_⟩ := up_N f; exact .one e0 f
  | @up x y a s l e f _ ih =>
    refine ⟨fun p q => ?_,fun t p q r => ?_⟩
    · rw [X.old x q] at e
      have := ref_K G p q e
      rw [X.old y (by omega)] at f
      have := ref_S G (by omega) (by omega) f
      exact .up e f (ih.1 (by omega) (by omega))
    · subst r
      rcases p.eq_or_lt with rfl|p
      · rw [sh] at e
        have e := sim.inv_K e
        have := ref_K G (by omega) (by omega) e
        rw [X.old y (by omega)] at f
        have := ref_S G (by omega) (by omega) f
        exact .up e f (ih.1 (by omega) (by omega))
      · rw [X.new t p q] at e
        obtain ⟨y0,e0,rfl⟩ := up_K e
        have o := X.ov t p q; rw [pt_K e0] at o
        have := ref_K G (by omega) (by omega) e0
        rw [up_ge o] at f
        rcases o.eq_or_lt with rfl|o
        · rw [sh] at f; obtain ⟨_,f⟩ := sim.inv_S f
          have := ref_S G (by omega) (by omega) f
          exact .up e0 f (ih.1 (by omega) (by omega))
        · rw [X.new y0 o (by omega)] at f; obtain ⟨s0,_,f,c,_⟩ := up_S f
          have := ref_S G (by omega) (by omega) f
          rcases Nat.lt_or_ge s0 st with w|w
          · rw [up_lt w] at c; subst c; exact .up e0 f (ih.1 (by omega) (by omega))
          · rw [up_ge w] at c; exact .up e0 f (ih.2 s0 w (by omega) c)

theorem Cop.anc (sim : Sim (g st) (h (n+1))) (H : AncL g s j t) (a : 3 ≤ s) (b : s < en) : AncL h (up st d s) j (up st d t) := by
  have sh := X.sh; have lt := X.lt; have le := X.le; have three := X.three
  have G := C.good
  have low : ∀ {s j t}, AncL g s j t → 3 ≤ s → s < st → AncL h s j (up st d t) := fun H a b => by
    have := H.le G a (by omega)
    rw [up_lt (by omega)]; exact H.old G X.old (by omega) (by omega)
  induction H with
  | self => exact .self _
  | @up s y x s' j t e f H ih =>
    rcases Nat.lt_or_ge s st with w|w
    · rw [up_lt w]; exact low (.up e f H) a w
    have k1 := ref_K G (by omega) (by omega) e
    have k2 := ref_S G (by omega) (by omega) f
    have ih := ih (by omega) (by omega)
    rcases w.eq_or_lt with rfl|w
    · rw [up_ge le_rfl]
      rw [up_lt (by omega)] at ih
      exact .up (by rw [sh]; exact sim.to_K e) (by rw [X.old y (by omega)]; exact f) ih
    · have o := X.ov s w b; rw [pt_K e] at o
      have e' := X.new s w b
      rw [e,Kd.up,up_ge o] at e'
      rw [up_ge w.le]
      rcases o.eq_or_lt with rfl|o
      · obtain ⟨_,f'⟩ := sim.to_S f
        rw [up_lt (by omega)] at ih
        exact .up e' (by rw [sh]; exact f') ih
      · have f' := X.new y o (by omega)
        rw [f] at f'
        exact .up e' f' ih

/-- The chain of labels is copied, if it does not go through row `st` by a row `N st` or `S _ st`. -/
theorem Cop.bs (sim : Sim (g st) (h (n+1)))
    (thr : ∀ i, st < i → i < en → (g i = N st ∨ ∃ x, g i = S x st) → ∀ s, Bs g st s → Bs h (n+1) s)
    (H : Bs g z s) (a : st < z) (b : z < en) : Bs h (z+d) (up st d s) := by
  have sh := X.sh; have lt := X.lt; have le := X.le; have three := X.three
  have G := C.good
  induction H with
  | @here z t e => exact .here (by rw [X.new z a b,e]; rfl)
  | @head z y s x e f =>
    have k1 := ref_K G (by omega) (by omega) e
    have k2 := ref_S G (by omega) (by omega) f
    have o := X.ov z a b; rw [pt_K e] at o
    have e' := X.new z a b
    rw [e,Kd.up,up_ge o] at e'
    rcases o.eq_or_lt with rfl|o
    · obtain ⟨_,f'⟩ := sim.to_S f
      rw [up_lt (by omega)]
      exact .head e' (by rw [sh]; exact f')
    · have f' := X.new y o (by omega)
      rw [f] at f'
      exact .head e' f'
  | @node z y s e H ih =>
    have k1 := ref_N G (by omega) (by omega) e
    have o := X.ov z a b; rw [pt_N e] at o
    have e' := X.new z a b
    rw [e,Kd.up,up_ge o] at e'
    rcases o.eq_or_lt with rfl|o
    · have := H.lt G (by omega) (by omega)
      rw [up_lt (by omega)]
      exact .node e' (by rw [sh]; exact thr z a b (.inl e) s H)
    · exact .node e' (ih o (by omega))
  | @side z x y s e H ih =>
    have k1 := ref_S G (by omega) (by omega) e
    have o := X.ov z a b; rw [pt_S e] at o
    have e' := X.new z a b
    rw [e,Kd.up,up_ge o] at e'
    rcases o.eq_or_lt with rfl|o
    · have := H.lt G (by omega) (by omega)
      rw [up_lt (by omega)]
      exact .side e' (by rw [sh]; exact thr z a b (.inr ⟨x,e⟩) s H)
    · exact .side e' (ih o (by omega))

/-- **A copy keeps the laws.** -/
theorem CoreL.cop (H : Good h (n+(en-st)+1)) (n3 : 3 ≤ n) (sim : Sim (g st) (h (n+1)))
    (thr : ∀ i, st < i → i < en → (g i = N st ∨ ∃ x, g i = S x st) → ∀ s, Bs g st s → Bs h (n+1) s)
    (nv : h (n+1) ≠ V)
    (ovk : ∀ z, link (h (n+1)) = some z → ∀ i, z < i → i < n+1 → z ≤ pt g i)
    (kyk : ∀ b, h (n+1) = K b → ∀ i, b < i → i < n+1 → pt g i = b → g i = K b)
    (labk : ∀ t z, h (n+1) = S t z → ∃ s j, Bs g z s ∧ AncL g s j t)
    (nk : ∀ t, g (n-1) = F t → g n = K (n-1) → pt h (n+1) ≤ t)
    (s1 : ∀ t, g n = F t → h (n+1) ≠ K n)
    (s2 : ∀ t, g st = F t → st+1 < en → g (st+1) ≠ K st) : CoreL W h (n+(en-st)) := by
  have sh := X.sh; have lt := X.lt; have le := X.le; have three := X.three
  have G := C.good
  have Gn : Good h (n+1+1) := H.mono (by omega)
  have ptold : ∀ i ≤ n, pt h i = pt g i := fun i l => pt_congr (X.old i l)
  have s2' : ∀ t, h (n+1) = F t → n+2 ≤ n+(en-st) → h (n+2) ≠ K (n+1) := fun t e l f => by
    have e : g st = F t := by
      rcases sim with ⟨_,_,_,f⟩|⟨_,x,_,_,f⟩|f
      · rw [f] at e; cases e
      · rw [f] at e; cases e
      · rw [← f,e]
    have q := X.new (st+1) (by omega) (by omega)
    rw [show st+1+d = n+2 by omega,f] at q
    obtain ⟨x,q1,q2⟩ := up_K q.symm
    have o := X.ov (st+1) (by omega) (by omega); rw [pt_K q1] at o
    rw [up_ge o] at q2
    obtain rfl : x = st := by omega
    exact s2 t e (by omega) q1
  -- pairs in the new part
  have pr : ∀ q t, 1 ≤ q → q+1 ≤ n+(en-st) → h q = F t → h (q+1) = K q → q+1 ≤ n ∨ ∃ i x, st < i ∧ i+1 < en ∧ q = i+d ∧ g i = F x ∧ g (i+1) = K i ∧ st ≤ x ∧ x < i ∧ t = x+d := by
    intro q t a b e f
    rcases X.split a (by omega) with c|rfl|⟨i,i1,i2,rfl⟩
    · rcases c.eq_or_lt with rfl|c
      · exact absurd f (s1 t (by rw [← X.old _ le_rfl]; exact e))
      · exact .inl c
    · exact absurd f (s2' t e b)
    · rw [X.new i i1 i2] at e
      obtain ⟨x,e1,e2⟩ := up_F e
      have o := X.ov i i1 i2; rw [pt_F e1] at o
      rw [up_ge o] at e2
      rw [show i+d+1 = i+1+d by omega,X.new (i+1) (by omega) (by omega)] at f
      obtain ⟨x',f1,f2⟩ := up_K f
      have o' := X.ov (i+1) (by omega) (by omega); rw [pt_K f1] at o'
      rw [up_ge o'] at f2
      obtain rfl : x' = i := by omega
      exact .inr ⟨x',x,i1,by omega,rfl,e1,f1,o,(ref_F G (by omega) (by omega) e1).2,e2⟩
  refine ⟨H,fun m a b => ?_,fun m z a b e i i1 i2 => ?_,fun m z a b e i i1 i2 e' => ?_,fun m t z a b e => ?_,fun q t a b e f => ?_,fun q t a b e f => ?_,fun t p l a b L r => ?_⟩
  · rcases X.split a b with c|rfl|⟨i,i1,i2,rfl⟩
    · rw [X.old _ c]; exact C.noV m a c
    · exact nv
    · rw [X.new i i1 i2]; exact fun q => C.noV i (by omega) (by omega) (up_V q)
  · rcases X.split a b with c|rfl|⟨u,u1,u2,rfl⟩
    · rw [X.old _ c] at e; rw [ptold i (by omega)]; exact C.refs m z a c e i i1 i2
    · rw [ptold i (by omega)]; exact ovk z e i i1 i2
    · obtain ⟨z0,e0,z1,z2⟩ := X.linked C u1 u2
      have := link_up (a:=st) _ e0 d
      rw [← X.new u u1 u2,e,up_ge z1] at this
      obtain rfl : z = z0+d := Option.some.inj this
      obtain ⟨v,rfl⟩ : ∃ v, i = v+d := ⟨i-d,by omega⟩
      rw [X.ptn C (by omega) (by omega)]
      have := C.refs u z0 (by omega) (by omega) e0 v (by omega) (by omega)
      omega
  · rcases X.split a b with c|rfl|⟨u,u1,u2,rfl⟩
    · rw [X.old _ c] at e; rw [ptold i (by omega)] at e'; rw [X.old i (by omega)]; exact C.keyK m z a c e i i1 i2 e'
    · rw [ptold i (by omega)] at e'; rw [X.old i (by omega)]; exact kyk z e i i1 i2 e'
    · rw [X.new u u1 u2] at e
      obtain ⟨z0,e0,e1⟩ := up_K e
      have o := X.ov u u1 u2; rw [pt_K e0] at o
      rw [up_ge o] at e1; subst e1
      obtain ⟨v,rfl⟩ : ∃ v, i = v+d := ⟨i-d,by omega⟩
      rw [X.ptn C (by omega) (by omega)] at e'
      rw [X.new v (by omega) (by omega),C.keyK u z0 (by omega) (by omega) e0 v (by omega) (by omega) (by omega),Kd.up,up_ge o]
  · rcases X.split a b with c|rfl|⟨u,u1,u2,rfl⟩
    · rw [X.old _ c] at e
      have := ref_S G a c e
      obtain ⟨s,j,w1,w2⟩ := C.lab m t z a c e
      have := w1.lt G (by omega) (by omega)
      exact ⟨s,j,w1.old G X.old (by omega) (by omega),w2.old G X.old (by omega) (by omega)⟩
    · have := (law_S e).mp (Gn _ (by omega) (by omega))
      obtain ⟨s,j,w1,w2⟩ := labk t z e
      have := w1.lt G (by omega) (by omega)
      exact ⟨s,j,w1.old G X.old (by omega) (by omega),w2.old G X.old (by omega) (by omega)⟩
    · rw [X.new u u1 u2] at e
      obtain ⟨t0,z0,e0,rfl,rfl⟩ := up_S e
      have o := X.ov u u1 u2; rw [pt_S e0] at o
      have r := ref_S G (by omega) (by omega) e0
      obtain ⟨s,j,w1,w2⟩ := C.lab u t0 z0 (by omega) (by omega) e0
      have w3 := w1.lt G (by omega) (by omega)
      refine ⟨up st d s,j,?_,X.anc C sim w2 w3.1 (by omega)⟩
      rcases o.eq_or_lt with rfl|o
      · rw [up_ge le_rfl,sh,up_lt (by omega)]
        exact thr u u1 u2 (.inr ⟨t0,e0⟩) s w1
      · rw [up_ge o.le]; exact X.bs C sim thr w1 o (by omega)
  · rcases pr q t a (by omega) e f with c|⟨i,x,i1,i2,rfl,e1,f1,o,xi,rfl⟩
    · rcases Nat.lt_or_ge n (q+2) with c'|c'
      · obtain rfl : n = q+1 := by omega
        exact nk t (by rw [← X.old _ (by omega)]; exact e) (by rw [← X.old _ le_rfl]; exact f)
      · rw [ptold _ c']; rw [X.old _ (by omega)] at e f; exact C.next q t a c' e f
    · rw [show i+d+2 = i+2+d by omega,X.ptn C (by omega) (by omega)]
      have := C.next i x (by omega) (by omega) e1 f1
      omega
  · rcases pr q t a b e f with c|⟨i,x,i1,i2,rfl,e1,f1,o,xi,rfl⟩
    · rw [X.old _ (by omega)] at e f
      obtain ⟨p,p1,p2⟩ := C.run q t a c e f
      exact ⟨p,p1,fun j l => by rw [X.old _ (by omega),X.old _ (by omega)]; exact p2 j l⟩
    · obtain ⟨p,p1,p2⟩ := C.run i x (by omega) (by omega) e1 f1
      refine ⟨p,by omega,fun j l => ?_⟩
      obtain ⟨c1,c2⟩ := p2 j l
      rw [show x+d+1+2*j = x+1+2*j+d by omega,show x+d+2+2*j = x+2+2*j+d by omega,X.new _ (by omega) (by omega),X.new _ (by omega) (by omega),c1,c2,
        Kd.up,Kd.up,up_ge o,up_ge (by omega)]
      exact ⟨rfl,rfl⟩
  · have lv := X.lev C sim L
    rcases Nat.lt_or_ge n t with c|c
    · -- a head of the new part
      obtain ⟨u,rfl⟩ : ∃ u, t = u+d := ⟨t-d,by omega⟩
      refine C.wt u p l (by omega) (by omega) (lv.2 u (by omega) (by omega) rfl) fun j lj => ?_
      obtain ⟨c1,c2⟩ := r j lj
      rw [show u+d+1+2*j = u+1+2*j+d by omega,X.new _ (by omega) (by omega)] at c1
      rw [show u+d+2+2*j = u+2+2*j+d by omega,X.new _ (by omega) (by omega),show u+d+1+2*j = u+1+2*j+d by omega] at c2
      obtain ⟨x,c3,c4⟩ := up_F c1
      obtain ⟨x',c5,c6⟩ := up_K c2
      have o := X.ov (u+1+2*j) (by omega) (by omega); rw [pt_F c3] at o
      have o' := X.ov (u+2+2*j) (by omega) (by omega); rw [pt_K c5] at o'
      rw [up_ge o] at c4; rw [up_ge o'] at c6
      obtain rfl : x = u := by omega
      obtain rfl : x' = x+1+2*j := by omega
      exact ⟨c3,c5⟩
    · -- an old head: its pairs are old
      have all : ∀ j < p, t+2+2*j ≤ n := fun j lj => by
        obtain ⟨c1,c2⟩ := r j lj
        rcases pr (t+1+2*j) t (by omega) (by omega) c1 (by rw [show t+1+2*j+1 = t+2+2*j by omega]; exact c2) with c'|⟨i,x,_,_,_,_,_,_,_,c'⟩ <;> omega
      have : t+2*p ≤ n := by
        rcases Nat.eq_zero_or_pos p with rfl|c'
        · omega
        · have := all (p-1) (by omega); omega
      refine C.wt t p l a this (lv.1 (by omega) c) fun j lj => ?_
      have := all j lj
      rw [← X.old _ (by omega),← X.old (t+2+2*j) (by omega)]; exact r j lj
end
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.CoreL.cop
