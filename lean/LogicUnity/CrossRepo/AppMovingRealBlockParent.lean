import Mathlib

/-! Parents in a direct limit of finite initial segments of `ℕ`.

Stage `n` carries the values `0 … N n - 1`; the bonding map `f n` is strictly
increasing there, lands below `N (n+1)` and fixes `0`. An element of the
direct limit is a pair (stage, value). A *jump* at `(s, p)` is a gap
`f s (p-1) + 1 < f s p`: new elements are born just below the image of `p`.

**Parent lemma.** If the limit order has an infinite descending sequence,
then so do its jump points. Every element of a descent is eventually born
after any fixed stage (a fixed stage is finite); the least element of the
stage before its birth that lies above it is a jump point (the parent),
and the parents of a suitably thinned descent descend again. No property
of the bonding maps beyond strict monotonicity is used. -/
namespace LogicUnity.CrossRepo.AppMovingRealBlockParent

variable (f : ℕ → ℕ → ℕ) (N : ℕ → ℕ)

/-- Transport from stage `n` by `e` steps. -/
def It (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | e+1, d => f (n+e) (It n e d)

structure Sys : Prop where
  mono : ∀ n a b, a < b → b < N n → f n a < f n b
  bound : ∀ n a, a < N n → f n a < N (n+1)
  zero : ∀ n, f n 0=0

/-- Strict order of the direct limit (the second element is the larger). -/
def Lt (y z : ℕ × ℕ) : Prop := ∃ e, y.1=z.1+e ∧ y.2 < It f z.1 e z.2

def Le (y z : ℕ × ℕ) : Prop := ∃ e, y.1=z.1+e ∧ y.2≤It f z.1 e z.2

/-- A jump point. -/
def Jump (y : ℕ × ℕ) : Prop := 0 < y.2 ∧ y.2 < N y.1 ∧ f y.1 (y.2-1)+1 < f y.1 y.2

variable {f N}

theorem It_add (n a b d : ℕ) : It f n (a+b) d=It f (n+a) b (It f n a d) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change f (n+(a+b)) (It f n (a+b) d)=f (n+a+b) (It f (n+a) b (It f n a d))
    rw [ih,Nat.add_assoc]

theorem It_bound (S : Sys f N) {n d : ℕ} (hd : d < N n) (e : ℕ) : It f n e d < N (n+e) := by
  induction e with
  | zero => exact hd
  | succ e ih => exact S.bound _ _ ih

theorem It_comp {n m : ℕ} (nm : n ≤ m) (b d : ℕ) :
    It f m b (It f n (m-n) d)=It f n (m-n+b) d := by
  rw [It_add,Nat.add_sub_cancel' nm]

theorem It_bound' (S : Sys f N) {n m d : ℕ} (nm : n ≤ m) (hd : d < N n) :
    It f n (m-n) d < N m := by
  have := It_bound S hd (m-n)
  rwa [Nat.add_sub_cancel' nm] at this

theorem It_mono (S : Sys f N) {n a b : ℕ} (ab : a < b) (hb : b < N n) (e : ℕ) :
    It f n e a < It f n e b := by
  induction e with
  | zero => exact ab
  | succ e ih => exact S.mono _ _ _ ih (It_bound S hb e)

theorem It_zero (S : Sys f N) (n e : ℕ) : It f n e 0=0 := by
  induction e with
  | zero => rfl
  | succ e ih => change f (n+e) (It f n e 0)=0; rw [ih,S.zero]

theorem It_lt_iff (S : Sys f N) {n a b : ℕ} (ha : a < N n) (hb : b < N n) (e : ℕ) :
    It f n e a < It f n e b ↔ a < b := by
  constructor
  · intro h
    by_contra! no
    rcases eq_or_lt_of_le no with q|q
    · rw [q] at h; exact lt_irrefl _ h
    · exact (lt_asymm h) (It_mono S q ha e)
  · exact fun h => It_mono S h hb e

theorem It_le_iff (S : Sys f N) {n a b : ℕ} (ha : a < N n) (hb : b < N n) (e : ℕ) :
    It f n e a≤It f n e b ↔ a≤b := by
  rw [←not_lt,←not_lt,It_lt_iff S hb ha]

/-- A natural-number sequence cannot strictly decrease forever. -/
theorem no_nat_descent (c : ℕ → ℕ) (h : ∀ i, c (i+1) < c i) : False := by
  have k : ∀ i, c i+i≤c 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := h i; omega
  have := k (c 0+1)
  omega

section Descent

variable (S : Sys f N) (x : ℕ → ℕ × ℕ) (valid : ∀ i, (x i).2 < N (x i).1)
  (step : ∀ i, Lt f (x (i+1)) (x i))
include S valid step

omit S valid in
theorem stage_le {i j : ℕ} (ij : i≤j) : (x i).1≤(x j).1 := by
  induction ij with
  | refl => exact le_rfl
  | @step m _ ih =>
    obtain ⟨e,s,_⟩ := step m
    change (x i).1 ≤ (x (m+1)).1
    omega

theorem chain_lt {i j : ℕ} (ij : i < j) :
    (x j).2 < It f (x i).1 ((x j).1-(x i).1) (x i).2 := by
  induction ij with
  | refl =>
    obtain ⟨e,s,lt⟩ := step i
    rw [s,Nat.add_sub_cancel_left]
    exact lt
  | @step j ij ih =>
    obtain ⟨e,s,lt⟩ := step j
    have sl := stage_le x step (Nat.le_of_lt ij)
    have m := It_mono S ih (It_bound' S sl (valid i)) e
    rw [It_comp sl] at m
    change (x (j+1)).2 < It f (x i).1 ((x (j+1)).1-(x i).1) (x i).2
    rw [s,show (x j).1+e-(x i).1=(x j).1-(x i).1+e by omega]
    exact lt.trans m

/-- The stages are unbounded. -/
theorem stages_unbounded (B : ℕ) : ∃ i, B≤(x i).1 := by
  by_contra! no
  apply no_nat_descent (fun i => It f (x i).1 (B-(x i).1) (x i).2)
  intro i
  obtain ⟨e,s,lt⟩ := step i
  have b := no (i+1)
  rw [s] at b
  have m := It_mono S lt (It_bound S (valid i) e) (B-(x (i+1)).1)
  have key : It f (x i).1 (B-(x i).1) (x i).2=
      It f ((x i).1+e) (B-((x i).1+e)) (It f (x i).1 e (x i).2) := by
    rw [←It_add,show e+(B-((x i).1+e))=B-(x i).1 by omega]
  change It f (x (i+1)).1 (B-(x (i+1)).1) (x (i+1)).2 < It f (x i).1 (B-(x i).1) (x i).2
  rw [key,s]
  rw [s] at m
  exact m

/-- `x i` has a representative at stage `B`. -/
def Rep (B i : ℕ) : Prop := ∃ c, c < N B ∧ It f B ((x i).1-B) c=(x i).2

/-- **Freshness.** Beyond any index, some element of the descent has no
representative at a given stage `B`. -/
theorem fresh (B M : ℕ) : ∃ i≥M, B≤(x i).1 ∧ ¬Rep (f:=f) (N:=N) x B i := by
  classical
  obtain ⟨i0,hi0⟩ := stages_unbounded S x valid step B
  by_contra! all
  let I := max i0 M
  have rep (j : ℕ) : Rep (f:=f) (N:=N) x B (I+j) :=
    all (I+j) (by omega) (hi0.trans (stage_le x step (by omega)))
  choose c cN ce using rep
  apply no_nat_descent c
  intro j
  have hB : B≤(x (I+j)).1 := hi0.trans (stage_le x step (by omega))
  obtain ⟨e,s,lt⟩ := step (I+j)
  have a := ce (j+1)
  have b := ce j
  rw [show I+(j+1)=I+j+1 by omega] at a
  rw [←b] at lt
  have key : It f (x (I+j)).1 e (It f B ((x (I+j)).1-B) (c j))=
      It f B ((x (I+j+1)).1-B) (c j) := by
    rw [show (x (I+j+1)).1-B=(x (I+j)).1-B+e by omega,It_add,Nat.add_sub_cancel' hB]
  rw [key,←a] at lt
  exact (It_lt_iff S (cN (j+1)) (cN j) _).mp lt

/-- **Parent.** If `x i` lies below `x j` and has no representative at the
stage of `x j`, there is a jump point `y` with `x i < y ≤ x j`, at a stage
between those of `x j` and `x i`. -/
theorem parent {j i : ℕ} (ji : j < i) (nr : ¬Rep (f:=f) (N:=N) x (x j).1 i) :
    ∃ y : ℕ × ℕ, Jump f N y ∧ (x j).1≤y.1 ∧ Lt f (x i) y ∧ Le f y (x j) := by
  classical
  have sl := stage_le x step ji.le
  have cl := chain_lt S x valid step ji
  let Q (t : ℕ) : Prop := Rep (f:=f) (N:=N) x ((x j).1+t) i
  have qex : ∃ t, Q t := ⟨(x i).1-(x j).1,(x i).2,by
    rw [Nat.add_sub_cancel' sl]; exact valid i,by
    rw [Nat.add_sub_cancel' sl,Nat.sub_self]; rfl⟩
  let t := Nat.find qex
  have qt : Q t := Nat.find_spec qex
  have t0 : t≠0 := by
    intro z
    apply nr
    have q := qt
    rw [show t=0 from z] at q
    simpa [Q] using q
  let s := (x j).1+(t-1)
  have qs : ¬Q (t-1) := Nat.find_min qex (by omega)
  have s1 : (x j).1+t=s+1 := by omega
  obtain ⟨e',e'N,e'eq⟩ : Rep (f:=f) (N:=N) x (s+1) i := by
    have q := qt; change Rep (f:=f) (N:=N) x ((x j).1+t) i at q; rwa [s1] at q
  have tle : t ≤ (x i).1-(x j).1 := Nat.find_min' qex (by
    refine ⟨(x i).2,?_,?_⟩
    · rw [Nat.add_sub_cancel' sl]; exact valid i
    · rw [Nat.add_sub_cancel' sl,Nat.sub_self]; rfl)
  have si : s+1 ≤ (x i).1 := by omega
  -- the parent: least value at stage `s` whose transport exceeds `x i`
  let cstar := It f (x j).1 (s-(x j).1) (x j).2
  have js : (x j).1 ≤ s := by omega
  have cN : cstar < N s := It_bound' S js (valid j)
  have tr (c : ℕ) : It f s ((x i).1-s) c=It f (s+1) ((x i).1-(s+1)) (f s c) := by
    rw [show (x i).1-s=1+((x i).1-(s+1)) by omega,It_add]
    rfl
  have above : (x i).2 < It f s ((x i).1-s) cstar := by
    change (x i).2 < It f s ((x i).1-s) (It f (x j).1 (s-(x j).1) (x j).2)
    rw [It_comp js,show s-(x j).1+((x i).1-s)=(x i).1-(x j).1 by omega]
    exact cl
  have pex : ∃ c, (x i).2 < It f s ((x i).1-s) c := ⟨cstar,above⟩
  let p := Nat.find pex
  have pspec : (x i).2 < It f s ((x i).1-s) p := Nat.find_spec pex
  have pc : p≤cstar := Nat.find_min' pex above
  have pN : p < N s := lt_of_le_of_lt pc cN
  have p0 : p≠0 := by
    intro z
    rw [z,It_zero S] at pspec
    omega
  have below : It f s ((x i).1-s) (p-1) < (x i).2 := by
    have nle := Nat.find_min pex (show p-1 < p by omega)
    push Not at nle
    rcases eq_or_lt_of_le nle with q|q
    · exfalso
      apply qs
      change Rep (f:=f) (N:=N) x ((x j).1+(t-1)) i
      exact ⟨p-1,(by omega : p-1 < N s),q⟩
    · exact q
  have fp1 : f s (p-1) < N (s+1) := S.bound _ _ (by omega)
  have fp : f s p < N (s+1) := S.bound _ _ pN
  rw [tr] at below pspec
  rw [←e'eq] at below pspec
  have lo := (It_lt_iff S fp1 e'N _).mp below
  have hi := (It_lt_iff S e'N fp _).mp pspec
  refine ⟨(s,p),⟨(by omega : 0 < p),pN,(by omega : f s (p-1)+1 < f s p)⟩,js,?_,?_⟩
  · refine ⟨(x i).1-s,by change (x i).1=s+((x i).1-s); omega,?_⟩
    change (x i).2 < It f s ((x i).1-s) p
    rw [tr,←e'eq]
    exact (It_lt_iff S e'N fp _).mpr hi
  · exact ⟨s-(x j).1,by change s=(x j).1+(s-(x j).1); omega,pc⟩

/-- **Parent lemma.** A descent of the direct limit yields a descent of
jump points, all at stages at least that of `x 0`. -/
theorem jump_descent :
    ∃ y : ℕ → ℕ × ℕ, (∀ k, Jump f N (y k) ∧ (x 0).1≤(y k).1) ∧ ∀ k, Lt f (y (k+1)) (y k) := by
  classical
  have nx (j : ℕ) : ∃ i, j < i ∧ ¬Rep (f:=f) (N:=N) x (x j).1 i := by
    obtain ⟨i,hi,_,nr⟩ := fresh S x valid step (x j).1 (j+1)
    exact ⟨i,by omega,nr⟩
  choose nxt hlt hnr using nx
  let m : ℕ → ℕ := fun k => Nat.rec 0 (fun _ j => nxt j) k
  have msucc (k : ℕ) : m (k+1)=nxt (m k) := rfl
  have par (k : ℕ) := parent S x valid step (hlt (m k)) (hnr (m k))
  choose y yJ ys ylt yle using par
  refine ⟨y,fun k => ⟨yJ k,(stage_le x step (Nat.zero_le _)).trans (ys k)⟩,?_⟩
  intro k
  -- y (k+1) ≤ x (m (k+1)) < y k
  have yle' : Le f (y (k+1)) (x (nxt (m k))) := yle (k+1)
  obtain ⟨a,sa,la⟩ := yle'
  obtain ⟨b,sb,lb⟩ := ylt k
  have yN : (y k).2 < N (y k).1 := (yJ k).2.1
  have bd : It f (y k).1 b (y k).2 < N (x (nxt (m k))).1 := by
    rw [sb]; exact It_bound S yN b
  have m1 := It_mono S lb bd a
  rw [sb,←It_add] at m1
  rw [sb] at la
  exact ⟨b+a,by rw [sa,sb,Nat.add_assoc],la.trans_lt m1⟩

end Descent

#print axioms It_lt_iff
#print axioms fresh
#print axioms parent
#print axioms jump_descent

end LogicUnity.CrossRepo.AppMovingRealBlockParent
