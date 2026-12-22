import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate

/-! Independent checker for the normalized row in PowerFiveHundredTwelfthRank.
All declarations are local. The application to Principia uses its public
PowerOrbitTail.minimal as a premise, stated explicitly below. -/
namespace Row314
open Function

def T (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2
def B (n : ℕ) := 7570 + 294912*n
def X (n : ℕ) := 506 + 19683*n
def Y (n : ℕ) := 1516 + 59049*n
def Test (P : ℕ → Prop) (n : ℕ) := P (X n) ↔ P (Y n)
def Inv (P : ℕ → Prop) := ∀ a, P a ↔ P (T a)
def Orbit (x y : ℕ) := ∃ i j : ℕ, T^[i] x = T^[j] y
def Match (x y : ℕ) :=
  (Orbit x y ∧ Orbit (9*x-1) (9*y-1)) ∨ (Orbit x (9*y-1) ∧ Orbit (9*x-1) y)

def Keep (b : ℕ) :=
  b%294912=7570 ∧ ¬ b%286654464=104988754 ∧
  ¬ ((∃ n, b=27023769890578 + 21134460321792*n) ∨
     (∃ n, b=189640977565330 + 95105071448064*n) ∨
     (∃ n, b=853384399043986 + 427972821516288*n) ∨
     (∃ n, b=1517127820522642 + 760840571584512*n))

theorem keep (n : ℕ) : Keep (B n) := by
  unfold Keep B
  refine ⟨by omega, by omega, ?_⟩
  rintro (⟨j,h⟩|⟨j,h⟩|⟨j,h⟩|⟨j,h⟩) <;> omega

/-- This is the only implication required from the external rank. -/
def Minimal (A : ℕ → Prop) := ∀ ⦃d c⦄, A d → Keep c → Match d c → d ≤ c

structure F where
  b : ℕ
  s : ℕ
  deriving DecidableEq, Repr

def F.atN (f : F) (t : ℕ) := f.b + f.s*t
def F.left (f : F) : F := ⟨X f.b, 19683*f.s⟩
def F.right (f : F) : F := ⟨Y f.b, 59049*f.s⟩

def F.tick (f : F) : F :=
  if f.b%2=0 then ⟨f.b/2,f.s/2⟩ else ⟨(3*f.b+1)/2,3*(f.s/2)⟩

theorem F.tick_eq (f : F) (h : f.s%2=0) (t : ℕ) :
    (f.tick).atN t = T (f.atN t) := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
  unfold tick atN T
  simp only [hk, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [show 2*k*t=2*(k*t) by ring]
  split <;> simp only [Nat.mul_assoc] <;> split <;> omega

def run : ℕ → F → Option F
  | 0, f => some f
  | i+1, f => if f.s%2=0 then run i f.tick else none

theorem run_eq {f a : F} {i : ℕ} (r : run i f=some a) (t : ℕ) :
    T^[i] (f.atN t) = a.atN t := by
  induction i generalizing f with
  | zero => simp [run] at r; subst a; rfl
  | succ i ih =>
    rw [run] at r
    split at r
    · rename_i h
      rw [iterate_succ_apply, ← f.tick_eq h, ih r]
    · contradiction

def joined (f g : F) (i j : ℕ) : Bool :=
  match run i f, run j g with
  | some a, some b => decide (a=b)
  | _,_ => false

theorem join_eq {f g : F} {i j : ℕ} (h : joined f g i j = true) (t : ℕ) :
    T^[i] (f.atN t) = T^[j] (g.atN t) := by
  unfold joined at h
  split at h <;> simp at h
  rename_i a b ra rb
  rw [run_eq ra, run_eq rb, h]

theorem normalize (n : ℕ) :
    T^[15] (B n) = X n ∧ T^[15] (9*B n-1) = Y n := by
  have e : 9*B n-1 = 68129 + 2654208*n := by unfold B; omega
  rw [e]
  exact ⟨run_eq (f:=⟨7570,294912⟩) (a:=⟨506,19683⟩) (i:=15) (by decide +kernel) n,
    run_eq (f:=⟨68129,2654208⟩) (a:=⟨1516,59049⟩) (i:=15) (by decide +kernel) n⟩

theorem liftOrbit {x y a b : ℕ} (ex : T^[15] x = a) (ey : T^[15] y = b)
    (e : Orbit a b) : Orbit x y := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨i+15,j+15,by rw [iterate_add_apply, iterate_add_apply, ex, ey, h]⟩

theorem label {P : ℕ → Prop} (inv : Inv P) (x i : ℕ) : P x ↔ P (T^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

theorem equal {P : ℕ → Prop} (inv : Inv P) {x y : ℕ} (o : Orbit x y) : P x ↔ P y := by
  obtain ⟨i,j,h⟩ := o
  exact (label inv x i).trans (by rw [h]; exact (label inv y j).symm)

structure Link where
  hi : F
  lo : F
  swap : Bool
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  deriving Repr

def Link.good (r : Link) : Bool :=
  decide (r.lo.b < r.hi.b ∧ r.lo.s ≤ r.hi.s) &&
    (if r.swap then
      joined r.hi.left r.lo.right r.i r.j && joined r.hi.right r.lo.left r.k r.l
    else
      joined r.hi.left r.lo.left r.i r.j && joined r.hi.right r.lo.right r.k r.l)

theorem sides (f : F) (t : ℕ) :
    f.left.atN t = X (f.atN t) ∧ f.right.atN t = Y (f.atN t) := by
  unfold F.left F.right F.atN X Y
  constructor <;> dsimp <;> ring

theorem Link.sound {r : Link} (h : r.good) (t : ℕ) :
    let u := r.hi.atN t
    let v := r.lo.atN t
    v < u ∧ Match (B u) (B v) ∧ (∀ P, Inv P → (Test P u ↔ Test P v)) := by
  unfold good at h
  obtain ⟨le,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hs⟩ := of_decide_eq_true le
  refine ⟨Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right t hs), ?_⟩
  obtain ⟨a,b⟩ := normalize (r.hi.atN t)
  obtain ⟨c,d⟩ := normalize (r.lo.atN t)
  obtain ⟨el,er⟩ := sides r.hi t
  obtain ⟨fl,fr⟩ := sides r.lo t
  split at h
  · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have p := join_eq u t
    have q := join_eq v t
    rw [el,fr] at p
    rw [er,fl] at q
    have o : Orbit _ _ := ⟨_,_,p⟩
    have w : Orbit _ _ := ⟨_,_,q⟩
    refine ⟨.inr ⟨liftOrbit a d o,liftOrbit b c w⟩,fun _ inv => ?_⟩
    exact (iff_congr (equal inv o) (equal inv w)).trans iff_comm
  · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have p := join_eq u t
    have q := join_eq v t
    rw [el,fl] at p
    rw [er,fr] at q
    have o : Orbit _ _ := ⟨_,_,p⟩
    have w : Orbit _ _ := ⟨_,_,q⟩
    exact ⟨.inl ⟨liftOrbit a c o,liftOrbit b d w⟩,fun _ inv =>
      iff_congr (equal inv o) (equal inv w)⟩

theorem Link.exclude {A : ℕ → Prop} (m : Minimal A) {r : Link} (h : r.good) (t : ℕ) :
    ¬ A (B (r.hi.atN t)) := by
  intro a
  obtain ⟨lt,meet,_⟩ := Link.sound h t
  have le := m a (keep _) meet
  unfold B at le
  omega

end Row314
