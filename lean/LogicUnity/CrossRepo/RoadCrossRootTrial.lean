import LogicUnity.CrossRepo.RoadCrossRootPositionLed

/-!
# Bounded computations for CROSS-ROOT

Every positive answer persists. This permits independent searches inside a loop.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}

structure Trial (α : Type) where
  run : ℕ → Option α
  stays : ∀ {n m : ℕ} {a : α}, n ≤ m → run n = some a → run m = some a

namespace Trial
variable {ι κ : Type} {p : Trial ι} {q : ι → Trial κ} {v : ι} {w : κ}

def Hits (p : Trial ι) (v : ι) := ∃ n, p.run n=some v

theorem Hits.unique (h : Hits p v) {u : ι} (l : Hits p u) : v=u := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := l
  exact Option.some.inj ((p.stays (le_max_left i j) a).symm.trans (p.stays (le_max_right i j) b))

def ret (a : ι) : Trial ι := ⟨fun _=>some a,fun _ h=>h⟩
def fail (ι : Type) : Trial ι := ⟨fun _=>none,fun _ h=>h⟩

def thenDo (p : Trial ι) (q : ι → Trial κ) : Trial κ :=
  ⟨fun n=>(p.run n).bind fun a=>(q a).run n,by
    intro n m a l h
    obtain ⟨x,b,c⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨x,p.stays l b,(q x).stays l c⟩⟩

theorem ret_hits (v : ι) : Hits (ret v) v := ⟨0,rfl⟩

theorem Hits.next (h : Hits p v) (l : Hits (q v) w) : Hits (p.thenDo q) w := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := l
  exact ⟨max i j,Option.bind_eq_some_iff.mpr
    ⟨v,p.stays (le_max_left i j) a,(q v).stays (le_max_right i j) b⟩⟩

def cycleAt (step : ι → Trial (Sum κ ι)) : ℕ → ι → Trial κ
  | 0,_ => fail _
  | n+1,v => (step v).thenDo fun z => Sum.elim ret (cycleAt step n) z

variable {step : ι → Trial (Sum κ ι)}

theorem cycle_persists {i j : ℕ} (l : i≤j) (r : n≤m)
    (h : (cycleAt step i v).run n=some w) : (cycleAt step j v).run m=some w := by
  induction i generalizing j v with
  | zero => cases h
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [cycleAt,thenDo,Option.bind_eq_some_iff] at h ⊢
      obtain ⟨a,b,c⟩ := h
      refine ⟨a,(step v).stays r b,?_⟩
      cases a with
      | inl => exact c
      | inr => exact ih (by omega) c

def cycle (step : ι → Trial (Sum κ ι)) (v : ι) : Trial κ :=
  ⟨fun n=>(cycleAt step n v).run n,fun l h=>cycle_persists l l h⟩

theorem stop (h : Hits (step v) (.inl w)) : Hits (cycle step v) w := by
  obtain ⟨i,e⟩ := h
  refine ⟨i+1,?_⟩
  simp only [cycle,cycleAt,thenDo,(step v).stays (Nat.le_succ i) e]
  rfl

theorem more {u : ι} (h : Hits (step v) (.inr u)) (l : Hits (cycle step u) w) :
    Hits (cycle step v) w := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,b⟩ := l
  have k := (step v).stays (show i ≤ max i j+1 by omega) e
  refine ⟨max i j+1,?_⟩
  simp only [cycle,cycleAt,thenDo,k,Option.bind_some,Sum.elim_inr]
  exact cycle_persists (le_max_right i j) (by omega : j ≤ max i j+1) b

end Trial

theorem trial_value {ι : Type} {p : Trial ι} {v w : ι} (h : p.Hits v)
    (e : p.run n=some w) : v=w := h.unique ⟨_,e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.ret_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.Hits.next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.cycle_persists
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.stop
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.more
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.trial_value
