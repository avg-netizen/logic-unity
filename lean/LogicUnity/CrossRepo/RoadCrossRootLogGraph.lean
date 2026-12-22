import LogicUnity.CrossRepo.RoadCrossRootPowerGraph

/-!
# Recovering the leading exponent of a name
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
open Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
open RawFrozenSuffixCopy RawIsolatedProduct
variable {ds₁ ds₂ ds₃ : Digits} {ij kl mn : ℕ × ℕ}
open OmegaLinedSeeds
variable {Q : Pat} {h₁ h₂ : Trial (ℕ×ℕ)} {ys₁ : List ℕ}
variable {K₁ K₂ : ℕ×ℕ} {j₀ j₁ j₂ j₃ : ℕ×ℕ}
variable {s₁ s₂ s₃ s₄ : Trial Label} {catalog : Alphabet} {flag : Bool}

def leadingTest (T : ℕ → Pat) (A : Alphabet) (i : ℕ×ℕ) (n : ℕ) :=
  (powerPair T A n).thenDo fun p=>
    (timesOmega T i).thenDo fun r=>
      (timesOmega T p.2).thenDo fun s=>
        if cmpName T r s=.eq then ret p.1 else Trial.fail _

theorem leadingTest_ok (g : Jumps T F) (s : CorrectLetters T catalog)
    (p : denotes T ij x) (l : 0<x) (k : Hits (leadingTest T catalog ij n) kl) :
    denotes T kl (Ordinal.log ω x) := by
  obtain ⟨_,u,k⟩ := k.split
  obtain ⟨a,q,r⟩ := powerPair_ok g s u
  obtain ⟨_,d,k⟩ := k.split
  obtain ⟨_,e,k⟩ := k.split
  obtain ⟨_,f,v⟩ := timesOmega_hits g p
  obtain ⟨_,h,w⟩ := timesOmega_hits g r
  obtain rfl := f.unique d
  obtain rfl := h.unique e
  split at k
  next z =>
    obtain rfl := (ret_hits _).unique k
    have b := (first_power l).symm.trans ((equal_names g v w).mp z)
    rw [←opow_add_one,←opow_add_one] at b
    have t := (isNormal_opow one_lt_omega0).strictMono.injective b
    have eq : Ordinal.log ω x=a := Order.succ_injective t
    rw [eq];exact q
  exact k.impossible.elim

theorem leadingTest_hits (g : Jumps T F) (s : CorrectLetters T catalog)
    (p : denotes T ij x) (l : 0<x) (v : LocatedPower T catalog (Ordinal.log ω x)) :
    ∃ kl, Hits (dovetail (leadingTest T catalog ij)) kl ∧ denotes T kl (Ordinal.log ω x) := by
  obtain ⟨n,i,j,h,_,w⟩ := v.pair g
  obtain ⟨_,a,b⟩ := timesOmega_hits g p
  obtain ⟨_,c,d⟩ := timesOmega_hits g w
  have e : Hits (leadingTest T catalog ij n) i := by
    refine h.next (a.next (c.next ?_))
    rw [if_pos ((equal_names g b d).mpr (first_power l))]
    exact ret_hits _
  obtain ⟨m,r⟩ := dovetail_hits (s:=leadingTest T catalog ij) e
  obtain ⟨_,u⟩ := dovetail_sound r
  exact ⟨_,r,leadingTest_ok g s p l u⟩

def logarithm (T : ℕ → Pat) (A : Alphabet) (ij : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  (endpoint T base).thenDo fun z=>
    if cmpName T ij z=.eq then ret z else dovetail (leadingTest T A ij)

theorem log_hits (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) :
    ∃ kl, Hits (logarithm T (standardLetters g) ij) kl ∧ denotes T kl (Ordinal.log ω x) := by
  obtain ⟨z,b,r⟩ := zero_hits g
  rcases eq_or_ne x 0 with rfl|h
  · refine ⟨z,b.next ?_,by rwa [Ordinal.log_zero_right]⟩
    rw [if_pos ((equal_names g p r).mpr rfl)]
    exact ret_hits _
  obtain ⟨k,q,t⟩ := leadingTest_hits g (standardLetters_ok g) p (pos_iff_ne_zero.mpr h)
    (standard_power g ((Ordinal.log_le_self _ _).trans_lt l))
  exact ⟨k,b.next (by rw [if_neg (mt (equal_names g p r).mp h)];exact q),t⟩

def expTrial (g : Jumps T F) := powerTrial T (standardLetters g)

theorem exp_hits (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) :
    ∃ kl, Hits (expTrial g ij) kl ∧ denotes T kl ((ω:O)^x) :=
  powerTrial_hits g (standardLetters_ok g) p (standard_power g l)

def logTrial (g : Jumps T F) := logarithm T (standardLetters g)

theorem exp_log_cancel (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) :
    ∃ v w, Hits (expTrial g ij) v ∧ Hits (logTrial g v) w ∧ cmpName T ij w=.eq := by
  obtain ⟨v,h,d⟩ := exp_hits g p l
  obtain ⟨w,q,b⟩ := log_hits g d (powerLimit_omega l)
  rw [Ordinal.log_opow one_lt_omega0] at b
  exact ⟨_,_,h,q,(equal_names g p b).mpr rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leadingTest_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.leadingTest_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.log_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exp_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.exp_log_cancel
