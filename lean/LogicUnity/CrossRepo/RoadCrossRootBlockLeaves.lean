import LogicUnity.CrossRepo.RoadCrossRootBlockIndex
import LogicUnity.CrossRepo.BOPathProjectionFailures

/-!
# Two entry tests for literal linked blocks

A pure tape is scored directly. A chain endpoint uses the path search and
the interval test. Both require only the rows as input.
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

def pureOK (P : Pat) : Bool :=
  patternSyntax P && decide (RawNodeProjection.skeleton P=P)

theorem pureOK_iff :
    pureOK P=true ↔ Valid P ∧ RawNodeProjection.Pure P := by
  simp only [pureOK,Bool.and_eq_true,decide_eq_true_eq,←valid_iff_syntax,RawNodeProjection.Pure]

theorem links_iff : U.all formOK=true ↔ Linked U :=
  ⟨fun p _ h=>formOK_iff.mp (List.all_eq_true.mp p _ h),
    fun p=>List.all_eq_true.mpr (fun _ h=>formOK_iff.mpr (p _ h))⟩

def pureBlock (U : Pat) : Trial Label :=
  if U.all formOK && pureOK (stem++U) then ret (U,qiPure (stem++U)) else Trial.fail _

theorem pureBlock_hits (u : Linked U) (v : Valid (stem++U))
    (q : RawNodeProjection.Pure (stem++U)) (r : HasRankRaw (stem++U) x) :
    Generates (pureBlock U) U x := by
  have m : x<ε₀ := by
    rw [←hasRankRaw_unique (PointerCover.Stack.score_exact v q) r]
    exact note_small (PointerCover.Stack.score _).val
  refine ⟨qiPure (stem++U),?_,⟨u,BOPath.Projection.pure_ready v q,r⟩,
    (pureName_spec epsilon_jump 0 v q r).2,m.trans (base_step.normal.strictMono indexLimit.pos)⟩
  rw [pureBlock,if_pos (Bool.and_eq_true_iff.mpr ⟨links_iff.mpr u,pureOK_iff.mpr ⟨v,q⟩⟩)]
  exact ret_hits _

theorem pureBlock_ok (U : Pat) : Trust (pureBlock U) := by
  by_cases h : (U.all formOK && pureOK (stem++U))=true
  · obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,q⟩ := pureOK_iff.mp t
    exact (pureBlock_hits (links_iff.mp s) v q (PointerCover.Stack.score_exact v q)).trust
  rw [pureBlock,if_neg h]
  exact trust_fail

def pathBlock (U : Pat) : Trial Label :=
  (endpoint epsStep (stem++U)).thenDo fun i=>
    if U.all formOK && qiGuard i then ret (U,i) else Trial.fail _

theorem pathBlock_ok (U : Pat) : Trust (pathBlock U) := by
  intro V i h
  obtain ⟨k,s,t⟩ := h.split
  split at t
  next w =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((ret_hits _).unique t)
    obtain ⟨_,b,x,r,p⟩ := endpoint_sound epsilon_jump s
    obtain ⟨l,g⟩ := Bool.and_eq_true_iff.mp w
    exact ⟨_,⟨links_iff.mp l,b,r⟩,p,(inRange_iff epsilon_jump p).mp (Bool.and_eq_true_iff.mp g).2⟩
  exact t.impossible.elim

theorem pathBlock_hits (u : Linked U) (v : Reaches (family epsStep n) (stem++U))
    (r : HasRankRaw (stem++U) x) (l : x<powerLimit) :
    Generates (pathBlock U) U x := by
  obtain ⟨i,h⟩ := (endpoint_iff epsilon_jump).mpr ⟨_,v⟩
  obtain ⟨_,b,y,e,p⟩ := endpoint_sound epsilon_jump h
  obtain rfl := hasRankRaw_unique r e
  have w : qiGuard i=true := (limitGuard_iff epsilon_jump).mpr ⟨_,p,l⟩
  refine ⟨i,h.next ?_,⟨u,b,r⟩,p,l⟩
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨links_iff.mpr u,w⟩)]
  exact ret_hits _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pureOK_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.links_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pureBlock_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pureBlock_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pathBlock_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pathBlock_hits
