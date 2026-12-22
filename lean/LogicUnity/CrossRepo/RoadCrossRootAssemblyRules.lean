import LogicUnity.CrossRepo.RoadCrossRootAssemblySeeds

/-!
# Closing the enlarged input class under raw arithmetic and unary calls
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

def rawJoin (n : ℕ) (u v : Label) : Trial Label :=
  match n with
  | 0 =>
    if stableOK u.1 && isolatedOK (v.1.drop 2) then
      attachTape (inflate u.1 (v.1.drop 2)) (plusTrial epsStep (ret u.2) (ret v.2))
    else Trial.fail _
  | 1 =>
    if stableOK v.1 && isolatedOK (v.1.drop 2) && decide (0<(v.1.drop 2).length) then
      attachTape (omegaPointer (v.1.drop 2)) ((ret v.2).thenDo (timesOmega epsStep))
    else Trial.fail _
  | k+2 =>
    let P := tapeAt k
    if patternSyntax P && decide (Unary P v.1) then
      attachTape P (rewind epsStep P (ret v.2))
    else Trial.fail _

theorem Stamped.add (p : Stamped U ij) (q : Stamped (base++D) kl)
    (s : Stable U) (h : Isolated D) :
    Labels (rawJoin 0 (U,ij) (base++D,kl)) (inflate U D) := by
  have k := (stableOK_iff p.valid).mpr s
  simp only [rawJoin,show (base++D).drop 2=D from rfl,k,isolatedOK_iff.mpr h,
    Bool.and_self,if_true]
  exact (Translated.add epsilon_jump p.translated q.translated s h).attach

theorem Stamped.times (q : Stamped (base++D) kl)
    (s : Stable (base++D)) (h : Isolated D) (l : 0<D.length) (u : Label) :
    Labels (rawJoin 1 u (base++D,kl)) (omegaPointer D) := by
  have k := (stableOK_iff q.valid).mpr s
  simp only [rawJoin,show (base++D).drop 2=D from rfl,k,isolatedOK_iff.mpr h,
    decide_eq_true l,Bool.and_self,if_true]
  exact (Translated.times epsilon_jump q.translated s h l).attach

theorem Stamped.back (q : Stamped Q kl) (v : Valid P) (w : Unary P Q) (u : Label) :
    Labels (rawJoin (Encodable.encode P+2) u (Q,kl)) P := by
  simp only [rawJoin,tapeAt,Encodable.encodek,Option.getD_some,valid_iff_syntax.mp v,
    decide_eq_true w,Bool.and_self,if_true]
  exact (Translated.back epsilon_jump q.translated v w).attach

theorem rawJoin_ok (p : Stamped U ij) (q : Stamped V kl) (n : ℕ) :
    SafeLabels (rawJoin n (U,ij) (V,kl)) := by
  match n with
  | 0 =>
    rw [rawJoin]
    split
    next h =>
      obtain ⟨s,d⟩ := Bool.and_eq_true_iff.mp h
      exact (Translated.add epsilon_jump p.translated (by rw [peel q.valid];exact q.translated)
        ((stableOK_iff p.valid).mp s) (isolatedOK_iff.mp d)).attach.safe
    exact safe_fail
  | 1 =>
    rw [rawJoin]
    split
    next h =>
      obtain ⟨sd,l⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨s,d⟩ := Bool.and_eq_true_iff.mp sd
      exact (Translated.times epsilon_jump (by rw [peel q.valid];exact q.translated)
        (by rw [peel q.valid];exact (stableOK_iff q.valid).mp s)
        (isolatedOK_iff.mp d) (of_decide_eq_true l)).attach.safe
    exact safe_fail
  | k+2 =>
    rw [rawJoin]
    split
    next h =>
      obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp h
      exact (Translated.back epsilon_jump q.translated
        (valid_iff_syntax.mpr v) (of_decide_eq_true w)).attach.safe
    exact safe_fail

def composite : Machine := ⟨rawStart,rawJoin⟩

theorem composite_ok {l : Label} (h : composite.Builds l) : Stamped l.1 l.2 := by
  induction h with
  | @leaf i v p => exact rawStart_ok i p
  | @join i u v w _ _ e p q => exact rawJoin_ok p q i e

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Stamped.add
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Stamped.times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Stamped.back
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rawJoin_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.composite_ok
