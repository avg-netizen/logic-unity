import LogicUnity.CrossRepo.RoadCrossRootArithmetic

/-!
# Epsilon-base execution with all ordinal parameters erased

The generic formulas take an implicit ordinal function as well as
its jump proof. These specializations only use the jump theorem to
discharge proof obligations. Definitional equality checks the erasure.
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

def qiNote (n : ℕ) (f : NONote) := finishTrial (noteTrial epsStep n f) (by
  obtain ⟨_,h,_⟩ := noteTrial_hits epsilon_jump n f
  exact h.live)

def qiPure (P : Pat) := qiNote 0 (PointerCover.Stack.score P)

def qiLetters (c : ℕ) : Trial Label :=
  let i := c.unpair.2
  if c.unpair.1=0 then
    ret ((smallAt i).1,qiNote 0 (smallAt i).2)
  else
    let rs := unpackTerms i
    if checkTerms factorRows rs then
      let U := epsilonBody (parseTerms rs)
      (childTrial epsStep U).thenDo fun j=>ret (U,j)
    else Trial.fail _

def qiLimit := finishTrial (endpoint epsStep (stem++fixedPair)) (by
  obtain ⟨_,p,_⟩ := powerLimit_hits epsilon_jump
  exact p.live)

def qiGuard (i : ℕ×ℕ) := accepts epsStep i && ltName epsStep i qiLimit

def qiExp (i : ℕ×ℕ) := checked (qiGuard i) (powerTrial epsStep qiLetters i) (by
  intro v
  obtain ⟨_,p,q⟩ := (limitGuard_iff epsilon_jump).mp v
  obtain ⟨_,h,_⟩ := exp_hits epsilon_jump p q
  exact h.live)

def qiLog (i : ℕ×ℕ) := checked (qiGuard i) (logarithm epsStep qiLetters i) (by
  intro v
  obtain ⟨_,p,q⟩ := (limitGuard_iff epsilon_jump).mp v
  obtain ⟨_,h,_⟩ := log_hits epsilon_jump p q
  exact h.live)

def qiTerm (i : ℕ×ℕ) (X : Pat) : Trial (ℕ×ℕ) :=
  if X=[] then ret i else (childTrial epsStep X).thenDo fun j=>
    (logarithm epsStep qiLetters i).thenDo fun a=>
      (logarithm epsStep qiLetters j).thenDo fun b=>
        (addTrial epsStep a b).thenDo (powerTrial epsStep qiLetters)

def qiMul (i j : ℕ×ℕ) :=
  checked (qiGuard i && qiGuard j) (mulTrialWith epsStep qiTerm i j) (by
    intro v
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨_,p,l⟩ := (limitGuard_iff epsilon_jump).mp s
    obtain ⟨_,q,r⟩ := (limitGuard_iff epsilon_jump).mp t
    obtain ⟨_,h,_⟩ := mulTrial_hits epsilon_jump p q l r
    exact h.live)

theorem qi_implementation :
    qiLetters=standardLetters epsilon_jump ∧ qiPure=pureName epsilon_jump 0 ∧
    qiGuard=limitGuard epsilon_jump ∧ qiExp=expName epsilon_jump ∧
    qiLog=logName epsilon_jump ∧ qiMul=mulName epsilon_jump :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem qi_arithmetic (p : denotes epsStep ij x) (q : denotes epsStep kl y)
    (l : x<powerLimit) (r : y<powerLimit) :
    (∃ i, qiExp ij=some i ∧ denotes epsStep i ((ω:O)^x)) ∧
    (∃ j, qiLog ij=some j ∧ denotes epsStep j (Ordinal.log ω x)) ∧
    (∃ k, qiMul ij kl=some k ∧ denotes epsStep k (x*y)) :=
  ⟨expName_spec epsilon_jump p l,logName_spec epsilon_jump p l,
    mulName_spec epsilon_jump p q l r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qi_implementation
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.qi_arithmetic
