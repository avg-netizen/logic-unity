import LogicUnity.CrossRepo.RoadCrossRootMultiply

/-!
# Total arithmetic functions with exact domain tests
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

def onInterval (g : Jumps T F) (f : ℕ×ℕ → Trial (ℕ×ℕ))
    (ok : ∀ ⦃i : ℕ×ℕ⦄ ⦃x⦄, denotes T i x → x<powerLimit → ∃ j, Hits (f i) j)
    (i : ℕ×ℕ) : Option (ℕ×ℕ) :=
  checked (limitGuard g i) (f i) (by
    intro e
    obtain ⟨_,p,l⟩ := (limitGuard_iff g).mp e
    obtain ⟨_,h⟩ := ok p l
    exact h.live)

def expName (g : Jumps T F) :=
  onInterval g (expTrial g) (by
    intro i x p l
    obtain ⟨_,h,_⟩ := exp_hits g p l
    exact ⟨_,h⟩)

def logName (g : Jumps T F) :=
  onInterval g (logTrial g) (by
    intro i x p l
    obtain ⟨_,h,_⟩ := log_hits g p l
    exact ⟨_,h⟩)

def onTwo (g : Jumps T F) (f : ℕ×ℕ → ℕ×ℕ → Trial (ℕ×ℕ))
    (ok : ∀ ⦃i j : ℕ×ℕ⦄ ⦃x y⦄, denotes T i x → denotes T j y → x<powerLimit → y<powerLimit →
      ∃ k, Hits (f i j) k) (i j : ℕ×ℕ) : Option (ℕ×ℕ) :=
  checked (limitGuard g i && limitGuard g j) (f i j) (by
    intro e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨_,p,l⟩ := (limitGuard_iff g).mp a
    obtain ⟨_,q,r⟩ := (limitGuard_iff g).mp b
    obtain ⟨_,h⟩ := ok p q l r
    exact h.live)

def mulName (g : Jumps T F) :=
  onTwo g (mulTrial g) (by
    intro i j x y p q l r
    obtain ⟨_,h,_⟩ := mulTrial_hits g p q l r
    exact ⟨_,h⟩)

theorem arithmetic_domain (g : Jumps T F) (i j : ℕ×ℕ) :
    (expName g i).isSome=limitGuard g i ∧ (logName g i).isSome=limitGuard g i ∧
      (mulName g i j).isSome=(limitGuard g i && limitGuard g j) :=
  ⟨checked_domain,checked_domain,checked_domain⟩

theorem expName_spec (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) :
    ∃ k, expName g ij=some k ∧ denotes T k ((ω:O)^x) := by
  obtain ⟨k,h,r⟩ := exp_hits g p l
  exact ⟨k,checked_value ((limitGuard_iff g).mpr ⟨_,p,l⟩) h,r⟩

theorem logName_spec (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) :
    ∃ k, logName g ij=some k ∧ denotes T k (Ordinal.log ω x) := by
  obtain ⟨k,h,r⟩ := log_hits g p l
  exact ⟨k,checked_value ((limitGuard_iff g).mpr ⟨_,p,l⟩) h,r⟩

theorem mulName_spec (g : Jumps T F) (p : denotes T ij x) (q : denotes T kl y)
    (l : x<powerLimit) (r : y<powerLimit) :
    ∃ k, mulName g ij kl=some k ∧ denotes T k (x*y) := by
  obtain ⟨k,h,t⟩ := mulTrial_hits g p q l r
  exact ⟨k,checked_value (Bool.and_eq_true_iff.mpr
    ⟨(limitGuard_iff g).mpr ⟨_,p,l⟩,(limitGuard_iff g).mpr ⟨_,q,r⟩⟩) h,t⟩


end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.arithmetic_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.expName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.logName_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulName_spec
