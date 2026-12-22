import LogicUnity.CrossRepo.RoadCrossRootMultiplyPieces

/-!
# Ordinal multiplication on chain names in the power interval

Use the literal decomposition of the right argument. Multiplication
distributes over that sum, with a separate finite trailing term.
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

def mulDigitsWith (T : ℕ → Pat) (term : ℕ×ℕ → Pat → Trial (ℕ×ℕ)) (i : ℕ×ℕ) : Digits → Trial (ℕ×ℕ)
  | [] => endpoint T base
  | (X,k)::ds => (term i X).thenDo fun j=>
      (mulNatural T j k).thenDo fun h=>
        (mulDigitsWith T term i ds).thenDo (addTrial T h)

def mulDigits (g : Jumps T F) := mulDigitsWith T (mulTerm g)

theorem mulDigits_hits (g : Jumps T F) (p : denotes T ij x) (l : x<powerLimit) (u : 0<x)
    (f : Fits B ds y) (v : NonemptyDigits ds) (r : y<powerLimit)
    (q : InPlace (ceilingRows T n) B) :
    ∃ k, Hits (mulDigits g ij ds) k ∧ denotes T k (x*y) := by
  induction f with
  | nil => simpa [mulDigits,mulDigitsWith] using zero_hits g
  | @cons B X a b k ds z t w ih =>
    have m := v (X,k) List.mem_cons_self
    have a₀ := (Ordinal.le_mul_left a (show (0:O)<k from by exact_mod_cast m)).trans_lt
      (le_self_add.trans_lt r)
    obtain ⟨j,h,c⟩ := mulTerm_hits g (n:=n) p ⟨z,q.trans t⟩ l a₀ u
    obtain ⟨f,o,d⟩ := mulNatural_hits g c k
    obtain ⟨i,e,b'⟩ := ih (fun x m=>v x (List.mem_cons_of_mem _ m)) (le_add_self.trans_lt r)
      (q.trans t.forget)
    obtain ⟨K,y,_,b⟩ := addTrial_hits g d b'
    rw [mul_add,←mul_assoc]
    exact ⟨K,h.next (o.next (e.next y)),b⟩

def mulTrialWith (T : ℕ → Pat) (term : ℕ×ℕ → Pat → Trial (ℕ×ℕ)) (i j : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  (endpoint T base).thenDo fun z=>
    if cmpName T i z=.eq then ret z
    else (findTerms T j.1 j).thenDo (mulDigitsWith T term i)

def mulTrial (g : Jumps T F) := mulTrialWith T (mulTerm g)

theorem mulTrial_hits (g : Jumps T F) (p : denotes T ij x) (q : denotes T kl y)
    (l : x<powerLimit) (r : y<powerLimit) :
    ∃ w, Hits (mulTrial g ij kl) w ∧ denotes T w (x*y) := by
  obtain ⟨z,t,a⟩ := zero_hits g
  rcases eq_or_ne x 0 with rfl|h
  · rw [zero_mul]
    refine ⟨z,t.next ?_,a⟩
    rw [if_pos ((equal_names g p a).mpr rfl)]
    exact ret_hits _
  obtain ⟨ds,e,k,d⟩ := findTerms_hits g q (at_higher g q le_rfl)
  obtain ⟨j,b,c⟩ := mulDigits_hits g p l (pos_iff_ne_zero.mpr h) k d r (.refl _)
  refine ⟨j,t.next ?_,c⟩
  rw [if_neg (mt (equal_names g p a).mp h)]
  exact e.next b

def limitGuard (g : Jumps T F) (i : ℕ×ℕ) : Bool := accepts T i && inRange g i

theorem limitGuard_iff (g : Jumps T F) : limitGuard g ij=true ↔
    ∃ x, denotes T ij x ∧ x<powerLimit := by
  rw [limitGuard,Bool.and_eq_true,domain g]
  exact ⟨fun ⟨⟨x,p⟩,t⟩=>⟨_,p,(inRange_iff g p).mp t⟩,
    fun ⟨x,p,t⟩=>⟨⟨_,p⟩,(inRange_iff g p).mpr t⟩⟩

def checked (b : Bool) (f : Trial (ℕ×ℕ))
    (h : b=true → ∃ n, (f.run n).isSome=true) : Option (ℕ×ℕ) :=
  if p : b=true then some (finishTrial f (h p)) else none

theorem checked_domain {b : Bool} {h : b=true → ∃ n,(h₁.run n).isSome=true} :
    (checked b h₁ h).isSome=b := by cases b <;> simp [checked]

theorem checked_value {b : Bool} {h : b=true → ∃ n,(h₁.run n).isSome=true}
    (q : b=true) (e : Hits h₁ ij) : checked b h₁ h=some ij := by
  rw [checked,dif_pos q,e.done]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulDigits_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulTrial_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limitGuard_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.checked_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.checked_value
