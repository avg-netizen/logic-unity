import LogicUnity.CrossRepo.RoadCrossRootLogGraph

/-!
# Multiplication by single principal terms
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

def mulNatural (T : ℕ → Pat) (i : ℕ×ℕ) : ℕ → Trial (ℕ×ℕ)
  | 0 => endpoint T base
  | k+1 => (mulNatural T i k).thenDo fun j=>addTrial T j i

theorem mulNatural_hits (g : Jumps T F) (p : denotes T ij x) (k : ℕ) :
    ∃ j, Hits (mulNatural T ij k) j ∧ denotes T j (x*(k:O)) := by
  induction k with
  | zero => simpa [mulNatural] using zero_hits g
  | succ k ih =>
    obtain ⟨j,r,t⟩ := ih
    obtain ⟨w,u,_,v⟩ := addTrial_hits g t p
    rw [Nat.cast_succ,mul_add_one,mulNatural]
    exact ⟨w,r.next u,v⟩

def mulPrincipal (g : Jumps T F) (i j : ℕ×ℕ) : Trial (ℕ×ℕ) :=
  (logTrial g i).thenDo fun a=>
    (logTrial g j).thenDo fun b=>
      (addTrial T a b).thenDo (expTrial g)

theorem mulPrincipal_hits (g : Jumps T F) (p : denotes T ij x) (q : denotes T kl ((ω:O)^y))
    (l : x<powerLimit) (r : (ω:O)^y<powerLimit) (u : 0<x) (v : 0<y) :
    ∃ w, Hits (mulPrincipal g ij kl) w ∧ denotes T w (x*(ω:O)^y) := by
  obtain ⟨a,h,w⟩ := log_hits g p l
  obtain ⟨b,k,t⟩ := log_hits g q r
  rw [Ordinal.log_opow one_lt_omega0] at t
  obtain ⟨c,m,_,d⟩ := addTrial_hits g w t
  obtain ⟨i,f,o⟩ := exp_hits g d (powerLimit_add ((Ordinal.log_le_self _ _).trans_lt l)
    ((right_le_opow y one_lt_omega0).trans_lt r))
  rw [mul_power_of_first (first_power u) v]
  exact ⟨i,h.next (k.next (m.next f)),o⟩

def mulTerm (g : Jumps T F) (i : ℕ×ℕ) (X : Pat) : Trial (ℕ×ℕ) :=
  if X=[] then ret i else (childTrial T X).thenDo (mulPrincipal g i)

theorem mulTerm_hits (g : Jumps T F) (p : denotes T ij x) (q : Here (ceilingRows T n) X a)
    (l : x<powerLimit) (r : a<powerLimit) (u : 0<x) :
    ∃ w, Hits (mulTerm g ij X) w ∧ denotes T w (x*a) := by
  by_cases e : X=[]
  · subst X
    rw [hasRankRaw_unique q.block.rank Product.unit.rank,mul_one]
    exact ⟨_,by rw [mulTerm,if_pos rfl];exact ret_hits _,p⟩
  obtain ⟨y,rfl⟩ := (RankLinked.ofBlock q.block).power
  obtain ⟨_,_,k⟩ := atRoot_hits g q
  obtain ⟨j,v⟩ := childTrial_hits k
  obtain ⟨w,h,d⟩ := mulPrincipal_hits g p (childTrial_ok g q.block v) l r u
    (positive_exponent q.block (List.length_pos_iff.mpr e))
  rw [mulTerm,if_neg e]
  exact ⟨_,v.next h,d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulNatural_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulPrincipal_hits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mulTerm_hits
