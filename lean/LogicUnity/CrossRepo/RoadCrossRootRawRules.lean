import LogicUnity.CrossRepo.RoadCrossRootGuards

/-!
# Translation rules on raw tapes

The checks are finite and the arithmetic runs separately. Each successful
check certifies that the associated computation eventually returns a name.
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

def Translated (T : ℕ → Pat) (P : Pat) (h : Trial (ℕ×ℕ)) : Prop :=
  Valid P ∧ ∃ x ij, HasRankRaw P x ∧ Hits h ij ∧ denotes T ij x

def mixedTrial (T : ℕ → Pat) (P : Pat) : Trial (ℕ×ℕ) :=
  ⟨fun n=>transMixed T n P,fun l h=>transMixed_mono l h⟩

theorem mixed_translated (g : Jumps T F) (l : recognized T P=true) :
    Translated T P (mixedTrial T P) := by
  obtain ⟨n,ij,w⟩ := (transMixed_domain g).mpr l
  obtain ⟨_,v,x,t,d,_⟩ := transMixed_sound g w
  exact ⟨v,x,ij,t,⟨n,w⟩,d⟩

theorem reached_translated (g : Jumps T F) (l : Reaches (family T n) P) :
    Translated T P (endpoint T P) := by
  obtain ⟨ij,u⟩ := (endpoint_iff g).mpr ⟨n,l⟩
  obtain ⟨_,v,x,t,d⟩ := endpoint_sound g u
  exact ⟨v.valid,x,ij,t,u,d⟩

def plusTrial (T : ℕ → Pat) (s t : Trial (ℕ×ℕ)) : Trial (ℕ×ℕ) :=
  s.thenDo fun i=>t.thenDo (addTrial T i)

theorem Translated.add (g : Jumps T F) (u : Translated T U h₁)
    (v : Translated T (base++D) h₂) (s : Stable U) (d : Isolated D) :
    Translated T (inflate U D) (plusTrial T h₁ h₂) := by
  obtain ⟨u,x,i,t,h,r⟩ := u
  obtain ⟨v,y,j,t',h',r'⟩ := v
  obtain ⟨w,k,_,e⟩ := addTrial_hits g r r'
  exact ⟨inflate_valid u v,x+y,w,add_isolated u s v d t t',h.next (h'.next k),e⟩

theorem Translated.times (g : Jumps T F) (v : Translated T (base++D) h₁)
    (s : Stable (base++D)) (d : Isolated D) (l : 0<D.length) :
    Translated T (omegaPointer D) (h₁.thenDo (timesOmega T)) := by
  obtain ⟨v,x,i,t,h,r⟩ := v
  obtain ⟨w,k,e⟩ := timesOmega_hits g r
  exact ⟨omega_valid v l,x*ω,w,omega_pointer_rank l v s d t,h.next k,e⟩

def Unary (P Q : Pat) : Prop :=
  (Raw.case P=.del ∧ P.dropLast=Q) ∨ (Raw.case P=.M ∧ M P=some Q) ∨
  (Raw.case P=.successor ∧ P.dropLast=Q)

instance (P Q : Pat) : Decidable (Unary P Q) := by unfold Unary;infer_instance

def rewind (T : ℕ → Pat) (P : Pat) (h : Trial (ℕ×ℕ)) : Trial (ℕ×ℕ) :=
  if Raw.case P=.successor then plusTrial T h (endpoint T stem) else h

theorem Translated.back (g : Jumps T F) (q : Translated T Q h₁)
    (v : Valid P) (w : Unary P Q) : Translated T P (rewind T P h₁) := by
  obtain ⟨_,x,i,t,h,r⟩ := q
  refine ⟨v,?_⟩
  rcases w with ⟨c,rfl⟩|⟨c,e⟩|⟨c,rfl⟩
  · simp only [rewind,c,reduceCtorEq,if_false]
    exact ⟨_,_,.del c t,h,r⟩
  · simp only [rewind,c,reduceCtorEq,if_false]
    exact ⟨_,_,.trans c e t,h,r⟩
  · obtain ⟨j,k,d⟩ := one_hits g
    obtain ⟨_,l,_,a⟩ := addTrial_hits g r d
    rw [rewind,if_pos c]
    exact ⟨_,_,.succ c t,h.next (k.next l),a⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixed_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.reached_translated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Translated.add
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Translated.times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Translated.back
