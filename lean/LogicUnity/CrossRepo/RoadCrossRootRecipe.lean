import LogicUnity.CrossRepo.RoadCrossRootRawRules

/-!
# Finite certificates for translation beyond Mixed

An endpoint certificate is a finite walk, even when the endpoint is a whole
chain root. The tape at a sum is checked by replay, with the shift performed
by the original raw operation.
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

inductive Recipe
  | mixed (P : Pat)
  | path (n : ℕ) (ys : List ℕ)
  | add (left right : Recipe)
  | times (arg : Recipe)
  | back (P : Pat) (arg : Recipe)

def Recipe.replay (T : ℕ → Pat) : Recipe → Option Pat
  | .mixed P => if recognized T P then some P else none
  | .path n ys => walk rawStep (family T n) ys
  | .add u v => (u.replay T).bind fun U=>(v.replay T).bind fun V=>
    if stableOK U && isolatedOK (V.drop 2) then some (inflate U (V.drop 2)) else none
  | .times v => (v.replay T).bind fun V=>
    if stableOK V && isolatedOK (V.drop 2) && decide (0<(V.drop 2).length) then
      some (omegaPointer (V.drop 2)) else none
  | .back P v => (v.replay T).bind fun V=>
    if patternSyntax P && decide (Unary P V) then some P else none

def Recipe.compute (T : ℕ → Pat) : Recipe → Trial (ℕ×ℕ)
  | .mixed P => mixedTrial T P
  | .path n ys => endpoint T ((walk rawStep (family T n) ys).getD base)
  | .add u v => plusTrial T (u.compute T) (v.compute T)
  | .times v => (v.compute T).thenDo (timesOmega T)
  | .back P v => rewind T P (v.compute T)

private theorem conditional {b : Prop} [Decidable b] :
    (if b then some P else none) = some Q ↔ b ∧ P=Q := by
  split <;> simp_all

theorem Recipe.correct (g : Jumps T F) {a : Recipe} (l : a.replay T=some P) :
    Translated T P (a.compute T) := by
  induction a generalizing P with
  | mixed Q =>
    simp only [replay,conditional] at l
    obtain ⟨h,rfl⟩ := l
    exact mixed_translated g h
  | path n ys =>
    rw [replay] at l
    rw [compute,l,Option.getD_some]
    exact reached_translated g (walk_reach l)
  | add u v ih jh =>
    simp only [replay,Option.bind_eq_some_iff,conditional,
      Bool.and_eq_true] at l
    obtain ⟨U,a,V,b,⟨s,t⟩,rfl⟩ := l
    have f := ih a
    have h := jh b
    exact Translated.add g f (by rwa [peel h.1]) ((stableOK_iff f.1).mp s)
      (isolatedOK_iff.mp t)
  | times v ih =>
    simp only [replay,Option.bind_eq_some_iff,conditional,
      Bool.and_eq_true,decide_eq_true_eq] at l
    obtain ⟨V,b,⟨⟨s,t⟩,k⟩,rfl⟩ := l
    have h := ih b
    exact Translated.times g (by rwa [peel h.1]) (by rw [peel h.1];exact (stableOK_iff h.1).mp s)
      (isolatedOK_iff.mp t) k
  | back Q v ih =>
    simp only [replay,Option.bind_eq_some_iff,conditional,
      Bool.and_eq_true,decide_eq_true_eq] at l
    obtain ⟨V,b,⟨s,t⟩,rfl⟩ := l
    exact Translated.back g (ih b) (valid_iff_syntax.mpr s) t

def Covered (T : ℕ → Pat) (P : Pat) := ∃ a : Recipe, a.replay T=some P

theorem Covered.valid (g : Jumps T F) (h : Covered T P) : Valid P := by
  obtain ⟨_,w⟩ := h
  exact (Recipe.correct g w).1

theorem Covered.mixed (h : recognized T P=true) : Covered T P :=
  ⟨.mixed P,by simp [Recipe.replay,h]⟩

theorem Covered.path (h : Reaches (family T n) P) : Covered T P := by
  obtain ⟨ys,w⟩ := reach_walk h
  exact ⟨.path n ys,w⟩

theorem Covered.add (g : Jumps T F) (u : Covered T U) (v : Covered T (base++D))
    (s : Stable U) (i : Isolated D) : Covered T (inflate U D) := by
  have k := (stableOK_iff (u.valid g)).mpr s
  obtain ⟨l,p⟩ := u
  obtain ⟨r,q⟩ := v
  exact ⟨.add l r,by simp [Recipe.replay,p,q,k,show (base++D).drop 2=D from rfl,isolatedOK_iff.mpr i]⟩

theorem Covered.times (g : Jumps T F) (v : Covered T (base++D)) (s : Stable (base++D))
    (i : Isolated D) (l : 0<D.length) : Covered T (omegaPointer D) := by
  have k := (stableOK_iff (v.valid g)).mpr s
  obtain ⟨r,q⟩ := v
  exact ⟨.times r,by simp only [Recipe.replay,q,Option.bind_some,k,show (base++D).drop 2=D from rfl,
    isolatedOK_iff.mpr i,decide_eq_true l,Bool.and_self,if_true]⟩

theorem Covered.back (v : Valid P) (h : Unary P Q) (q : Covered T Q) : Covered T P := by
  obtain ⟨r,w⟩ := q
  exact ⟨.back P r,by simp [Recipe.replay,w,valid_iff_syntax.mp v,h]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Recipe.correct
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.valid
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.path
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.add
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.times
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Covered.back
