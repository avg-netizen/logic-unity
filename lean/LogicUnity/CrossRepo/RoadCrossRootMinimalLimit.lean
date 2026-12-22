import LogicUnity.CrossRepo.RoadCrossRootBlindObstruction

/-!
# First missing inputs and their effective strict lower cuts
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

structure MissingLimit (P : Pat) (x : O) : Prop where
  target : Target P x
  missed : ¬CompositeInput P
  kind : Raw.case P=.limit
  children : ∀ Q, StepR rawStep Q P → CompositeInput Q

theorem missing_limit (p : Target P x) (b : ¬CompositeInput P) :
    ∃ Q y, Reaches P Q ∧ y≤x ∧ MissingLimit Q y := by
  have a := raw_calls_accessible p.2.1
  induction a generalizing x with
  | intro P _ ih =>
    by_cases h : ∀ Q, StepR rawStep Q P → CompositeInput Q
    · refine ⟨P,x,.refl _,le_rfl,p,b,?_,h⟩
      by_contra c
      obtain ⟨Q,e⟩ := p.unary_exists b c
      exact b (.back (h _ ⟨_,e⟩) p.1 (Target.unary e c))
    push Not at h
    obtain ⟨Q,⟨j,e⟩,m⟩ := h
    obtain ⟨y,q⟩ := p.child e
    obtain ⟨z,l,r⟩ := rank_below_call p.2.1 ⟨j,e⟩
    obtain rfl := hasRankRaw_unique q.2.1 r
    obtain ⟨R,w,u,t,s⟩ := ih Q ⟨j,e⟩ q m
    exact ⟨R,w,(Reaches.call ⟨j,e⟩).trans u,t.trans l,s⟩

def childWitness (P : Pat) (i : Address) (a : ℕ×ℕ) : Bool :=
  ((rawStep P a.1).bind (transFirst a.2)).any (ltName epsStep i)

def lowerCut (P : Pat) (i : Address) : Trial (ℕ×ℕ) :=
  ⟨search (childWitness P i),fun l h=>search_mono l h⟩

theorem lowerCut_sound (r : HasRankRaw P x) (d : denotes epsStep ij y)
    (h : Hits (lowerCut P ij) kl) : y<x := by
  obtain ⟨n,t⟩ := h
  have w := search_some (p:=childWitness P ij) (fuel:=n) t
  rw [childWitness,Option.any_eq_true] at w
  obtain ⟨i,b,u⟩ := w
  obtain ⟨Q,e,v⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨_,_,z,r',q,_⟩ := transFirst_sound v
  obtain ⟨a,l,s⟩ := rank_below_call r ⟨_,e⟩
  exact ((comparison epsilon_jump d q.1).mp u).trans_le
    ((hasRankRaw_unique r' s).trans_le l)

theorem MissingLimit.lower_iff (m : MissingLimit P x) (d : denotes epsStep ij y) :
    (∃ a, Hits (lowerCut P ij) a) ↔ y<x := by
  refine ⟨fun ⟨_,h⟩=>lowerCut_sound m.target.2.1 d h,?_⟩
  have c := m.kind
  have h := m.children
  cases m.target.2.1 with
  | lim f q l e r =>
    intro t
    obtain ⟨j,u⟩ := Ordinal.lt_iSup_iff.mp t
    have w : rawStep P j=some (q j) := by simpa only [rawStep,l] using e j
    obtain ⟨n,i,v⟩ := transFirst_domain.mpr (h _ ⟨_,w⟩)
    have p := (transFirst_spec (h _ ⟨_,w⟩) (r j)).mp ⟨_,v⟩
    have a : childWitness P ij (j,n)=true := by
      rw [childWitness,Option.any_eq_true]
      exact ⟨i,Option.bind_eq_some_iff.mpr ⟨_,w,v⟩,
        (comparison epsilon_jump d p.1).mpr u⟩
    obtain ⟨k,b,t⟩ := search_halts a
    exact ⟨b,k,t⟩
  | _ => simp_all only [reduceCtorEq]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.missing_limit
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.lowerCut_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.MissingLimit.lower_iff
