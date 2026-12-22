import LogicUnity.CrossRepo.RoadCrossRootLocalComplete

/-!
# Two explicit reductions between translation and a local limit rule

The reductions run on ordinary data. The quantified correctness laws
do not impose an effectiveness condition on arbitrary Lean functions.
An executable solution in either direction gives one in the other.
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

variable {code : LimitCode}

def freezeAt (a : ℕ → Option Address) : ℕ → Option Address
  | 0 => none
  | n+1 => (freezeAt a n).or (a n)

theorem freezeAt_next {a : ℕ → Option Address} (h : freezeAt a n=some ij) :
    freezeAt a (n+1)=some ij := by rw [freezeAt,h];rfl

theorem freezeAt_mono {a : ℕ → Option Address} (l : n≤m) (h : freezeAt a n=some ij) :
    freezeAt a m=some ij := by
  induction l with
  | refl => exact h
  | step _ t => exact freezeAt_next t

theorem freezeAt_some {a : ℕ → Option Address} (h : freezeAt a n=some ij) :
    ∃ k, a k=some ij := by
  induction n with
  | zero => simp [freezeAt] at h
  | succ n ih =>
    rw [freezeAt] at h
    cases t : freezeAt a n with
    | none =>
      rw [t] at h
      exact ⟨n,h⟩
    | some i =>
      rw [t] at h
      obtain rfl := Option.some.inj h
      exact ih t

def compileLimit (f : LimitCode) (P : Pat) : Trial Address :=
  ⟨freezeAt (fun n=>localRun f n P),fun l t=>freezeAt_mono l t⟩

structure Solves (t : Pat → Trial Address) : Prop where
  safe : ∀ ⦃P x i⦄, Target P x → Hits (t P) i → denotes epsStep i x
  total : ∀ ⦃P x⦄, Target P x → ∃ i, Hits (t P) i

theorem compileLimit_first (h : LimitLaw code) (p : Target P x)
    (t : Hits (compileLimit code P) ij) : FirstName epsStep ij x := by
  obtain ⟨n,u⟩ := t
  obtain ⟨k,v⟩ := freezeAt_some (a:=fun n=>localRun code n P) (n:=n) u
  exact localRun_first h p v

theorem LimitLaw.compile (h : LimitLaw code) : Solves (compileLimit code) := by
  refine ⟨fun _ _ _ p t=>(compileLimit_first h p t).1,?_⟩
  intro Q y p
  obtain ⟨n,w⟩ := localRun_total h p
  obtain ⟨i,t⟩ := Option.isSome_iff_exists.mp (w n le_rfl)
  let a := fun k=>localRun code k Q
  cases s : freezeAt a n with
  | some j => exact ⟨j,n,s⟩
  | none =>
    refine ⟨i,n+1,?_⟩
    change freezeAt a (n+1)=_
    rw [freezeAt,s]
    exact t

def asLimit (t : Pat → Trial Address) : LimitCode := fun P n _=>(t P).run n

theorem Solves.localLaw {t : Pat → Trial Address} (v : Solves t) : LimitLaw (asLimit t) := by
  refine ⟨fun _ _ p _ n _ _ _ h=>v.safe p ⟨n,h⟩,?_⟩
  intro Q y p _ _
  obtain ⟨i,k,h⟩ := v.total p
  exact ⟨k,fun _ l _ _ _=>Option.isSome_iff_exists.mpr ⟨i,(t Q).stays l h⟩⟩

theorem local_equivalence : (∃ t, Solves t) ↔ ∃ f, LimitLaw f :=
  ⟨fun ⟨_,v⟩=>⟨_,v.localLaw⟩,fun ⟨_,h⟩=>⟨_,h.compile⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.freezeAt_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.freezeAt_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.freezeAt_some
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.compileLimit_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.LimitLaw.compile
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Solves.localLaw
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.local_equivalence
