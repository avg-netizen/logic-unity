import LogicUnity.CrossRepo.RoadCrossRootLeastName

/-!
# Canonical outputs across all successful composite translations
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

def transFirst (fuel : ℕ) (P : Pat) := (transComposite fuel P).bind qiNormalize

theorem transFirst_mono (l : fuel≤fuel') (h : transFirst fuel P=some ij) :
    transFirst fuel' P=some ij := by
  obtain ⟨k,t,v⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨k,transComposite_mono l t,v⟩

theorem transFirst_sound (h : transFirst fuel P=some ij) :
    Valid P ∧ accepts epsStep ij=true ∧ ∃ x, HasRankRaw P x ∧ FirstName epsStep ij x ∧
      x<height (fun a=>ε_ a) := by
  obtain ⟨k,t,v⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,u,x,r,q,l⟩ := transComposite_sound t
  have p := (qiNormalize_spec q).mp v
  exact ⟨u,(domain epsilon_jump _).mpr ⟨_,p.1⟩,x,r,p,l⟩

theorem transFirst_domain : (∃ n ij, transFirst n P=some ij) ↔ CompositeInput P := by
  rw [←transComposite_domain]
  constructor
  · rintro ⟨n,_,h⟩
    obtain ⟨i,t,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨n,i,t⟩
  rintro ⟨n,i,h⟩
  obtain ⟨k,t⟩ := Option.isSome_iff_exists.mp
    ((qiNormalize_domain i).trans (transComposite_sound h).1)
  exact ⟨n,k,Option.bind_eq_some_iff.mpr ⟨i,h,t⟩⟩

theorem transFirst_spec (h : CompositeInput P) (r : HasRankRaw P x) :
    (∃ n, transFirst n P=some ij) ↔ FirstName epsStep ij x := by
  constructor
  · rintro ⟨n,t⟩
    obtain ⟨_,_,_,s,q,_⟩ := transFirst_sound t
    rwa [hasRankRaw_unique r s]
  intro f
  obtain ⟨n,k,w⟩ := transFirst_domain.mpr h
  obtain ⟨_,_,_,s,q,_⟩ := transFirst_sound w
  rw [hasRankRaw_unique s r] at q
  exact ⟨_,w.trans (congrArg some (q.unique f))⟩

theorem transFirst_compare (t : transFirst fuel P=some ij) (u : transFirst fuel' Q=some kl)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) :
    (ij=kl ↔ x=y) ∧ (cmpName epsStep ij kl).Compares x y := by
  obtain ⟨_,_,_,a,p,_⟩ := transFirst_sound t
  obtain ⟨_,_,_,b,q,_⟩ := transFirst_sound u
  rw [hasRankRaw_unique a r] at p
  rw [hasRankRaw_unique b s] at q
  refine ⟨⟨?_,?_⟩,cmpName_spec epsilon_jump q.1 _ _ p.1⟩
  · rintro rfl
    exact qi_same p.1 q.1
  rintro rfl
  exact p.unique q

theorem transFirst_Mixed (h : p.legal) :
    ∃ n i, transFirst n (p.tape epsStep)=some i ∧
      i.1=(Mixed.Normal.canonical p).depth ∧ canonicalName epsilon_jump (p.tape epsStep)=some i := by
  obtain ⟨i,e,w,d⟩ := canonicalName_total epsilon_jump h
  have c : CompositeInput (p.tape epsStep) := .old (.mixed
    (Option.isSome_iff_exists.mpr ⟨_,describe_out epsilon_jump h⟩))
  obtain ⟨n,r⟩ := (transFirst_spec c (Mixed.literal epsilon_jump p h).2).mpr w
  exact ⟨_,_,r,d,e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_compare
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transFirst_Mixed
