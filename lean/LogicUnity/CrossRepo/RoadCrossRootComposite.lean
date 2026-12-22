import LogicUnity.CrossRepo.RoadCrossRootAssemblyDomain

/-!
# One tape-only translator for the full composite input class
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

def transComposite (fuel : ℕ) (P : Pat) : Option (ℕ×ℕ) :=
  (composite.fromTape P).run fuel

theorem transComposite_mono (l : fuel≤fuel') (t : transComposite fuel P=some ij) :
    transComposite fuel' P=some ij := (composite.fromTape P).stays l t

theorem transComposite_domain :
    (∃ fuel ij, transComposite fuel P=some ij) ↔ CompositeInput P := by
  rw [show (∃ fuel ij, transComposite fuel P=some ij) ↔
    ∃ ij, Hits (composite.fromTape P) ij from exists_comm, Machine.fromTape_iff]
  exact ⟨fun ⟨_,p⟩=>composite_inv p,CompositeInput.complete⟩

theorem transComposite_sound (h : transComposite fuel P=some ij) :
    accepts epsStep ij=true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotes epsStep ij x ∧
      x<height (fun a=>ε_ a) := by
  have p := composite_ok (Machine.fromTape_ok (M:=composite) (P:=P) (ij:=ij) ⟨fuel,h⟩)
  obtain ⟨x,r,q⟩ := p.value
  exact ⟨(domain epsilon_jump _).mpr ⟨_,q⟩,p.valid,x,r,q,
    (spectrum epsilon_jump _).mp ⟨_,q⟩⟩

theorem transComposite_rank (h : transComposite fuel P=some ij) (r : HasRankRaw P x) :
    denotes epsStep ij x := by
  obtain ⟨_,_,_,w,q,_⟩ := transComposite_sound h
  rwa [hasRankRaw_unique w r] at q

theorem transComposite_cmp (h : transComposite fuel P=some ij) (r : HasRankRaw P x)
    (q : denotes epsStep kl y) : (cmpName epsStep kl ij).Compares y x :=
  cmpName_spec epsilon_jump (transComposite_rank h r) _ _ q

theorem transComposite_mixed (h : p.legal) :
    ∃ n i, transComposite n (p.tape epsStep)=some i ∧ denotes epsStep i (p.rank (fun a=>ε_ a)) := by
  have c : CompositeInput (p.tape epsStep) := .old (.mixed
    (Option.isSome_iff_exists.mpr ⟨_,describe_out epsilon_jump h⟩))
  obtain ⟨n,i,t⟩ := transComposite_domain.mpr c
  exact ⟨_,_,t,transComposite_rank t (Mixed.literal epsilon_jump p h).2⟩

theorem Assembled.translate (p : Assembled U x) :
    ∃ n i, transComposite n (stem++U)=some i ∧ denotes epsStep i x := by
  obtain ⟨n,i,t⟩ := transComposite_domain.mpr (.block p)
  exact ⟨_,_,t,transComposite_rank t p.block.rank⟩

theorem CompositeInput.ranked (p : CompositeInput P) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ x<height (fun a=>ε_ a) := by
  obtain ⟨_,_,t⟩ := transComposite_domain.mpr p
  obtain ⟨_,v,x,r,_,l⟩ := transComposite_sound t
  exact ⟨v,x,r,l⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_cmp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transComposite_mixed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Assembled.translate
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.CompositeInput.ranked
