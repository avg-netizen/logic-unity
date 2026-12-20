import LogicUnity.CrossRepo.JointPinsCardinalPaired
import LogicUnity.CrossRepo.JointPinsCardinalPlacement
import LogicUnity.CrossRepo.JointPinsFullLimitStageCriterion

/-!
# The original signed equation is necessary on every full input hull

The two old words agree with the original shifts on the smaller
reflecting hull. Their product therefore has the required restriction,
even without requiring either word on the rest of the carrier.
No hypotheses about freeness or about the table limits enter here.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
namespace Native
variable {H A T : Set (IterUlt M)} {S : Set ℕ} {c : Cardinal.{u}}

theorem extend_signed (v : PairSlots.Reflect H) (f : H → I)
    (d : Elementary f) (r : ∀ n (x y : ℕ → H), E n x y ↔ E n (f ∘ x) (f ∘ y))
    (q : ∀ z : H, f (v.act skipSecond_strict z) = kShift M (up M z.val)) :
    Signed H := by
  classical
  haveI : Nonempty I := ⟨seed (M:=M) 0⟩
  let g (p : I) := if m : p ∈ H then f ⟨p,m⟩ else
    kShift M (up M (Function.invFun (kShift M) p))
  have a (p : H) : g p.val = f p := dif_pos p.property
  refine ⟨g,(suborder_iff v).mpr ?_,?_⟩
  · have e : g ∘ (Subtype.val : H → I) = f := funext a
    exact ⟨by rw [e]; exact d,fun n x y => by
      change E n x y ↔ E n ((g ∘ Subtype.val) ∘ x) ((g ∘ Subtype.val) ∘ y)
      rw [e]
      exact r n x y⟩
  intro z
  by_cases h : kShift M z ∈ H
  · let x : H := ⟨z,v.reflects skipSecond_strict z h⟩
    exact (a (v.act skipSecond_strict x)).trans (q x)
  simp only [g,dif_neg h,Function.leftInverse_invFun (skip_mover M).mono.injective z]

theorem signed_pattern {B : EmbeddingAlgebra.{u,v} A} {z : B.A}
    (w : Full.Pattern H A B z) : Signed H := by
  let e : H → A := Set.inclusion w.subset
  let v := w.smaller
  let J := uWord B z 0
  let K := uWord B z 1
  let R := B.app K J
  have je (x : H) : B.act J (e x) = e (v.act succ_strict x) :=
    Subtype.ext ((w.shifts 0 (e x) x.property).trans (congrFun (PairSlots.old_zero M) _))
  have ke (x : H) : B.act K (e x) = e (v.act skipSecond_strict x) :=
    Subtype.ext ((w.shifts 1 (e x) x.property).trans (congrFun (PairSlots.old_one M) _))
  have iv : Elementary e := fun φ x =>
    (w.carrier.incl φ (e ∘ x)).symm.trans (v.incl φ x)
  refine extend_signed v (Subtype.val ∘ B.act R ∘ e)
    (w.carrier.incl.comp ((w.elem R).comp iv)) ?_ ?_
  · intro n x y
    exact (v.rows n x y).trans ((w.carrier.pins _ (e ∘ x) (e ∘ y)).symm.trans
      ((w.signed R _ _ _).trans (w.carrier.pins _ _ _)))
  intro x
  change (B.act (B.app K J) (e (v.act skipSecond_strict x))).val = _
  rw [←ke,B.act_app,je,ke]
  rfl

theorem signed_native (h : NativeOn S T c) : Signed T := by
  obtain ⟨_,_,_,_,_,i,_,r,_,_⟩ := h
  exact (signed_pattern r).mono i

def MeasuredOn (T : Set I) (c : Cardinal.{u}) :=
  ∃ (H A : Set I) (F : ℕ → I → I), T ⊆ H ∧ H ⊆ A ∧ #A ≤ c ∧
    PairSlots.Tower H A F ∧ Products.Measured A F

theorem signed_measured (h : MeasuredOn T c) : Signed T := by
  obtain ⟨H,A,F,t,a,_,w,_⟩ := h
  exact Signed.mono (F:=A) ⟨F 0,w.diagram,w.eq⟩ (t.trans a)

theorem obstruction (b : threshold M ≤ c) (m : c ≤ 2 ^ #Ω) :
    ∃ T : Set I, #T = c ∧ ¬ Signed T ∧
      (∀ d, ¬ MeasuredOn T d) ∧ ∀ S d, ¬ NativeOn S T d := by
  obtain ⟨T,e,n⟩ := (failure_interval M c).mpr ⟨b,m⟩
  exact ⟨T,e,n,fun _ h => n (signed_measured h),fun _ _ h => n (signed_native h)⟩

end Native

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.extend_signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.signed_pattern
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.signed_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.signed_measured
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Native.obstruction
