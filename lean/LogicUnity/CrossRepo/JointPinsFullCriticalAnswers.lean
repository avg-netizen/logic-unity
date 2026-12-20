import LogicUnity.CrossRepo.JointPinsFullCriticalCert

/-!
# The original acted word gives all completion answers

Only the first two points have to lie on the dyadic ladder. The
other entries and every point of a request can be arbitrary.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z
variable {r : ℕ} {f h : X → X} {p q : ℕ → ℕ} {x y : ℕ → X}
open SubtleReflection (Refl)
local notation "Ft" => SubtleOmega.Fact
local notation "Form" => ReflectionCompletion.ShapedFacts.Shape
variable {xs ys : List X} {c : X} {l : ℕ}
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder ReflectionCompletion
open RealizeQiTrace AppSemanticCompletion
open RealizeQiProcess (rowCode)
open RealizePair (Answered)
variable {P Q : Pat} {T : Deck} {C : ComposeLaws B}

variable {z} (d : Logical (B:=B) z)
include d

theorem response {a : B.A} {us : List X} (e : Elementary (B.act a))
    (r : RowActs B a xs l) (inc : xs.Pairwise (· < ·)) (s : Suitable xs l)
    (ma : B.crit a ∈ Set.range g) (mb : ∃ j, xs[1]? = some (g j)) (req : ReqAt xs l us) :
    Answered (B.act a) (B.act a (B.act a (B.crit a))) xs l us := by
  obtain ⟨i,h⟩ := ma
  obtain ⟨j,p⟩ := mb
  have b : i < j := by
    obtain ⟨k,w⟩ := List.getElem?_eq_some_iff.mp p
    rw [←(strict B z).lt_iff_lt,h,r.1.choose_spec,←w]
    exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by decide)
  have m := mover d b
  rw [h] at m
  refine RealizePair.two_pins r inc s e (e.mover (B.crit_fix _) (B.crit_lt _)) m ?_ req
  rw [←h,sends z b,p]

variable (L : Leveled) (J : Laver B C)
include L J

theorem respond (h : Realized C z P T) (i : n < P.length) (suit : suitable P[n].1 = true)
    (el : Elementary (B.act (eval C z (rowCode T n)))) {us : List X}
    (req : ReqAt (P[n].1.map (RealizeQiTrace.interpret C z T).1) P[n].2 us) :
    let θ := (RealizeQiTrace.interpret C z T).1
    Answered (B.act (eval C z (rowCode T n))) (θ (n+2)) (P[n].1.map θ) P[n].2 us := by
  let θ := (RealizeQiTrace.interpret C z T).1
  have t : n < T.2.length := by rw [h.length];exact i
  have b : n < (RealizeQiTrace.interpret C z T).2.length := by simp [RealizeQiTrace.interpret,t]
  have r := h.rows.get i b
  change RowActs B ((T.2.map (eval C z))[n]'b) (P[n].1.map θ) P[n].2 at r
  rw [List.getElem_map] at r
  have code : rowCode T n = T.2[n] := List.getD_eq_getElem _ _ t
  rw [←code] at r
  have row := h.valid.rows n i
  obtain ⟨sz,l2⟩ := suitable_size row suit
  have inc : (P[n].1.map θ).Pairwise (· < ·) :=
    List.pairwise_map.mpr (row.increasing.imp fun a => h.mono a)
  have len : (P[n].1.map θ).length = 2*P[n].2+1 := by rw [List.length_map,sz]
  have two : ∃ j, (P[n].1.map θ)[1]? = some (g j) := by
    rw [List.getElem?_eq_getElem (by omega),List.getElem_map]
    obtain ⟨j,w⟩ := named L J T (P[n].1[1]'(by omega))
    exact ⟨j,congrArg some w.symm⟩
  have one : B.crit (eval C z (rowCode T n)) ∈ Set.range g :=
    ⟨_,(RealizeQiUniversality.critical L z J _).symm⟩
  have v := response d el r inc ⟨len,l2⟩ one two req
  have im := image_last r len (by omega)
  rw [←r.1.choose_spec,List.getElem_map] at im
  have eq : P[n].1[2*P[n].2]'(by omega) = n+2 := by
    have q := row.next
    rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
    simpa only [sz,Nat.add_sub_cancel] using q
  rw [eq] at im
  rw [←im] at v
  exact v


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.response
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.respond
