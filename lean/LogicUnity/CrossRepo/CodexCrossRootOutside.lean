import LogicUnity.CrossRepo.CodexCrossRootStarts
import LogicUnity.CrossRepo.RoadCrossRootTailFinds
import LogicUnity.CrossRepo.RoadCrossRootCallsOnlyTapes

/-!
# CROSS-ROOT. Comparison on OrdG and the remaining limit tapes

The comparison and names are partial recursive, with the public domain
hypotheses. No assumption about the existence of ranks for all valid
tapes is needed. It now suffices to deal with limit tapes outside OrdG.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc.Gen RoadCrossRoot.Walk
open RoadCrossRoot.Open RoadCrossRoot.More
open RoadCrossRoot.Comp (ordG_test)
open RoadCrossRoot.CallsOnly (LimitStep mainQuestion_iff_limitStep)
open GeminiCrossRootNamesBridge (ComparesOn names_iff_comparesOn InChainCone names_union_of_test)
open Tail (OrdG)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep

theorem namesG : RoadCrossRoot.Open.Names Tail.OrdG := Tail.ordG_iff.mpr namesE
theorem comparesG : ComparesOn Tail.OrdG :=
  (names_iff_comparesOn fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w).mp namesG
theorem comparesE : ComparesOn OutsideFour.OrdE :=
  (names_iff_comparesOn fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w).mp namesE
theorem comparesJ : ComparesOn Entry.OrdJ :=
  (names_iff_comparesOn fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w).mp namesJ
theorem comparesB : ComparesOn Back.OrdB :=
  (names_iff_comparesOn fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w).mp namesB

theorem main_iff_outside : MainQuestion ↔ Names (fun P => ¬ OrdG P) := by
  refine ⟨fun h => h.mono fun _ _ => trivial,fun h => ?_⟩
  exact (names_union_of_test ordG_test namesG h).mono fun P _ => Classical.em (OrdG P)

theorem main_iff_finds : MainQuestion ↔ Finds (fun P => ¬ OrdG P) OrdG := by
  exact main_iff_outside.trans (names_iff_finds_in
    (fun _ ⟨_,w⟩ => RoadCrossRoot.Joint.JointInput.path w) namesG)

/-- Only a limit tape outside OrdG requires new work. The program is
given one name, of the rank of the indicated child. -/
def OutsideStep (at' : Pat → ℕ) : Prop :=
  ∃ F : Pat × CutAddr →. CutAddr, Partrec F ∧ ∀ P Q x y i, ¬ OrdG P → Valid P →
    Raw.case P = .limit → HasRankRaw P x → x < height εF →
    rawStep P (at' P) = some Q → HasRankRaw Q y → Nm i y → ∃ j ∈ F (P,i), Nm j x

theorem outside_step_iff {at' : Pat → ℕ} : LimitStep at' ↔ OutsideStep at' := by
  constructor
  · rintro ⟨F,c,s⟩
    exact ⟨F,c,fun P Q x y i _ => s P Q x y i⟩
  rintro ⟨F,c,s⟩
  obtain ⟨t,ct,dom,ok⟩ := ordG_test
  obtain ⟨f,cf,h⟩ := namesG
  refine ⟨fun p => (t p.1).bind fun b => cond b (f p.1) (F p),?_,?_⟩
  · exact (ct.comp Computable.fst.partrec).bind (Partrec.cond Computable.snd
      (cf.comp (Computable.fst.comp Computable.fst).partrec)
      (c.comp Computable.fst.partrec))
  intro P Q x y i v l r b e u d
  obtain ⟨z,m⟩ := Part.dom_iff_mem.mp (dom P v ⟨x,r⟩)
  cases z with
  | true =>
    obtain ⟨j,p,a⟩ := h P x ((ok P _ m).mp rfl) v r b
    exact ⟨j,Part.mem_bind m p,a⟩
  | false =>
    obtain ⟨j,p,a⟩ := s P Q x y i (fun k => Bool.false_ne_true ((ok P _ m).mpr k)) v l r b e u d
    exact ⟨j,Part.mem_bind m p,a⟩

theorem main_iff_outside_step {at' : Pat → ℕ} (c : Computable at') :
    RoadCrossRoot.Open.MainQuestion ↔ OutsideStep at' :=
  (mainQuestion_iff_limitStep c).trans outside_step_iff

end LogicUnity.CrossRepo.CodexCrossRoot

