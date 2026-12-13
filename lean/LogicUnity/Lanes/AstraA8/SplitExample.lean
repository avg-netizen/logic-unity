import LogicUnity.Lanes.AstraA8.FloorTests
import LogicUnity.Lanes.AstraA8.ThreeJump

/-! Two literal splits with a ranked W. The interval before the new donor
cannot be supplied by any strict descendant of the original strict prefix. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA7 (Floor.F Stages.startTape)
open RawRelativeClosure

def beforeDonor := floorEntry++[nodeRow 0 6]
def donor7 : R := ([3,4,5,6,7,8],3)
def splitW := beforeDonor++[donor7]

theorem no_donor_piece (n : ℕ) : ¬Piece beforeDonor n [donor7] := by
  have under (X) (path : TransGen (StepR rawStep) X beforeDonor) :
      Under Floor.F X ∧ Six X := by
    induction path using TransGen.head_induction_on with
    | single g =>
      rw [step_succ (show Raw.case beforeDonor=.successor by decide) g.choose_spec]
      change Under Floor.F floorEntry ∧ Six floorEntry
      have h : Under Floor.F (Stages.startTape 1) :=
        .pre .self (List.prefix_append ..) (by decide)
      have k : Under Floor.F floorCap := .step h ⟨0,by decide⟩
      exact ⟨.step k ⟨0,by decide⟩,valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
    | head g _ ih => exact ⟨.step ih.1 g,six_step ih.2 g⟩
  rintro ⟨H,B,S,f,F,_,_,_,_,path,eq⟩
  have len : B.length=1 := by simpa using (congrArg List.length eq).symm
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp len
  have e : donor7=mapRow f t := List.singleton_inj.mp eq
  have hi : 3≤hd t := by
    by_contra! sm
    have a := congrArg hd e
    rw [F.head,F.fix _ (by omega)] at a
    change 3=hd t at a
    omega
  obtain ⟨h,s⟩ := under _ path
  have w : 6=t.1.length := by
    simpa only [donor7,mapRow,List.length_map,List.length_cons,List.length_nil] using congrArg (fun r : R=>r.1.length) e
  rw [(floor_high_last h s hi).2] at w
  contradiction

theorem split_example :
    Ranked splitW ∧
    Six (splitW++[nodeRow 7 8]) ∧ Six (splitW++[([6,7,8,9],1)]) ∧
    rawStep (splitW++[nodeRow 7 8]) 0=some (splitW++[([3,4,5,6,8,9],3)]) ∧
    rawStep (splitW++[([6,7,8,9],1)]) 0=some (splitW++[([3,4,5,7,8,9],3)]) ∧
    ¬Piece beforeDonor 5 [nodeRow 0 6,donor7] ∧ ¬Piece beforeDonor 6 [donor7] := by
  refine ⟨?_,⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩,
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩,
    by decide,by decide,fun h=>no_donor_piece 6 (h.drop 1 (by decide)),no_donor_piece 6⟩
  exact three_jump (Z:=beforeDonor) (r:=donor7) (c:=4) (d:=5) (p:=6) (n:=7) rfl
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
    (colored_ranked (by decide)) (by unfold ClearAt OnRows;decide) (by unfold WideAt;decide)

#print axioms no_donor_piece
#print axioms split_example
end LogicUnity.Lanes.AstraA8.Transform

