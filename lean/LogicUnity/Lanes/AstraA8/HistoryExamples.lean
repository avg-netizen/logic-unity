import LogicUnity.Lanes.AstraA8.HistoryBuild
import LogicUnity.Lanes.AstraA8.WideCases
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

def H₃ := base++[nodeRow 0 3]
def piece := [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6]
def W₆ := H₃++piece
def call : R := ([3,4,5,6,7,8],3)
def X₇ := H₃++(piece++[call])

local macro "checkSix" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩)

theorem three : Built [3] H₃ := by
  exact Built.line .start (by checkSix) (by unfold Clear;decide) (by decide)

theorem six : Built [6,5,4,3] W₆ := by
  have a := Built.line (q:=nodeRow 3 4) three (by checkSix)
    (by unfold Clear;decide) (by decide)
  have b := Built.line (q:=nodeRow 4 5) a (by checkSix)
    (by unfold Clear;decide) (by decide)
  exact Built.line (q:=nodeRow 5 6) b (by checkSix) (by unfold Clear;decide) (by decide)

theorem ready : Ready [6,5,4,3] W₆ call :=
  ⟨valid_iff_syntax.mpr (by decide),by decide,
    fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide),
    by unfold Simple;decide,by decide⟩

theorem seven : Built [4,3] X₇ ∧ ¬Colored X₇ :=
  ⟨Built.packet three six ready (by checkSix) (by unfold Simple;decide)
    (by unfold Tight OnRows;decide),by decide⟩

theorem unsaved :
    Real [4,3] W₆ ∧ Saved [4,3] call ∧ Horizon [4,3] call ∧ Missing [4,3] W₆ call ∧
    Raw.case (W₆++[call])=.M ∧ ¬Real [6,4,3] W₆ ∧ Real [6,5,4,3] W₆ ∧ Ranked (W₆++[call]) := by
  refine ⟨reclaim three.real.1 six.real.2 six.rank (by unfold Simple;decide)
      (by unfold Tight OnRows;decide) (by decide),by unfold Saved;decide,by unfold Horizon;decide,
    by unfold Missing;decide,by decide,?_,six.real.1,six.terminal ready⟩
  intro h
  have b := (pushed.mp h).2.2.2.2.1
  exact (by unfold Clear;decide : ¬Clear [4,3] 6 (W₆.drop (6-1))) b

def W₁₆ := X₇++[nodeRow 0 8,nodeRow 0 9,nodeRow 3 10,nodeRow 4 11,nodeRow 8 12,
  nodeRow 9 13,nodeRow 0 14,nodeRow 0 15,nodeRow 0 16]
def names₁₆ := [16,15,14,13,12,11,10,9,8,4,3]
def ten : R := ([3,4,8,9,10,14,15,16,17,18],4)

set_option maxHeartbeats 1500000 in
theorem sixteen : Built names₁₆ W₁₆ := by
  have u := seven.1
  have u := Built.line (q:=nodeRow 0 8) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 0 9) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 3 10) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 4 11) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 8 12) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 9 13) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 0 14) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 0 15) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  have u := Built.line (q:=nodeRow 0 16) u (by checkSix)
    (by unfold Clear;decide) (by decide)
  exact u

set_option maxHeartbeats 1500000 in
theorem four_moves :
    ¬Colored W₁₆ ∧ Raw.case (W₁₆++[ten])=.M ∧ Ranked (W₁₆++[ten]) ∧
    M (W₁₆++[ten])=some (W₁₆++[nodeRow 10 17,nodeRow 14 18,nodeRow 15 19,nodeRow 16 20]) ∧
    Built names₁₆ (W₁₆++[nodeRow 10 17,nodeRow 14 18,nodeRow 15 19,nodeRow 16 20]) := by
  have a : Ready names₁₆ W₁₆ ten :=
    ⟨valid_iff_syntax.mpr (by decide),by decide,
      fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide),
      by unfold Simple;decide,by decide⟩
  refine ⟨by decide,by decide,sixteen.terminal a,by decide,?_⟩
  have e : (spanRows W₁₆ ten).map (mapRow (act ten)) =
      [nodeRow 10 17,nodeRow 14 18,nodeRow 15 19,nodeRow 16 20] := by decide
  rw [←e];exact sixteen.copy a

#print axioms three
#print axioms six
#print axioms ready
#print axioms seven
#print axioms unsaved
#print axioms sixteen
#print axioms four_moves
end LogicUnity.Lanes.AstraA8.Transform.History
