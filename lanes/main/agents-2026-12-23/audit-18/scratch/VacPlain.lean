import LogicUnity.CrossRepo.RoadCrossRootPlainMainProof
import LogicUnity.CrossRepo.RoadCrossRootOpsReach
/-! Audit 18: the cuts of `mk` in the plain definitions, against the wording of B.4. Not a library module. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain
def o : Word := .one .eps
def a : Word := .cap .eps (.cat o o)
def b : Word := .mk .eps a [.under] 0
/-- The cut of `a`, once used by `mk`: data (0,0), then (0,1). -/
example : a.cutData [.under] = some (0,0) ∧ b.cutData [.again] = some (0,1) := by simp [a,b,o,Word.cutData,Word.newStarts]
/-- The way may pass THROUGH an `mk` if only closing rows to the start of the same word and left parts are above it. -/
example : (Word.cap .eps b).cutData [.under,.again] = some (0,1) ∧ (Word.cat b o).cutData [.left,.again] = some (0,1) := by
  simp [a,b,o,Word.cutData,Word.newStarts]
/-- It may not if the word of the `mk` stands to the right in a closed `cat`: here the outermost closing row points to the start of the word, the
way passes only `cap`, `cat` and the `mk` that used the cut, and the cut cannot be used again. -/
example : (Word.cap .eps (.cat o b)).cutData [.under,.right,.again] = none := by simp [a,b,o,Word.cutData,Word.newStarts]
/-- Without the `mk` the same cut can be used, with one more start. -/
example : (Word.cap .eps (.cat o a)).cutData [.under,.right,.under] = some (1,0) := by simp [a,o,Word.cutData,Word.newStarts]
open PlainMain LogicUnity.TrackA
/-- Names are not trivial: 0 has one, H has none. -/
example : (∃ i, IsName i 0) ∧ ∃ x : Ordinal.{0}, ¬ ∃ i, IsName i x := ⟨(namesAll 0).mpr (bot_le.trans_lt ((namesAll _).mp ⟨(0,[]),T 0,rfl,(T_rank 0).mpr rfl⟩)),H,fun h => ((namesAll H).mp h).false⟩
/-- "No" of the test for `OrdA` occurs at a ranked tape too. -/
example : ∃ P x, Valid P ∧ PlainRank P x ∧ x < H ∧ ¬ OrdA P := by
  have h := Calc.Gen.Count.farQ_spec
  have v := valid_iff.mpr h.1
  refine ⟨_,_,v,(plainRank_iff v).mpr h.2.1,?_,by rw [ordA_eq]; exact h.2.2.1⟩
  rw [H_eq]
  obtain ⟨y,s,l⟩ := Calc.Gen.Count.farQ_far.low
  exact Raw.hasRankRaw_unique s h.2.1 ▸ l
end LogicUnity.CrossRepo.RoadCrossRoot.Plain
