import LogicUnity.CrossRepo.RoadCrossRootOpsCone
import LogicUnity.CrossRepo.RoadCrossRootWqoWwri
/-! Sixth audit: against which classes are the ranks of the wider class new? Not against `OrdK`: all of them are below the height. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
namespace Wide
theorem core_height : coreBound < height εF := (height_least epsilon_jump).1.1
theorem eps_height' {x : O} (h : x < height εF) : ε_ x < height εF :=
  (epsilon_jump.normal.strictMono h).trans_eq (height_fixes epsilon_jump 0)
theorem point_height {i : ℕ} {p q c : O} (hp : p < height εF) (hq : q < height εF) (hc : c < height εF) :
    sectionAfter (stage εF i) p q c < height εF := by
  have j := support epsilon_jump i
  have a := (large_mem j.normal j.eps).mp (height_mem epsilon_jump i)
  have pos : 0 < height εF := zero_le.trans_lt hp
  have r := (diag_eq_self_iff p j.normal (j.eps.pos 0) pos).mp (a.2 p hp)
  have f := (sec_fix p j.normal (j.eps.pos 0) hq r).1
  exact ((section_normal j.normal j.eps p q).strictMono hc).trans_eq (sectionAfter_eq_self_of_sec_fix j.normal j.eps hp f)
mutual
/-- **Every term has a value below the height**, normal or not. -/
theorem At.low : ∀ a : At, a.val < height εF
  | .sd => by rw [At.val]; exact core_height
  | .ix c => by rw [At.val]; exact eps_height' (Tm.low c)
  | .mv i p q c => by rw [At.val]; exact point_height (At.low p) (At.low q) (Tm.low c)
theorem Tm.low : ∀ t : Tm, t.val < height εF
  | .z => by rw [Tm.val]; exact zero_le.trans_lt core_height
  | .pw e r => by
    rw [Tm.val]; refine height_add ?_ (Tm.low r)
    rw [← height_pow]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Tm.low e)
  | .at a r => by rw [Tm.val]; exact height_add (At.low a) (Tm.low r)
end
/-- **Every rank of the wider class is a rank of `OrdK`.** -/
theorem wide_ordK {B : Bl} {x : O} (h : B.ex.isSome = true) (r : HasRankRaw (stem ++ B.rows) x) : ∃ P, OrdK P ∧ HasRankRaw P x := by
  obtain ⟨t,_,_,rfl⟩ := wide_blocks.mp ⟨B,h,r⟩
  refine ordK_ranks.mpr ?_
  rw [← height_pow]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr t.low
#print axioms wide_ordK
end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
