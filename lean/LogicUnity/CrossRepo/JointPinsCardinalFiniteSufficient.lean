import LogicUnity.CrossRepo.JointPinsCardinalFinitePlan

/-!
# Realizing every omission in a finite initial segment

Only the adjacent inequalities within the segment are needed. All
measure and order parameters are otherwise arbitrary.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

namespace Plan
variable (v : Plan z r g)
include v

theorem skip (h : Ordered t k) (d : i ≤ r) (l : i ≤ k) (n : ℕ) :
    g (t (k+1)) (prior t (k+1),step z i n) =
      g ((t ∘ skipAt i) k) (prior (t ∘ skipAt i) k,n) := by
  have e := v.fresh_eq (a:=t (k+1)) (h.omitted l) ((h.where_inserted l).trans_le d) n
  rw [h.where_inserted l,←prior_early l] at e
  rw [show (t ∘ skipAt i) k = t (k+1) by rw [Function.comp_apply,skipAt,if_neg l.not_gt]]
  exact e

theorem above (t : ℕ → Ω) (i : ℕ) : t (lev i) ≤ Full.Limit.read z g t i := by
  unfold Full.Limit.read
  split
  · exact le_rfl
  exact (v.high _ _).le

variable (b₀ : Blocks (kappa D z))
include b₀

theorem read_lt (l : i < j) (h : Full.Limit.Good g t (lev j)) : Full.Limit.read z g t i < Full.Limit.read z g t j := by
  rcases (level_mono b₀ l.le).eq_or_lt with e|e
  · have a := (b₀.interval i).1
    rw [e] at a
    have u := a.trans_lt l
    rw [Full.Limit.read,Full.Limit.read,e,if_neg u.ne']
    split
    · exact v.high _ _
    exact v.inc (h.1.below le_rfl) l
  exact (Full.Limit.before b₀ h e).trans_le (above v t j)

theorem read_step (d₀ : i ≤ r) (n : ℕ) (h : Ordered t (lev n)) :
    Full.Limit.read z g t (step z i n) = Full.Limit.read z g (t ∘ skipAt i) n := by
  rcases lt_or_ge (lev n) i with l|l
  · rw [before_step b₀ l]
    exact read_congr (fun j b => by rw [Function.comp_apply,skipAt,if_pos (by omega)])
  have d : step z i n = ax (lev n+1) ↔ n = ax (lev n) := by
    have m := (increasing z i).injective.eq_iff (a:=n) (b:=ax (lev n))
    rwa [base,skipAt,if_neg l.not_gt] at m
  rw [Full.Limit.read,level_step b₀ l,Full.Limit.read]
  by_cases a : n = ax (lev n)
  · rw [if_pos (d.mpr a),if_pos a,Function.comp_apply,skipAt,if_neg l.not_gt]
  rw [if_neg (mt d.mp a),if_neg a]
  exact v.skip h d₀ l _

theorem realizes (M : NormalMeasure Ω) : Tracks (Set.Iic r) D z (label M z g) := by
  constructor
  · intro i j l
    apply (lt_iff_ae _ _).mpr
    apply ((eval_label M z g i).inter ((eval_label M z g j).inter (good_ae M g (lev j)))).mono
    rintro t ⟨a,b,h⟩
    exact (show val (label M z g i) t = _ from a).trans_lt
      ((read_lt v b₀ l h).trans_eq b.symm)
  · intro i
    apply (eq_iff_ae _ _).mpr
    apply ((eval_label M z g (ax i)).inter (val_seed i)).mono
    rintro t ⟨a,b⟩
    exact a.trans ((read_base b₀ g t i).trans b.symm)
  intro i d₀ n
  change label M z g (step z i n) = shift M _ (skipAt_mono i) (label M z g n)
  apply (eq_iff_ae _ _).mpr
  apply ((eval_label M z g (step z i n)).inter ((good_ae M g (lev n)).inter
    ((ae_comp (skipAt_mono i) (eval_label M z g n)).inter
      (val_shift (skipAt_mono i) (label M z g n))))).mono
  rintro t ⟨a,h,b,c⟩
  exact a.trans ((read_step v b₀ d₀ n h.1).trans (b.symm.trans c.symm))

end Plan

variable (M) in
theorem sufficient (b : Blocks (kappa D z)) (v : Decreasing z r) :
    ∃ e : ℕ → I, Tracks (Set.Iic r) D z e := by
  obtain ⟨g,u⟩ := plan M v
  exact ⟨_,u.realizes b M⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Plan.skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Plan.read_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Plan.realizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.sufficient
