import LogicUnity.CrossRepo.JointPinsFullLimitBands

/-!
# Sufficiency of well-founded comparison for the original shifts

The address at each orbit point is the actual seed. Beyond it the
finite support assignment obeys every omission at once.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}
variable {t t' : ℕ → Ω} {k j : ℕ} {g : Ω → State Ω → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)


variable (b₀ : Blocks (kappa D z)) (v : Layout z g)
include b₀

theorem level_step (l : i ≤ lev n) : lev (step z i n) = lev n + 1 := by
  obtain ⟨m,u⟩ := b₀.interval n
  have a := (increasing z i).monotone m
  have b := increasing z i u
  rw [base,skipAt,if_neg l.not_gt] at a
  rw [base,skipAt,if_neg (by omega)] at b
  exact b₀.floor_eq a b

theorem before_step (l : lev n < i) : step z i n = n :=
  fixed z ((b₀.interval n).2.trans_le (b₀.mono.monotone l))

include v

theorem read_step (i n : ℕ) (h : Ordered t (lev n)) :
    read z g t (step z i n) = read z g (t ∘ skipAt i) n := by
  rcases lt_or_ge (lev n) i with l|l
  · rw [before_step b₀ l]
    exact read_congr (fun j b => by rw [Function.comp_apply,skipAt,if_pos (by omega)])
  have d : step z i n = ax (lev n+1) ↔ n = ax (lev n) := by
    have m := (increasing z i).injective.eq_iff (a:=n) (b:=ax (lev n))
    rwa [base,skipAt,if_neg l.not_gt] at m
  rw [read,level_step b₀ l,read]
  by_cases a : n = ax (lev n)
  · rw [if_pos (d.mpr a),if_pos a,Function.comp_apply,skipAt,if_neg l.not_gt]
  rw [if_neg (mt d.mp a),if_neg a]
  exact h.skip v l _

omit b₀ v in
noncomputable def label (M : NormalMeasure Ω) (j : D.A) (g : Ω → State Ω → Ω) (n : ℕ) :=
  ofFn M (Blocks.floor (kappa D j) n+1) (nonempty_of_normalMeasure M).some
    (fun t => read j g t n)

omit b₀ v in
theorem eval_label (M : NormalMeasure Ω) (j : D.A) (g : Ω → State Ω → Ω) (n : ℕ) :
    AE M {t | val (label M j g n) t = read j g t n} :=
  val_ofFn _ (fun _ _ h => read_congr h)

theorem realizes (M : NormalMeasure Ω) : Tracks Set.univ D z (label M z g) := by
  constructor
  · intro i j l
    apply (lt_iff_ae _ _).mpr
    apply ((eval_label M z g i).inter ((eval_label M z g j).inter (good_ae M g (lev j)))).mono
    rintro t ⟨a,b,h⟩
    exact (show val (label M z g i) t = _ from a).trans_lt
      ((read_lt b₀ v l h).trans_eq b.symm)
  · intro i
    apply (eq_iff_ae _ _).mpr
    apply ((eval_label M z g (ax i)).inter (val_seed i)).mono
    rintro t ⟨a,b⟩
    exact a.trans ((read_base b₀ g t i).trans b.symm)
  intro i _ n
  change label M z g (step z i n) = shift M _ (skipAt_mono i) (label M z g n)
  apply (eq_iff_ae _ _).mpr
  apply ((eval_label M z g (step z i n)).inter ((good_ae M g (lev n)).inter
    ((ae_comp (skipAt_mono i) (eval_label M z g n)).inter
      (val_shift (skipAt_mono i) (label M z g n))))).mono
  rintro t ⟨a,h,b,c⟩
  exact a.trans ((read_step b₀ v i n h.1).trans (b.symm.trans c.symm))

omit v in
theorem sufficient (M : NormalMeasure Ω) (w : WellFounded (Less (X:=Ω) z)) :
    ∃ e : ℕ → IterUlt M, Tracks Set.univ D z e := by
  obtain ⟨g,u⟩ := layout M w
  exact ⟨_,realizes b₀ u M⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.level_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.eval_label
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.realizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.sufficient
