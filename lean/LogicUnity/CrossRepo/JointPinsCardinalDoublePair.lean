import LogicUnity.CrossRepo.JointPinsCardinalDoubleCurve

/-!
# Placing two active coordinates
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

namespace Double
open Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

def pick (i j : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => j+k

theorem inc_pair (l : i < j) : StrictMono (pick i j) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|k)
  · exact l
  exact Nat.add_lt_add_left (Nat.lt_succ_self k) _

noncomputable def pair (l : i < j) (t : I) := shift M _ (inc_pair l) t

theorem move_pair (l : i < j) (w : StrictMono p) (a : t < s 2) :
    shift M _ w (pair l t) = pair (w l) t := by
  rw [pair,pair,←shift_comp]
  refine (slot_agree _ _ _).mpr ?_
  intro n h
  have e := (slots_below _ _).mp a n h
  interval_cases n <;> rfl

theorem line_pair (l : i < j) (z : I) : pair l (up M z) = line j z := by
  rw [pair,up,←shift_comp]
  exact (slot_agree _ _ _).mpr (fun n _ => rfl)

theorem Cap.holds (v : Cap z t) (l : i < j) : Band j (pair l t) :=
  v.input.shift (inc_pair l)

theorem Cap.over (v : Cap z t) (l : i < j) (a : x < z) : line j x < pair l t := by
  rw [←line_pair l]
  exact shift_strictMono _ _ _ (v.below _ a)

theorem Gap.above (v : Gap z t) (l : i < j) : pair l t < line j z := by
  rw [←line_pair l]
  exact shift_strictMono _ _ _ v.lt

theorem constant (a : x < s 0) : ∃ d, konst M d = x := by
  obtain ⟨F,rfl⟩ := exists_arity_le_of_lt_seed M a
  refine ⟨F Fin.elim0,congrArg (cls M 0) (funext fun w => ?_)⟩
  exact congrArg F (Subsingleton.elim _ _)

theorem base (z : I) (a : Ω) (i : ℕ) :
    run z i (konst M a) = line i (unaryAt M 0 (graph z a)) := by
  rw [line_unary]
  apply (eq_iff_ae _ _).mpr
  refine ((read z i (konst M a)).inter ((val_konst a).inter (unary_value M i (graph z a)))).mono ?_
  rintro w ⟨u,h,l⟩
  exact (Eq.trans u (congrArg (fun b => graph z b (w i)) h)).trans (Eq.symm l)

theorem Gap.low (v : Gap z t) (b : x < s 0) : run z 1 x < t := by
  obtain ⟨a,rfl⟩ := constant b
  rw [base]
  have e (u : I) : line 1 u = up M u :=
    (slot_agree (inc 1) succ_strict u).mpr (fun _ _ => by simp [Nat.add_comm])
  rw [e]
  exact v.below _ (v.graph.2.1 a)

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.inc_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.move_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.line_pair
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Cap.holds
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Cap.over
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.low
