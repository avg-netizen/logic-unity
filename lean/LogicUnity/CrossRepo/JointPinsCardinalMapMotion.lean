import LogicUnity.CrossRepo.JointPinsCardinalMapSuccessor

/-!
# The induced action on block indices at any AnySlot.first moved seed
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource




namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

open AnySlot
local notation "O" => AnySlot.zero M

structure Motion (n : ℕ) (q : ℕ → ℕ) : Prop where
  mono : StrictMono q
  fixed : ∀ i < n, q i = i
  moves : n < q n

namespace Motion
variable (v : Motion n q)
local notation "Q" => shift M q v.mono

include v in
theorem rising : StrictMono (fun j => q^[j] n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact (v.mono.iterate j) v.moves

noncomputable def act (x : I) := start (q n) (Q x)

theorem strict : StrictMono (v.act (M:=M)) :=
  fun _ _ l => start_mono _ (shift_strictMono M _ v.mono l)

theorem iter (x : I) (j : ℕ) :
    v.act^[j+1] x = start (q^[j+1] n) (Q^[j+1] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,act,shift_start]
    have l : q n < q (q^[j+1] n) := v.mono (v.rising (Nat.zero_lt_succ _))
    rw [absorb l,Function.iterate_succ_apply' q (j+1),Function.iterate_succ_apply' Q (j+1)]

theorem large (m : O < x) (j : ℕ) : σ (q^[j+1] n) ≤ v.act^[j+1] x := by
  rw [v.iter]
  have a : O < Q^[j+1] x := m.trans_le ((shift_strictMono M _ v.mono).iterate _).le_apply
  refine le_of_not_gt fun h => ?_
  exact (AnySlot.step a h O).not_ge (within _ _).le_apply

theorem all (m : O < x) : x < v.act x := by
  refine lt_of_le_of_ne v.strict.le_apply fun e => ?_
  obtain ⟨j,k⟩ := RealizePair.seed_cofinal M x
  have a := v.large m j
  rw [Function.iterate_fixed e.symm] at a
  exact k.not_ge (((seed_strictMono M).monotone
    ((Nat.le_succ _).trans (v.rising.id_le _))).trans a)

theorem high (h : Next x y) : High v.act y := by
  have a (i : ℕ) : Next (Q^[i] x) (Q^[i] y) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' Q _ y]
      exact next_shift v.mono ih
  intro i
  rw [v.iter]
  exact (a _).wide ((Nat.zero_lt_succ i).trans_le (v.rising.id_le _))

theorem recover (x : I) :
    Q x = combine n (v.act (AnySlot.first n x)) (AnySlot.last n x) := by
  have u := nest v.moves (below M (q n)) (AnySlot.small n x) (Q (AnySlot.first n x))
  have k (a : I) : a < σ n → combine n O a = a := by
    apply WellFounded.induction wellFounded_lt a
    intro t ih l
    refine le_antisymm (le_of_not_gt fun u => ?_) (within _ _).le_apply
    have d := AnySlot.recover n t
    rcases (least (AnySlot.first n t)).eq_or_lt with e|e
    · rw [←e] at d
      have b := (within _ _).lt_iff_lt.mp (d.trans_lt u)
      exact b.ne ((ih _ b (AnySlot.small _ _)).symm.trans d)
    exact u.asymm ((AnySlot.step e l _).trans_eq d)
  rw [k _ (AnySlot.small n x)] at u
  refine Eq.trans ?_ u.symm
  have d := shift_combine v.mono n (AnySlot.first n x) (AnySlot.last n x)
  rw [AnySlot.recover,shift_fix_lt_seed _ _ _ n v.fixed (AnySlot.small _ _)] at d
  exact d

end Motion

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.rising
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.iter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.Motion.recover
