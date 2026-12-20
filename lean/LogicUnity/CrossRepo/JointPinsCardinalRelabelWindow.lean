import LogicUnity.CrossRepo.JointPinsCardinalRelabelInitial

/-!
# Finite windows and upper rays of available omissions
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
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

theorem route_tail (h : ∀ p ∈ l, p ≤ n) : Reindex.Tail (route l) n := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons p l u =>
    intro i b
    have d := h p List.mem_cons_self
    have y := u fun q w => h q (List.mem_cons_of_mem _ w)
    have k := (d.trans b).trans ((strict l).id_le _)
    simp only [route,Function.comp_apply,y i b,skipAt,
      if_neg (not_lt.mpr k),if_neg (not_lt.mpr (k.trans (Nat.le_succ _)))]

theorem route_low (h : ∀ p ∈ l, n ≤ p) : ∀ i < n, route l i = i := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons p l u =>
    intro i b
    rw [route,Function.comp_apply,u (fun q w => h q (List.mem_cons_of_mem _ w)) i b,skipAt,
      if_pos (b.trans_le (h p List.mem_cons_self))]

theorem window (h : StrictMono f) :
    Generated (Set.Icc i n) f ↔ (∀ j < i, f j = j) ∧ Reindex.Tail f n := by
  constructor
  · intro d
    constructor
    · intro j m
      obtain ⟨l,r,e⟩ := d i
      rw [← e _ m]
      exact route_low (fun p t => (r p t).1) _ m
    intro j m
    obtain ⟨l,r,e⟩ := d (j+2)
    rw [←e _ (Nat.lt_succ_self _),←e j (by omega)]
    exact route_tail (fun p t => (r p t).2) j m
  rintro ⟨a,b⟩ k
  obtain ⟨l,r,e⟩ := initial_word h b
  have u := Reindex.low (l:=l) (n:=i) (e ▸ a)
  exact ⟨l,fun p t => ⟨u p t,r p t⟩,fun j _ => congrFun e j⟩

theorem upper (h : StrictMono f) :
    Generated (Set.Ici i) f ↔ ∀ j < i, f j = j := by
  constructor
  · intro d j m
    obtain ⟨l,r,e⟩ := d i
    exact (e j m).symm.trans (route_low r j m)
  intro a k
  have e : ∀ j < i, route (word h (max i k)) j = j := fun j m =>
    (match_word h (m.le.trans (le_max_left _ _))).trans (a j m)
  exact ⟨_,Reindex.low e,fun j m => match_word h (m.le.trans (le_max_right _ _))⟩

theorem lower_window (h : StrictMono f) : Generated (Set.Iic n) f ↔ Reindex.Tail f n := by
  rw [show Set.Iic n = Set.Icc 0 n by ext; simp,window h]
  simp

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.route_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.route_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.window
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.lower_window
