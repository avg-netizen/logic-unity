import LogicUnity.CrossRepo.JointPinsCardinalPairLaws

/-!
# The two original shifts satisfy the comparison laws

One use of a slice exhibits the range of the first shift as an
order separator exactly when the open comparison holds. Invariance
of that comparison under the second shift follows as well.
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

noncomputable def actual (M : NormalMeasure Ω) : Moves (IterUlt M) :=
  ⟨up M,kShift M,up_strict,(skip_mover M).mono⟩

variable {x y z a b d : IterUlt M} {n i j m : ℕ}
local notation "R" => actual M
local notation "J₀" => up M
local notation "K₀" => kShift M

variable (M) in
theorem range_still (x : I) :
    (R).Still (J₀ x) := k_up_first_square M x

theorem coincide (h : J₀ x = K₀ y) : (R).Still x ∧ x = y := by
  have q := slice_up x
  rw [h] at q
  obtain ⟨a,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem q (slice_k y))
  have e : x = J₀ (slice y a) := (Eq.symm u).trans v
  have p : (R).Still x := e.symm ▸ range_still M (slice y a)
  exact ⟨p,(R).km.injective (Eq.trans p h)⟩

theorem ceiling (h : J₀ x ≤ K₀ y) : ∃ t, x ≤ J₀ t ∧ J₀ t ≤ y := by
  rcases h.eq_or_lt with e|l
  · have q := slice_up x
    rw [e] at q
    obtain ⟨a,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem q (slice_k y))
    have w : x = J₀ (slice y a) := (Eq.symm u).trans v
    exact ⟨_,w.le,(w.symm.trans (coincide e).2).le⟩
  obtain ⟨a,⟨u,v⟩,w⟩ := M.U.nonempty_of_mem
    (M.U.inter_mem (M.U.inter_mem (up_lt.mp l) (slice_k y)) (returning y))
  exact ⟨slice y a,(lt_of_lt_of_eq u v).le,w⟩

theorem through : (R).Before x y ↔ ∃ t, x < J₀ t ∧ J₀ t ≤ y := by
  constructor
  · intro h
    obtain ⟨a,⟨u,v⟩,w⟩ := M.U.nonempty_of_mem
      (M.U.inter_mem (M.U.inter_mem (up_lt.mp h) (slice_k y)) (returning y))
    exact ⟨slice y a,lt_of_lt_of_eq u v,w⟩
  rintro ⟨t,l,u⟩
  exact (up_strict l).trans_le ((k_up_first_square M t).symm.le.trans ((R).km.monotone u))

variable (M) in
theorem laws : Laws (actual M) := by
  refine ⟨?_,fun h => (coincide h).2,?_,range_still M,?_,?_⟩
  · intro x
    apply le_of_not_gt
    intro h
    obtain ⟨t,l,u⟩ := through.mp (show (R).Before x x from h)
    exact l.not_ge u
  · intro x y z h
    obtain ⟨t,l,u⟩ := through.mp h
    rcases le_or_gt (J₀ t) y with b|b
    · exact .inl (through.mpr ⟨_,l,b⟩)
    exact .inr (through.mpr ⟨_,b,u⟩)
  · intro x
    constructor
    · intro h
      have e : J₀ (K₀ x) = K₀ (K₀ x) := Eq.symm h
      -- If K x is still then it is in the range of J.
      have g := slice_up (K₀ x)
      rw [e] at g
      obtain ⟨b,r,t⟩ := M.U.nonempty_of_mem (M.U.inter_mem g (slice_k (K₀ x)))
      have c : J₀ (slice (K₀ x) b) = K₀ x := (Eq.symm t).trans r
      exact (coincide c).2 ▸ (coincide c).1
    intro h
    change (R).Still (K₀ x)
    rw [show K₀ x = J₀ x from h]
    exact range_still M x
  intro x y
  constructor
  · intro h
    obtain ⟨t,l,u⟩ := through.mp h
    obtain ⟨w,b,d⟩ := ceiling u
    refine through.mpr ⟨w,lt_of_not_ge fun r => l.not_ge ?_,d⟩
    exact (up_strict.monotone b).trans ((k_up_first_square M w).symm.le.trans
      ((R).km.monotone r))
  intro h
  obtain ⟨t,l,u⟩ := through.mp h
  refine through.mpr ⟨J₀ t,?_,?_⟩
  · exact lt_of_lt_of_eq ((R).km l) (k_up_first_square M t)
  exact (k_up_first_square M t).symm.le.trans ((R).km.monotone u)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.coincide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.through
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.laws
