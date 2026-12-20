import LogicUnity.CrossRepo.JointPinsCardinalDoubleLabel

/-!
# Reading the comparison record at the original slots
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
variable {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))



open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}
variable {a b d t : IterUlt M} {k m : ℕ}
open Full.Thin (trim)
variable {B : Columns.Tails Ω}

namespace Label
variable {A C : Label M ℕ}

noncomputable def source (A : Label M ℕ) :=
  if h : A.low < A.high then pair h A.raw else line A.high A.cap

theorem bound (A : Label M ℕ) : Band A.high A.source := by
  rw [source]
  split
  · exact A.test.holds _
  exact A.test.band.line _

theorem above (A : Label M ℕ) : A.source ≤ line A.high A.cap := by
  rw [source]
  split
  · rename_i k
    exact ((gap k).above k).le
  exact le_rfl

theorem lower (A : Label M ℕ) (h : x < A.cap) : line A.high x < A.source := by
  rw [source]
  split
  · exact A.test.over _ h
  exact strict _ h

theorem pair_lt (v : Gap z x) (w : Gap y t) (l : i < k) (d : j < m)
    (h : k = m) (q : z = y) (p : i < j ∨ i = j ∧ x < t) : pair l x < pair d t := by
  subst m y
  rcases p with b|⟨rfl,b⟩
  · exact v.before w l d b
  exact shift_strictMono _ _ _ b

theorem lt_source (v : Before A C) : A.source < C.source := by
  rcases v with u|⟨h,l|⟨d,m⟩⟩
  · exact A.bound.earlier C.bound u
  · exact A.above.trans_lt (by rw [h]; exact C.lower l)
  have a : A.low < A.high := by
    rcases m with l|⟨e,u⟩
    · exact (l.trans_le C.le).trans_eq h.symm
    refine A.le.lt_of_ne fun p => ?_
    have w : A.raw = up M C.cap := (A.eq.mp p).trans (congrArg _ d)
    exact u.not_ge (C.test.le.trans_eq w.symm)
  rw [source,dif_pos a,source]
  split
  · rename_i b
    exact pair_lt (gap a) (gap b) a b h d m
  exact ((gap a).above a).trans_eq (by rw [h,d])

theorem before_of_lt (v : A.source < C.source) : Before A C := by
  rcases trichotomy A C with l|e|r
  · exact l
  · exact (v.ne (congrArg source e)).elim
  exact (v.asymm (lt_source r)).elim

theorem source_inj : Function.Injective (source (M:=M)) := by
  intro A C h
  rcases trichotomy A C with l|e|r
  · exact (h.not_lt (lt_source l)).elim
  · exact e
  exact (h.not_gt (lt_source r)).elim

theorem shift_source (A : Label M ℕ) (w : StrictMono p) :
    shift M _ w A.source = (A.map w).source := by
  simp only [source,map,w.lt_iff_lt]
  split
  · exact move_pair _ _ A.test.input.2
  exact reindex A.test.band _ w

theorem single_source (i : ℕ) (h : Band 0 x) : (single i h).source = line i x := dif_neg (lt_irrefl _)

end Label
end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.source
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.pair_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.lt_source
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.before_of_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.source_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.shift_source
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Label.single_source
