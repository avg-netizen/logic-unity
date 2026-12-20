import LogicUnity.CrossRepo.JointPinsCardinalDoubleLower

/-!
# Uniform upper parameters

One unary term at the earlier slot suffices to give an upper
comparison with the common curve for a given binary term.
The same bound works at every ordered pair of slots.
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

theorem sliced (z : I) (f : Ω → Ω) :
    {a | slice (run z 1 (unaryAt M 0 f)) a = unaryAt M 0 (graph z (f a))} ∈ M.U := by
  let x := unaryAt M 0 f
  refine Filter.mem_of_superset
    (uncons ((read z 1 x).inter (unary_value M 0 f))) fun a h => ?_
  apply (eq_iff_ae _ _).mpr
  refine ((h.inter (val_slice (run z 1 x) a)).inter (unary_value M 0 (graph z (f a)))).mono ?_
  rintro w ⟨⟨⟨u,m⟩,v⟩,d⟩
  exact (Eq.trans v (Eq.trans u (congrArg (fun c => graph z c (w 0)) m))).trans (Eq.symm d)

theorem Gap.bound (v : Gap z t) : ∃ y, Band 0 y ∧ t < run z 1 y := by
  have h (a : Ω) : ∃ b, slice t a < z →
      slice t a < unaryAt M 0 (Double.graph z b) := by
    by_cases k : slice t a < z
    · obtain ⟨b,m⟩ := v.graph.2.2 _ k
      exact ⟨b,fun _ => m⟩
    exact ⟨a,fun r => (k r).elim⟩
  choose f w using h
  let g (x) := max x (f x)
  refine ⟨unaryAt M 0 g,⟨?_,unaryAt_lt_nextSeed _ _ _⟩,slice_lt_iff.mpr ?_⟩
  · by_contra! l
    obtain ⟨u,⟨m,r⟩,e⟩ := ((((lt_iff_ae _ _).mp l).inter (unary_value M 0 g)).inter
      (val_seed 0)).nonempty
    exact (((Eq.symm r).trans_lt m).trans_eq e).not_ge (le_max_left _ _)
  refine Filter.mem_of_superset (M.U.inter_mem (lt_up.mp v.lt) (sliced z g)) ?_
  rintro a ⟨m,l⟩
  exact ((w _ m).trans_le (v.graph.1.monotone (le_max_right _ _))).trans_eq (Eq.symm l)

theorem Gap.upper (_v : Gap z t) (l : i < j) (m : Band 0 y) (h : t < run z 1 y) :
    pair l t < run z j (line i y) := by
  have w := shift_strictMono M _ (inc_pair l) h
  rw [Double.natural] at w
  have d : shift M _ (inc_pair l) y = line i y :=
    (slot_agree _ _ _).mpr fun n k => by
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ ((slots_below _ _).mp m.2 n k))
      rfl
  rw [d] at w
  exact w

theorem Gap.before (v : Gap z t) (u : Gap z x) (l : i < k) (m : j < k) (h : i < j) :
    pair l t < pair m x := by
  obtain ⟨y,a,b⟩ := v.bound
  exact (v.upper l a b).trans (u.lower m
    ((a.line i).2.trans_le ((seed_strictMono M).monotone h)))

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.sliced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.before
