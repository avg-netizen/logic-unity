import LogicUnity.CrossRepo.JointPinsCardinalDoublePair

/-!
# All lower parameters at once

The upper section of a binary cut dominates the common curve
at every point below its earlier label. Quantifying over this
whole interval ensures the comparison survives reindexing.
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

theorem le_values (m : x ≤ y) : AE M {u | val x u ≤ val y u} := by
  rcases m.eq_or_lt with l|l
  · exact ((eq_iff_ae _ _).mp l).mono fun _ e => le_of_eq e
  exact ((lt_iff_ae _ _).mp l).mono fun _ e => le_of_lt e

theorem Gap.scan (v : Gap z t) :
    AE M {w | ∀ a < w 0, Double.graph z a (w 1) < val t w} := by
  have h (b d y : Ω) : ∃ c, (c < d → Double.graph z c b < y) →
      ∀ a < d, Double.graph z a b < y := by
    by_cases m : ∀ a < d, Double.graph z a b < y
    · exact ⟨d,fun _ => m⟩
    push Not at m
    obtain ⟨c,u,k⟩ := m
    exact ⟨c,fun e => (k.not_gt (e u)).elim⟩
  choose f w using h
  let y := AnySlot.lift f 1 (s 0) t
  have d : AE M {u | val y u < u 0 → Double.graph z (val y u) (u 1) < val t u} := by
    by_cases m : y < s 0
    · refine ((read z 1 y).inter ((lt_iff_ae _ _).mp (v.low m))).mono ?_
      rintro u ⟨a,b⟩ _
      exact (Eq.symm a).trans_lt b
    refine ((le_values (le_of_not_gt m)).inter (val_seed 0)).mono ?_
    rintro u ⟨a,b⟩ e
    exact ((e.trans_eq (Eq.symm b)).not_ge a).elim
  refine ((d.inter (AnySlot.read f 1 (s 0) t)).inter (val_seed 0)).mono ?_
  rintro u ⟨⟨e,m⟩,a⟩
  simp only [Set.mem_setOf_eq] at e m a
  rw [a] at m
  rw [m] at e
  exact w _ _ _ e

theorem Gap.lower (v : Gap z t) (l : i < j) (b : x < s i) : run z j x < pair l t := by
  apply (lt_iff_ae _ _).mpr
  refine (((read z j x).inter (val_shift (inc_pair l) t)).inter
    ((ae_comp (inc_pair l) v.scan).inter (((lt_iff_ae _ _).mp b).inter (val_seed i)))).mono ?_
  rintro w ⟨⟨u,e⟩,h,r,k⟩
  change ∀ a < w i, Double.graph z a (w j) < val t (w ∘ pick i j) at h
  exact u.trans_lt ((h _ (r.trans_eq k)).trans_eq (Eq.symm e))

theorem Gap.unary_below (v : Gap z t) (l : x < z) 
    (k : s 0 ≤ y) (m : y < s i) : line i x < run z i y := by
  obtain ⟨a,h⟩ := v.graph.2.2 x l
  have e : konst M a < y := (arity_le_lt_seed M (k:=0) fun _ => a).trans_le k
  have d := v.mono e m
  rw [base] at d
  exact (strict i h).trans d

end Double
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.le_values
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.scan
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Double.Gap.unary_below
