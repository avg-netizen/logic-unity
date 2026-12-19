import LogicUnity.CrossRepo.RealizeObserverDecide

/-!
# Every ambient point has finite precision

The increasing dyadic marks are cofinal even in the first collapse.
A compiler word fixes precisely the points below its critical point.
Every positive precision is attained in the full chart.
-/

namespace LogicUnity.CrossRepo.RealizeObservers

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

open Proofs.III25 RealizeLaverLimit

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

variable (H : Leveled)
local notation "W" => eval C j
open RealizeRestriction (old seen)


def mark (i : ℕ) := D.into (s (gamma E j i))

theorem mark_mono : StrictMono (mark D j) :=
  D.incl.mono.comp ((seed_strictMono U).comp (strict E j))

theorem late (y : Y) : ∃ i, y < mark D j i := by
  obtain ⟨x,h⟩ := D.cofinal y
  obtain ⟨i,e⟩ := seed_cofinal U x
  exact ⟨i,h.trans (D.incl.mono (e.trans_le ((seed_strictMono U).monotone
    (strict E j).le_apply)))⟩

noncomputable def gauge (y : Y) := Nat.find (late D j y)

theorem gauge_le (y : Y) (n : ℕ) : gauge D j y ≤ n ↔ y < mark D j n :=
  ⟨fun a => (Nat.find_spec (late D j y)).trans_le ((mark_mono D j).monotone a),
    Nat.find_min' (late D j y)⟩

theorem gauge_at (n : ℕ) : gauge D j (mark D j n) = n+1 := by
  apply le_antisymm
  · rw [gauge_le]
    exact mark_mono D j (Nat.lt_succ_self _)
  exact Nat.succ_le_of_lt (lt_of_not_ge fun b =>
    (lt_irrefl _ ((gauge_le D j _ _).mp b)))

theorem gauge_mono : Monotone (gauge D j) :=
  fun _ y h => (gauge_le D j _ _).mpr (h.trans_lt ((gauge_le D j y _).mp le_rfl))

theorem fixed_all (a : E.A) (y : Y) :
    D.onMap E a y = y ↔ y < D.onCut E a := by
  refine ⟨fun h => lt_of_not_ge fun b => ?_,fun l => (D.movers E a).fix y l⟩
  have t (k : ℕ) : D.into (s (E.crit a + k)) ≤ y := by
    induction k with
    | zero => exact b
    | succ k ih =>
      have l := (D.movers E a).mono.monotone ih
      rw [h,Representation.onMap,D.along] at l
      exact (D.incl.mono.monotone ((seed_strictMono U).monotone
        (Nat.succ_le_of_lt (RealizeRestriction.rise (E.act_strictMono a)
          (E.crit_lt a) (Nat.le_add_right _ _))))).trans l
  obtain ⟨x,l⟩ := D.cofinal y
  obtain ⟨i,e⟩ := seed_cofinal U x
  exact (l.trans (D.incl.mono (e.trans_le ((seed_strictMono U).monotone
    (Nat.le_add_left i (E.crit a)))))).not_ge (t i)

include L H

theorem measure (a : Code) (y : Y) :
    D.onMap E (W a) y = y ↔ residue (gauge D j y) a = 2^(gauge D j y) := by
  rw [fixed_all,Representation.onCut,critical H j L,zero_iff H,gauge_le]
  rfl

theorem read_level (y : Y) (n : ℕ) :
    D.onMap E (W (numeral n)) y = y ↔ y < mark D j n := by
  rw [measure D j L H,zero_iff H,index_numeral,gauge_le]

omit L in
theorem on_old (x : IterUlt U) : gauge D j (D.observe E j x) = depth H x := by
  have e (n : ℕ) : gauge D j (D.observe E j x) ≤ n ↔ depth H x ≤ n := by
    rw [gauge_le,mark,Representation.observe,Representation.includeOld,Function.comp_apply,
      D.incl.mono.lt_iff_lt,slots_below,slots_shift,depth,Finset.sup_le_iff,Finset.forall_mem_image]
    refine forall₂_congr fun i _ => ?_
    rw [←RealizeHull.orbit_index E j i,(strict E j).lt_iff_lt,precision_eq]
    rfl
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.mark_mono
#print axioms LogicUnity.CrossRepo.RealizeObservers.late
#print axioms LogicUnity.CrossRepo.RealizeObservers.gauge_le
#print axioms LogicUnity.CrossRepo.RealizeObservers.gauge_at
#print axioms LogicUnity.CrossRepo.RealizeObservers.gauge_mono
#print axioms LogicUnity.CrossRepo.RealizeObservers.fixed_all
#print axioms LogicUnity.CrossRepo.RealizeObservers.measure
#print axioms LogicUnity.CrossRepo.RealizeObservers.read_level
#print axioms LogicUnity.CrossRepo.RealizeObservers.on_old
