import LogicUnity.CrossRepo.DotConeCompactRankMass

namespace LogicUnity.CrossRepo.DotConeCompactRank
open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open DotConeForest (Term Items Roots Cursor Top)
open DotConeOwnerComposition (Tree Config Ready Value OfForm pendingExact pendingExact_sound)
private abbrev O := Ordinal.{0}

def G0 : Config [] where
  form i := Fin.elim0 i
  represented i := Fin.elim0 i

def R0 : Ready G0 where
  wellTyped i := Fin.elim0 i
  liftReply i := Fin.elim0 i
  capture i := Fin.elim0 i

def compactTree (n : ℕ) : Tree [] :=
  pendingExact n R0 none (DotConeOwnerComposition.bounded_none 0) .z

theorem compactTree_sound (n : ℕ) :
    Value G0 (OfForm none) (.unit .nil (Term.pending n)) (compactTree n) :=
  pendingExact_sound n R0 (DotConeOwnerComposition.bounded_none 0) Value.nil

theorem closed_mass {G : Config []} {q t} (H : Value G (OfForm none) q t)
    (Q : q.Ok Top 0) : HasRankRaw (box (.node .nil q)).rows (mass (height t)) := by
  have a : RankAppend (box .nil) 1 := by
    have a0 : RankAppend (.node (.nil : Roots) (.nil : Kids)) ((0 : O)+1) := RankAppend.leaf RankAppend.nil
    rw [zero_add] at a0
    exact a0
  have w := value_mass H Q .nil 1 trivial a [] 0 (stable_of_local (by decide)) (.zero rfl)
  have e := DotConeForest.rows_eq (box (.node .nil q))
  simpa only [show rootCursor [] = Cursor.root from rfl,one_mul,zero_add,←e] using w

theorem exact_compact (n : ℕ) :
    HasRankRaw (BOGainLimit.compact n) (mass (height (compactTree n))) := by
  rw [←DotConeForest.compactRoot_rows]
  exact closed_mass (compactTree_sound n) (DotConeForest.compactRoot_ok n).2.2

/-- One exact computation of every positive compact-floor ordinal. -/
theorem gain_exact (n : ℕ) : BOCutSeries.gain (n+1) = mass (height (compactTree (n+1))) :=
  hasRankRaw_unique (BOGainLimit.compact_rank n) (exact_compact (n+1))

#print axioms closed_mass
#print axioms gain_exact
end LogicUnity.CrossRepo.DotConeCompactRank
