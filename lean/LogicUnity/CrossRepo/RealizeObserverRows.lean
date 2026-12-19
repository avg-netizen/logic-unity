import LogicUnity.CrossRepo.RealizeObserverNames

/-!
# Exact transfer of rows, using only the list witnesses

The critical witness is the first name whose profile changes.
The image test compares profiles after a letterwise transformation.
Every test here also reflects failure of a row equation.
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

variable {P Q R : Ultrafilter Stack} {x y z : Y}


def FirstMove (c : Code) (P : Ultrafilter Stack) :=
  ¬Same (liftList c P) P ∧ ∀ Q, Finite Q → Before Q P → Same (liftList c Q) Q

def RowTest (c : Code) (us : List (Ultrafilter Stack)) (l : ℕ) :=
  (∃ h : 0 < us.length, FirstMove c us[0]) ∧
    ∀ i (h : i+l < us.length), Same (liftList c (us[i]'(by omega))) us[i+l]

include L H in
theorem cut_mark (c : Code) : D.onCut E (W c) = mark D j (index H c) := by
  rw [Representation.onCut,critical H j L]; rfl

include L in
theorem marked_crit (c : Code) : ∃ P, Names D j P (D.onCut E (W c)) := by
  rw [cut_mark D j L (RealizeHull.levels E j)]
  exact marks_named D j _

variable {D j}
include L

theorem Names.action (p : Names D j P x) (q : Names D j Q y) (c : Code) :
    Same (liftList c P) Q ↔ D.onMap E (W c) x = y := (p.image L c).same q

theorem Names.fixed (p : Names D j P x) (c : Code) :
    Same (liftList c P) P ↔ x < D.onCut E (W c) := by
  rw [p.action L p,fixed_all]

theorem Names.first (p : Names D j P x) (c : Code) :
    FirstMove c P ↔ D.onCut E (W c) = x := by
  rw [FirstMove,p.fixed L,not_lt]
  constructor
  · rintro ⟨l,h⟩
    refine l.eq_or_lt.resolve_right fun u => ?_
    obtain ⟨Q,q⟩ := marked_crit D j L c
    exact lt_irrefl _ ((q.fixed L c).mp (h Q q.finite ((q.before p).mpr u)))
  intro e
  refine ⟨e.le,fun Q f b => ?_⟩
  obtain ⟨y,q⟩ := named_of D j f
  rw [q.fixed L,e]
  exact (q.before p).mp b

theorem row_iff {t : ℕ → Ultrafilter Stack} {θ : ℕ → Y}
    (h : ∀ i, Names D j (t i) (θ i)) (c : Code) (xs : Row) (l : ℕ) :
    RowTest c (xs.map t) l ↔ RowActs (D.onAlgebra E) (W c) (xs.map θ) l := by
  have f (a : 0 < (xs.map t).length) (b : 0 < (xs.map θ).length) :
      FirstMove c (xs.map t)[0] ↔ D.onCut E (W c) = (xs.map θ)[0] := by
    rw [List.getElem_map,List.getElem_map]
    exact (h _).first L _
  have g (i : ℕ) (a : i+l < (xs.map t).length) (b : i+l < (xs.map θ).length) :
      Same (liftList c ((xs.map t)[i]'(by omega))) (xs.map t)[i+l] ↔
        D.onMap E (W c) ((xs.map θ)[i]'(by omega)) = (xs.map θ)[i+l] := by
    simp only [List.getElem_map]
    exact (h _).action L (h _) _
  have e : (xs.map t).length = (xs.map θ).length := by simp
  constructor
  · rintro ⟨⟨a,u⟩,m⟩
    exact ⟨⟨by omega,(f a (by omega)).mp u⟩,fun i b =>
      (g i (by omega) b).mp (m i (by omega))⟩
  rintro ⟨⟨a,u⟩,m⟩
  exact ⟨⟨by omega,(f (by omega) a).mpr u⟩,fun i b =>
    (g i b (by omega)).mpr (m i (by omega))⟩

end LogicUnity.CrossRepo.RealizeObservers

#print axioms LogicUnity.CrossRepo.RealizeObservers.cut_mark
#print axioms LogicUnity.CrossRepo.RealizeObservers.marked_crit
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.action
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.fixed
#print axioms LogicUnity.CrossRepo.RealizeObservers.Names.first
#print axioms LogicUnity.CrossRepo.RealizeObservers.row_iff
