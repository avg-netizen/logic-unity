import LogicUnity.CrossRepo.RealizeFreshCommon

/-!
# No bounded extra observations make the old restriction compositional

We may record the entire output on every old point, the critical point
and the entire output on any bounded part of the new order. The same
fixed test word still separates two identical records, even if we query
only membership in the old partial graph after composition or application.
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} (C : ComposeLaws E) (j : E.A)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open RealizeRestriction (seen seen_eq old)

local notation "W" => eval C j

def SameData (V : Set Y) (a b : Code) : Prop :=
  D.onCut E (W a) = D.onCut E (W b) ∧ seen D j (W a) = seen D j (W b) ∧
    Set.EqOn (D.onMap E (W a)) (D.onMap E (W b)) V

theorem indistinguishable (n : ℕ) :
    SameData D C j (Set.Iio (D.observe E j (s (n+2)))) (leftWord n) (rightWord n) := by
  obtain ⟨p,q⟩ := same_cut C j n
  refine ⟨by rw [Representation.onCut,Representation.onCut,p,q],
    (seen_eq D j _ _).mpr (same_orbit C j n),?_⟩
  intro y l
  have b : y < D.into (s (κ (n+2))) := by rw [←D.bridge_eq];exact l
  have f (a : Code) (c : ∀ i < κ (n+2), E.act (W a) i = i) :
      D.onMap E (W (.comp .gen a)) y = D.onMap E j y := by
    have t : D.onMap E (W a) y = y := D.low _ c y b
    exact ((D.onComposition E C).act_comp j (W a) y).trans (congrArg (D.onMap E j) t)
  exact (f (translate n aWord) fun i u => (low C j n u.le).1).trans
    (f (translate n bWord) fun i u => (low C j n u.le).2).symm

theorem distinguish (n : ℕ) :
    old D C j (.comp (leftWord n) (middle n)) ≠ old D C j (.comp (rightWord n) (middle n)) ∧
    old D C j (.app (leftWord n) (middle n)) ≠ old D C j (.app (rightWord n) (middle n)) := by
  have p {a b : Code} {i : ℕ} (h : E.act (W a) (κ i) = κ (n+4) ∧ ¬Hit E j (W b) i) :
      old D C j a ≠ old D C j b := by
    intro e
    have l : (s i,s (n+4)) ∈ old D C j a := (D.on_orbit E j _ _ _).mpr h.1
    rw [e] at l
    exact h.2 ⟨_,((D.on_orbit E j (W b) i (n+4)).mp l).symm⟩
  exact ⟨p (comp_result C j n),p (app_result C j n)⟩

theorem missing_again (n : ℕ) :
    seen D j (W (middle n)) (s (n+1)) ∉ Set.range (D.observe E j) ∧
    (s (n+1),s (n+4)) ∈ old D C j (.comp (leftWord n) (middle n)) := by
  refine ⟨fun u => leaves j n ?_,(D.on_orbit E j _ _ _).mpr (comp_result C j n).1⟩
  rw [←point_value C j n]
  exact (D.seed_domain E j _ _).mp u

theorem obstruction {V : Set Y} (b : BddAbove V) (k : ℕ) :
    ∃ n ≥ k, SameData D C j V (leftWord n) (rightWord n) ∧
      old D C j (.comp (leftWord n) (middle n)) ≠ old D C j (.comp (rightWord n) (middle n)) ∧
      old D C j (.app (leftWord n) (middle n)) ≠ old D C j (.app (rightWord n) (middle n)) := by
  obtain ⟨z,u⟩ := b
  obtain ⟨x,l⟩ := (D.model E j).cofinal z
  obtain ⟨i,q⟩ := seed_cofinal U x
  let n := max k i
  have d := q.trans_le ((seed_strictMono U).monotone (show i ≤ n+2 by unfold n;omega))
  have r := l.trans ((D.model E j).incl.mono d)
  obtain ⟨c,eq,t₀⟩ := indistinguishable D C j n
  exact ⟨n,le_max_left _ _,⟨c,eq,t₀.mono fun _ h => (u h).trans_lt r⟩,distinguish D C j n⟩

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.indistinguishable
#print axioms LogicUnity.CrossRepo.RealizeFresh.distinguish
#print axioms LogicUnity.CrossRepo.RealizeFresh.missing_again
#print axioms LogicUnity.CrossRepo.RealizeFresh.obstruction
