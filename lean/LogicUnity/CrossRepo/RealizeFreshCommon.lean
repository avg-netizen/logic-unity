import LogicUnity.CrossRepo.RealizeFreshTransport

/-!
# The obstruction persists with the same critical point

Postcompose both competing maps by the generator. Their critical
points now coincide, as do their restrictions to the original orbit
and the whole initial segment through its (n+2)-nd point.
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def leftWord (n : ℕ) : Code := .comp .gen (translate n aWord)
def rightWord (n : ℕ) : Code := .comp .gen (translate n bWord)
def middle (n : ℕ) := translate n rWord

local notation "W" => eval C j

theorem same_cut (n : ℕ) :
    E.crit (W (leftWord n)) = κ 0 ∧ E.crit (W (rightWord n)) = κ 0 := by
  have l := kappa_strictMono E j (show 0 < n+2 by omega)
  obtain ⟨u,v⟩ := bounds j n
  rw [leftWord,rightWord,eval,eval,eval,C.crit_comp,C.crit_comp,a_crit,b_crit]
  exact ⟨min_eq_left (l.trans u).le,min_eq_left ((l.trans u).trans v).le⟩

theorem same_orbit (n i : ℕ) :
    E.act (W (leftWord n)) (κ i) = E.act (W (rightWord n)) (κ i) := by
  rw [leftWord,rightWord,eval,eval,eval,C.act_comp,C.act_comp,invisible]
  rfl

theorem same_low (n : ℕ) {x : α} (l : x ≤ κ (n+2)) :
    E.act (W (leftWord n)) x = E.act j x ∧ E.act (W (rightWord n)) x = E.act j x := by
  rw [leftWord,rightWord,eval,eval,eval,C.act_comp,C.act_comp,(low C j n l).1,(low C j n l).2]
  exact ⟨rfl,rfl⟩

theorem after_left (n : ℕ) :
    E.act (W (leftWord n)) (E.act (W (middle n)) (κ (n+1))) = κ (n+4) := by
  rw [middle,point_value,leftWord,eval,eval,C.act_comp,a_hit]
  rfl

theorem after_right (n : ℕ) :
    E.act (W (rightWord n)) (E.act (W (middle n)) (κ (n+1))) = delta j (n+1) := by
  rw [middle,point_value,rightWord,eval,eval,C.act_comp,b_miss,delta,delta,
    Function.iterate_succ_apply']

theorem comp_result (n : ℕ) :
    E.act (W (.comp (leftWord n) (middle n))) (κ (n+1)) = κ (n+4) ∧
    ¬Hit E j (W (.comp (rightWord n) (middle n))) (n+1) := by
  rw [eval,eval,C.act_comp,Hit,C.act_comp,after_right]
  exact ⟨after_left C j n,leaves j _⟩

theorem app_result (n : ℕ) :
    E.act (W (.app (leftWord n) (middle n))) (κ (n+2)) = κ (n+4) ∧
    ¬Hit E j (W (.app (rightWord n) (middle n))) (n+2) := by
  obtain ⟨p,q⟩ := same_low C j n
    ((kappa_strictMono E j).monotone (show n+1 ≤ n+2 by omega))
  have a := E.act_app (W (leftWord n)) (W (middle n)) (κ (n+1))
  have b := E.act_app (W (rightWord n)) (W (middle n)) (κ (n+1))
  rw [p,after_left] at a
  rw [q,after_right] at b
  refine ⟨a,?_⟩
  change E.act (E.app _ _) (E.act j (κ (n+1))) ∉ Set.range κ
  rw [b]
  exact leaves j _

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.same_cut
#print axioms LogicUnity.CrossRepo.RealizeFresh.same_orbit
#print axioms LogicUnity.CrossRepo.RealizeFresh.same_low
#print axioms LogicUnity.CrossRepo.RealizeFresh.comp_result
#print axioms LogicUnity.CrossRepo.RealizeFresh.app_result
