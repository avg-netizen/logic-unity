import LogicUnity.CrossRepo.RoadCrossRootComposeRName
import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
/-!
# One runnable entry point for composite inputs and the one-function limit class
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q : Pat} {x y : O} {i j : CutAddr}

def nameR (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (nameC fuel P).orElse fun _ => (allWS P fuel).map toE

/-- **Soundness, for every tape and every budget.** -/
theorem nameR_sound {fuel : ℕ} (h : nameR fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  rcases Tm.orElse_cases h with h|h
  · exact (nameC_sound h).2
  · obtain ⟨k,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,r,d⟩ := allWS_free e
    exact ⟨x,r,denotesE_of d⟩

/-- **Halting** on every composite input and on every tape of the one-function limit class. -/
theorem nameR_halts (h : CompositeInput P ∨ AllW P) :
    ∃ N, ∀ fuel, N ≤ fuel → (nameR fuel P).isSome = true := by
  rcases h with h|h
  · obtain ⟨N,h⟩ := nameC_halts h
    exact ⟨N,fun f l => Tm.orElse_left (h f l)⟩
  · obtain ⟨N,h⟩ := allWS_solves h
    exact ⟨N,fun f l => Tm.orElse_right (by rw [Option.isSome_map]; exact h f l)⟩

theorem nameR_cmp {f f' : ℕ} (h : nameR f P = some i) (k : nameR f' Q = some j)
    (r : HasRankRaw P x) (s : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,r',d⟩ := nameR_sound h
  obtain ⟨_,s',e⟩ := nameR_sound k
  rw [hasRankRaw_unique r r',hasRankRaw_unique s s']
  exact cmpE_spec epsilon_jump d e
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.nameR_cmp
