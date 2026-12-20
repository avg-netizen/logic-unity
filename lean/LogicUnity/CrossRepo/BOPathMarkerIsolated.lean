import LogicUnity.CrossRepo.BOPathAboveSum
import LogicUnity.CrossRepo.SubtlePlainGamma0
import LogicUnity.Lanes.AstraA.U5Range

/-!
# Marker forests whose top nodes refer to slot 3

The change of target preserves the form of every literal row.
Continuation and transfer rows have all their entries at least 3.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Marker
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}
open LogicUnity.TrackA.U5
variable {z t : U5} {c d p q : ℕ}


theorem cons {r : Row × ℕ} (u : Shell r) (h : Isolated D) : Isolated (r::D) := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact u
  exact h _ e

theorem node (h : 3 ≤ p) (l : 3 ≤ i) : Shell (nodeRow p i) := by
  rw [nodeRow,if_neg (by omega : p≠0)]
  exact .node (z:=[p,i,i+1]) rfl (by simp [High];omega)

theorem isolated (z : U5) :
    (Wf5 z → ∀ p q i, 3 ≤ p → 3 ≤ q → 3 ≤ i → Isolated (enc5 z p q 0 i)) ∧
    (WfF5 z → ∀ p q c i, 3 ≤ p → 3 ≤ q → 3 ≤ c → 3 ≤ i → Isolated (enc5 z p q c i)) ∧
    (Kids5 z → ∀ p q i, 3 ≤ p → 3 ≤ i → Isolated (enc5 z p q 0 i)) := by
  induction z with
  | nil => simp [enc5,Isolated]
  | child s t u v =>
    refine ⟨fun h p q i a b r => ?_,fun h p q c i a b l r => ?_,fun h p q i a r => ?_⟩
    · cases h with
      | child h g =>
        exact isolated_append (u.1 h p q i a b r)
          (cons (node a (by omega)) (v.1 g _ _ _ (by omega) a (by omega)))
    · cases h with
      | root h g =>
        exact isolated_append (u.2.1 h p q c i a b l r)
          (cons (node a (by omega)) (v.1 g _ _ _ (by omega) a (by omega)))
    cases h with
    | child h g =>
      exact isolated_append (u.2.2 h p q i a r)
        (cons (node a (by omega)) (v.1 g _ _ _ (by omega) a (by omega)))
  | unit s t u v =>
    refine ⟨fun h p q i a b r => ?_,fun h => (by cases h),fun h => (by cases h)⟩
    cases h with
    | unit h g =>
      rw [enc5]
      refine isolated_append (u.1 h _ _ _ a b r) (cons (.high ?_) ?_)
      · simp [High];omega
      exact v.2.1 g _ _ _ _ (by omega) b a (by omega)
  | tr s t u v =>
    refine ⟨fun h => (by cases h),fun h p q c i a b l r => ?_,fun h => (by cases h)⟩
    cases h with
    | tr h g =>
      rw [enc5]
      refine isolated_append (u.2.1 h _ _ _ _ a b l r) (cons (.high ?_) ?_)
      · simp [High];omega
      exact v.2.2 g _ _ _ (by omega) (by omega)
  | trc s t u v =>
    refine ⟨fun h => (by cases h),fun h p q c i a b l r => ?_,fun h => (by cases h)⟩
    cases h with
    | trc h g =>
      rw [enc5]
      refine isolated_append (u.2.1 h _ _ _ _ a b l r) (cons (.high ?_) (isolated_append ?_ ?_))
      · simp [High];omega
      · exact v.2.2 g _ _ _ (by omega) (by omega)
      exact cons (.high (by simp [High];omega)) (by simp [Isolated])


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.isolated
