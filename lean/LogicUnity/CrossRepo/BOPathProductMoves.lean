import LogicUnity.CrossRepo.BOPathProductSchedule

/-!
# An upper row makes the same M move after insertion
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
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

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

theorem active_moves_at_cut {U D : Pat} {t : Row×ℕ} (u : Valid (stem++U)) (s : Stable (stem++U))
    (v : Valid (stem++D++[t])) (iso : Linked D) (ht : Upper t) :
    ∃ out : Option Pat, M (stem++D++[t])=out.map (stem++·) ∧
      M (lay pivot U (D++[t]))=out.map (lay pivot U) ∧ ∀ Y,out=some Y→Linked Y := by
  have lo := ht.cut (rowAt_last v)
  have c1 := copy_stem v lo
  have c2 := copy_lay (pivot:=pivot) u v lo
  rw [←lay_snoc] at c2
  cases e : body D t with
  | none =>
    rw [e] at c1 c2
    exact ⟨none,by simp only [M,c1,Option.map_none],by simp only [M,c2,Option.map_none],by simp⟩
  | some W =>
    rw [e] at c1 c2
    have vv : Valid (stem++(D++W)) := by
      simpa only [List.append_assoc] using copied_valid v c1
    have ww := Linked.cat.mpr ⟨iso,copy_linked v ht.1 lo iso e⟩
    obtain ⟨Y,p,q,done⟩ := finish_whole (pivot:=pivot) s vv ww
    refine ⟨some Y,?_,?_,fun Z eq=>Option.some.inj eq ▸ done⟩
    · unfold M
      rw [c1]
      simp only [Option.map_some]
      change some (finish (stem++D++W) (schedule (stem++D++W)))=some (stem++Y)
      rw [List.append_assoc,p]
    · unfold M
      rw [c2]
      simp only [Option.map_some]
      change some (finish (lay pivot U (D++W)) (schedule (lay pivot U (D++W))))=some (lay pivot U Y)
      rw [q]

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.active_moves_at_cut

