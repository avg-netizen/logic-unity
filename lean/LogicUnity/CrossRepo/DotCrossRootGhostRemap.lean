import LogicUnity.CrossRepo.DotCrossRootMJunkGrammar

namespace LogicUnity.CrossRepo.DotCrossRootGhost
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne DotCrossRootMJunk
open scoped Ordinal

/-- Reactivated ghost own and next addresses always move affinely; only the head can fail. -/
theorem remap_ghost {i j x : ℕ} {t : Row×ℕ} (v : RowAt i t)
    (pos : 0 < cutLo t) (lo : cutLo t ≤ j) (hi : j < cutHi t) :
    remap t (grow x j) =
      (apEntry t.1 t.2 x).map (fun y => grow y (i+j-cutLo t)) := by
  have c := ap_affine_at v lo (by omega : j ≤ cutHi t)
  have d := ap_affine_at v (by omega : cutLo t ≤ j+1) (by omega : j+1 ≤ cutHi t)
  unfold remap ap
  rw [if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);have:=v.step_fits;omega)]
  change (optMap (apEntry t.1 t.2) [x,j,j+1]).map (fun s => (s,1))=_
  cases e : apEntry t.1 t.2 x <;> simp [optMap,e,c,d,grow] <;> omega

/-- This is an exact raw-copy obstruction, not merely a necessary seam condition. -/
theorem remap_ghost_none_iff {i j x : ℕ} {t : Row×ℕ} (v : RowAt i t)
    (pos : 0 < cutLo t) (lo : cutLo t ≤ j) (hi : j < cutHi t) (xh : x < j) :
    remap t (grow x j) = none ↔
      t.1.headD 0 ≤ x ∧ x < cutLo t ∧ x ∉ t.1 := by
  rw [remap_ghost v pos lo hi]
  have bh : x ≤ cutHi t := by omega
  unfold apEntry
  rw [if_neg (show ¬ fromEnd t.1 (t.2+1) < x from not_lt.mpr bh)]
  change (if x < t.1.headD 0 then some x else if x < cutLo t then
    (if x ∈ t.1 then some (t.1.getD (t.1.idxOf x+t.2) 0) else none)
    else some (fromEnd t.1 2+x-cutLo t)).map _ = none ↔ _
  by_cases h : x < t.1.headD 0
  · rw [if_pos h]
    simp only [Option.map_some,Option.some_ne_none,false_iff,not_and]
    exact fun a => absurd a (not_le.mpr h)
  · rw [if_neg h]
    by_cases k : x < cutLo t
    · rw [if_pos k]
      by_cases m : x ∈ t.1
      · rw [if_pos m]
        simp [m]
      · rw [if_neg m]
        exact iff_of_true rfl ⟨not_lt.mp h,k,m⟩
    · rw [if_neg k]
      simp [k]

/-- All successful live-ghost images respect the same live address embedding,
even if the own index of the ghost was not in the image of that embedding. -/
theorem pad_ghost_head {f : ℕ→ℕ} (inc : StrictMono f) {i j x y : ℕ} {t : Row×ℕ}
    (v : RowAt i t) (pos : 0 < cutLo t)
    (lo : f (cutLo t) ≤ j) (hi : j < f (cutHi t)) (hx : x ≤ i)
    (e : apEntry t.1 t.2 x=some y) :
    remap (padRow f i t) (grow (f x) j)=
      some (grow (copyEmbedding f (cutLo t) i y) (f i+j-f (cutLo t))) := by
  have vt := padRow_valid inc v
  have fa := pad_cutLo (f:=f) v
  have fb := pad_cutHi (f:=f) v
  have fp : 0 < f (cutLo t) := by have z:=inc pos;omega
  rw [remap_ghost vt (by rw [fa];exact fp) (by rw [fa];exact lo) (by rw [fb];exact hi)]
  rw [show (padRow f i t).2=t.2 from rfl, pad_apEntry inc v x hx,e,fa]
  rfl

#print axioms remap_ghost
#print axioms remap_ghost_none_iff
#print axioms pad_ghost_head
end LogicUnity.CrossRepo.DotCrossRootGhost
