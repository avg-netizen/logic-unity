import LogicUnity.CrossRepo.RankWidthIncrement

/-!
# Reading a selected prefix of a transient output

When the active row maps all names in the copied interval, only the
first few remapped rows need to be computed. The stable normalization
of that prefix is reached within the rank of the whole output.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}

theorem remap_total (v : Valid (P++[t])) (pos : 0 < cutLo t)
    (ok : ∀ x, t.1.headD 0 ≤ x → x < cutLo t → x ∈ t.1) :
    ∃ W, optMap (remap t) (spanRows (P++[t]) t) = some W := by
  have r := rowAt_last v
  have hi : cutHi t ≤ (P++[t]).length := by simpa using (cuts r).2
  apply optMap_total
  intro s m
  obtain ⟨k,e,rfl⟩ := List.getElem_of_mem m
  obtain ⟨j,F⟩ := span_get k e
  have n := v.rows _ j
  rw [←F] at n
  rw [span_length pos hi] at e
  let u := (spanRows (P++[t]) t)[k]
  have l : ∀ x ∈ u.1, ∃ y,apEntry t.1 t.2 x = some y := by
    intro x mx
    have le : x ≤ cutHi t := (n.entry_le mx).trans (by omega)
    unfold apEntry
    unfold cutHi at le
    rw [if_neg (not_lt.mpr le)]
    split
    · exact ⟨_,rfl⟩
    rename_i b
    split
    · rename_i c
      rw [if_pos (ok _ (not_lt.mp b) c)]
      exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨Y,p⟩ := optMap_total _ l
  exact ⟨(Y,u.2),by change remap t u=_
                    simp [remap,ap,not_lt.mpr r.step_fits,show fromEnd t.1 (t.2+2)≠0 from pos.ne',p]⟩

theorem map_prefix {A B : Pat} (l : A <+: B) (a : optMap (remap t) A = some U)
    (b : optMap (remap t) B = some V) : U <+: V := by
  obtain ⟨D,rfl⟩ := l
  induction A generalizing U V with
  | nil =>
    obtain rfl := Option.some.inj a
    exact List.nil_prefix
  | cons r A ih =>
    cases g : remap t r with
    | none => simp [optMap,g] at a
    | some s =>
      cases k : optMap (remap t) A with
      | none => simp [optMap,g,k] at a
      | some Y =>
        have eq : s::Y=U := by simpa [optMap,g,k] using a
        cases h : optMap (remap t) (A++D) with
        | none => simp [optMap,g,h] at b
        | some Z =>
          have er : s::Z=V := by simpa [optMap,g,h] using b
          rw [←eq,←er]
          exact List.cons_prefix_cons.mpr ⟨rfl,ih k h⟩

theorem copied_head (len : 2≤P.length) (v : Valid (P++[t])) (pos : 0 < cutLo t)
    (ok : ∀ x, t.1.headD 0 ≤ x → x < cutLo t → x ∈ t.1)
    (l : A <+: spanRows (P++[t]) t) (f : optMap (remap t) A = some B) :
    ∃ W,copied (P++[t])=some W ∧ P++B <+: W := by
  obtain ⟨V,e⟩ := remap_total v pos ok
  obtain ⟨D,rfl⟩ := map_prefix l f e
  have r := rowAt_last v
  refine ⟨P++(B++D),?_,⟨D,by simp⟩⟩
  rw [copied_concat (by omega)]
  change (if t.1.length<t.2+2 ∨ cutLo t<1 then none else
    (optMap (remap t) (spanRows (P++[t]) t)).map ((P++[t]).dropLast++·))=_
  rw [if_neg (by have := r.step_fits;omega),e,List.dropLast_concat]
  rfl

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.remap_total
#print axioms LogicUnity.CrossRepo.RankWidth.map_prefix
#print axioms LogicUnity.CrossRepo.RankWidth.copied_head
