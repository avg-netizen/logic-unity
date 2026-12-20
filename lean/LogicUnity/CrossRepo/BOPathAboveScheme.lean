import LogicUnity.CrossRepo.BOPathAboveRank

/-!
# A change of rank parameter for pointer extensions

The scheme starts with the actual rank of an isolated block. It will
also apply to the exponents of suffix actions on earlier blocks.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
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


abbrev family := Pat → O → Prop

def repeats (D U : Pat) (k : ℕ) := D ++ RawTransientClosure.copies (point D) U k

/-- The parameter belongs to a suffix calculation, with the actual
rank recovered by evaluating f. The second operation permits any
higher pointer whose positive children have already been classified. -/
structure Scheme (c : ℕ) (A : family) (f : O → O) : Prop where
  high : 3 ≤ c
  level : ∀ {D a}, A D a → c < point D
  rank : ∀ {D a}, A D a → Solid D (f a)
  step : ∀ {D a}, A D a → A (push D c) (a*ω)
  close : ∀ {D U a} {g : ℕ → O}, A (D++U) a → c < point D → 0 < U.length →
    (∀ m, A (repeats D U (2^(m+1))) (g m)) →
      A (push (D++U) (point D)) (⨆ m, g m)

theorem basic : Scheme 3 Solid id := by
  refine ⟨le_rfl,fun h => point_gt h.pos,fun h => h,fun h => h.first,?_⟩
  intro D U a g h s u t
  have c := tag (D++U) s.le
  have split : base++(D++U)=(base++D)++U := (List.append_assoc ..).symm
  have f : (base++D).length+1=point D := rfl
  have bd := valid_suffix_bounds h.ok split f
  have call (m : ℕ) : E (base++push (D++U) (point D)) m =
      some (base++repeats D U (2^m)) := by
    rw [push,← List.append_assoc base,split]
    simpa only [repeats,layout_copies _ _ u bd,List.append_assoc] using
      (E_suffix f s.le u bd (point (D++U)) m)
  have l : point D < point (D++U) := by rw [point_add]; omega
  exact h.push s.le l (.lim _ _ c (fun m => call (m+1)) (fun m => (t m).rank))
    (limit_free c (fun m => ⟨_,call (m+1),(t m).free⟩))


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.basic
