import LogicUnity.CrossRepo.BOPathAboveExponent

/-!
# Closure under raising the pointer level

Suffix actions are closed under the original limit rule. This gives
one uniform induction principle, including the new active pointer.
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


variable {A : family} {f : O → O} {c d : ℕ}

theorem Scheme.higher (t : Scheme c A f) (h : A D a)
    {g : ℕ → O} (v : Over A D (P++U) x) (l : point D < point P) (u : 0 < U.length)
    (r : ∀ m, Over A D (repeats P U (2^(m+1))) (g m)) :
    Over A D (push (P++U) (point P)) (⨆ m,g m) := by
  obtain ⟨V,rfl⟩ := v.mid l
  have b := (t.high.trans (t.level h).le)
  have src : Acts A D (V++U) x := by
    rw [List.append_assoc] at v
    exact v.suffix
  have kids (m : ℕ) : Acts A D
      (V++RawTransientClosure.copies (point (D++V)) U (2^(m+1))) (g m) := by
    have q := r m
    rw [repeats,List.append_assoc] at q
    intro Q y k p e
    exact q.suffix p e
  refine ⟨(r 0).1.trans_le (Ordinal.le_iSup g 0),
    (V++U)++[nodeRow (point (D++V)) (point (D++(V++U)))],
    by simp only [push,List.append_assoc],by simp,?_⟩
  intro Q y k p e
  have shf : sh (point D) k (point (D++V)) = point (Q++liftAt (point D) k V) := by
    rw [point_lift e]
    exact if_neg (not_lt.mpr l.le)
  rw [lift_push b (b.trans l.le) e,shf,lift_append,← List.append_assoc,
    (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.mul_iSup]

  have s := src p e
  rw [lift_append,← List.append_assoc] at s
  apply t.close s
  · rw [point_lift e]
    exact ((t.level h).trans l).trans_le (Nat.le_add_right _ _)
  · simpa using u
  intro m
  rw [← lift_repeats e]
  exact kids m p e

theorem Scheme.lift (t : Scheme c A f) (h : A D a) :
    Scheme (point D) (Over A D) (fun x => f (a * ω ^ x)) :=
  ⟨t.high.trans (t.level h).le,fun v => v.level,fun v => t.rank (v.eval h),
    fun v => t.raise h v,fun v l u r => t.higher h v l u r⟩


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.Scheme.higher
#print axioms LogicUnity.CrossRepo.BOPath.Above.Scheme.lift
