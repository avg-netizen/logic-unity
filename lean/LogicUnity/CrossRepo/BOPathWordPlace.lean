import LogicUnity.CrossRepo.BOPathWordCollapse

/-!
# Placing a word over an actual block

The two low markers act by adding one or multiplying by ω.
Every internal link acts by the original limit rule on the suffix.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Words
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
open RawPointerWords RawNodeProjection RawPointerAccessible
variable {s t u v w : Word}
variable {d p : ℕ}


def place (D : Pat) (w : Word) := D ++ nodes (point D) w

@[simp] theorem place_nil (D : Pat) : place D [] = D := by simp [place,nodes]

theorem place_point (D : Pat) (w : Word) :
    point (place D w) = point D + w.length := by
  rw [place,point_add,nodes_len]

theorem place_cat (D : Pat) (s t : Word) :
    place D (s++t) = place (place D s) t := by
  unfold place
  rw [nodes_append,point_add,nodes_len,List.append_assoc]

theorem place_snoc (D : Pat) (w : Word) (p : ℕ) :
    place D (w++[p]) = push (place D w) p := place_cat ..

theorem plus_one (h : Solid D a) : Solid (push D 0) (a+1) := by
  have e : push D 0=stack D leaf := by
    have z : point D = 3+D.length := by simp [point,base];omega
    rw [push,z,stack]
    exact congrArg (D ++ ·)
      (nodes_map (d:=D.length) le_rfl (le_refl 3) [0] (by simp)).symm
  rw [e]
  exact h.sum leaf_solid

theorem raw_copies (l : 3 ≤ d) (g : Good w) (k : ℕ) :
    nodes d (RawPointerWords.blocks d w k) = RawTransientClosure.copies d (nodes d w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawPointerWords.blocks,nodes_append,blocks_len,ih,RawTransientClosure.copies,
      nodes_len,nodes_map l le_rfl w g]

theorem internal (l : 3 < point D) (pos : 0<v.length) (good : Good v)
    {f : ℕ → O} (b : Solid (place D (u++v)) a)
    (h : ∀ m, Solid (place D
      (u++RawPointerWords.blocks (point D+u.length) v (2^(m+1)))) (f m)) :
    Solid (place D ((u++v)++[point D+u.length])) (⨆ m, f m) := by
  have r : 3 < point (place D u) := by rw [place_point];omega
  rw [place_cat,place] at b
  rw [place_snoc,place_cat,← place_point,place]
  refine basic.close b r (by rwa [nodes_len]) ?_
  intro m
  have hm := h m
  rw [place_cat,← place_point,place,raw_copies r.le good] at hm
  exact hm


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.place_point
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.place_cat
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.place_snoc
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.plus_one
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.raw_copies
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.internal
