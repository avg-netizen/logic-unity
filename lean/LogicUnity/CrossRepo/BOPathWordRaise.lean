import LogicUnity.CrossRepo.BOPathWordRelative

/-!
# Realizing the exact action of any legal word

Only the distinguished address 3 is shared with the old block.
Every other target moves into the new suffix.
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


def high (d i : ℕ) : ℕ := if i=0 then 3 else d+(i-3)

def rise (d : ℕ) (w : Word) := w.map (high d)

@[simp] theorem rise_len : (rise d w).length=w.length := List.length_map _

theorem rise_safe (d : ℕ) (w : Word) : Safe d (rise d w) := by
  intro i e
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
  unfold high;split <;>omega

theorem rise_low (l : 3<d) (g : Good w) : lower d (rise d w) = w := by
  unfold rise lower
  rw [List.map_map]
  apply Eq.trans _ (List.map_id w)
  apply List.map_congr_left
  intro p m
  have := g _ m
  simp only [Function.comp_apply,id,low,high]
  split_ifs <;>omega

theorem rise_nonzero (l : 3<d) (w : Word) : 0 ∉ rise d w := by
  intro e
  obtain ⟨i,_,k⟩ := List.mem_map.mp e
  unfold high at k
  split at k <;>omega

theorem action (h : Solid D a) (ok : Allowed w) (r : HasRankRaw (encode w) x) :
    Solid (place D (rise (point D) w)) (a * ω^x) := by
  have l := point_gt h.pos
  have z := rise_low l (allowed_good ok)
  obtain ⟨b,bk,_,e⟩ := (estimate_closed h).all ok r (rise_safe _ _) z
  exact e (rise_nonzero l _) ▸ bk

theorem head_zero (h : Allowed (p::w)) : p=0 := by
  have a := h 0 (by simp)
  simp at a
  omega

theorem drop_safe (h : Allowed (0::w)) : Safe 4 w := by
  intro i m
  have e := allowed_good h i (List.mem_cons_of_mem 0 m)
  omega

theorem drop_allowed (h : Allowed (0::w)) : Allowed (lower 4 w) := by
  intro i e
  have l := e
  rw [lower_len] at l
  have a := h (i+1) (by simpa using l)
  simp only [List.getElem_cons_succ] at a
  simp only [lower,List.getElem_map,low]
  split_ifs <;>omega

theorem on_leaf (w : Word) : base ++ place leaf w = encode (0::w) := rfl

theorem reduce (h : Allowed (0::w)) (r : HasRankRaw (encode (0::w)) a)
    (t : HasRankRaw (encode (lower 4 w)) b) :
    a ≤ ω^b ∧ (0 ∉ w → a=ω^b) := by
  obtain ⟨z,zr,k,p⟩ := relative leaf_solid (drop_safe h) (drop_allowed h) t
  have d : z=a := hasRankRaw_unique zr.rank r
  simpa only [d,one_mul] using And.intro k p


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.rise_safe
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.rise_low
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.rise_nonzero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.action
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.drop_allowed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.reduce
