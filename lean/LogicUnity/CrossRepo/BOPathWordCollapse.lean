import LogicUnity.CrossRepo.BOPathWordInduction

/-!
# Projecting roots and links to the initial owner to one marker

All addresses in the new suffix are rebased to start at 3. Projection
commutes with the copy operation even when the pointers cross.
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


def low (d i : ℕ) : ℕ := if i<d then 0 else i-d+3

def lower (d : ℕ) (w : Word) : Word := w.map (low d)

def Safe (d : ℕ) (w : Word) : Prop := ∀ i∈w, i=0 ∨ i=3 ∨ d ≤ i

@[simp] theorem lower_len : (lower d w).length=w.length := List.length_map _

theorem lower_cat (d : ℕ) (s t : Word) :
    lower d (s++t) = lower d s ++ lower d t := List.map_append

theorem lower_snoc (d : ℕ) (w : Word) (i : ℕ) :
    lower d (w++[i]) = lower d w ++ [low d i] := lower_cat ..

theorem lower_cut (e : lower d w=s++t) :
    ∃ u v, w=u++v ∧ lower d u=s ∧ lower d v=t := by
  refine ⟨w.take s.length,w.drop s.length,(List.take_append_drop ..).symm,?_,?_⟩
  · unfold lower at *
    rw [List.map_take,e,List.take_left]
  unfold lower at *
  rw [List.map_drop,e,List.drop_left]

theorem lower_end (e : lower d w = s++[i]) :
    ∃ u p, w = u++[p] ∧ lower d u = s ∧ low d p = i := by
  rcases nil_or_snoc w with rfl|⟨u,p,rfl⟩
  · simp [lower] at e
  rw [lower_snoc] at e
  exact ⟨u,p,rfl,by simpa using congrArg List.dropLast e,
    by simpa using congrArg List.getLast? e⟩

theorem low_shift (d n k i : ℕ) :
    low d (sh (d+n) k i) = sh (n+3) k (low d i) := by
  simp only [low,sh]
  split_ifs <;> omega

theorem lower_blocks (d n k : ℕ) (w : Word) :
    lower d (RawPointerWords.blocks (d+n) w k) =
      RawPointerWords.blocks (n+3) (lower d w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawPointerWords.blocks,lower_cat,ih,RawPointerWords.blocks,lower_len]
    unfold lower
    rw [List.map_map,List.map_map]
    exact congrArg (_ ++ ·) (List.map_congr_left (fun i _ => low_shift d n _ i))

theorem safe_cat : Safe d (s++t) ↔ Safe d s ∧ Safe d t := by
  simp [Safe,or_imp,forall_and]

theorem Safe.good (l : 3≤d) (h : Safe d w) : Good w := by
  intro i m
  rcases h i m with z|rfl|v
  · exact .inl z
  · exact .inr le_rfl
  exact .inr (l.trans v)

theorem Safe.blocks (h : Safe d w) (n k : ℕ) :
    Safe d (RawPointerWords.blocks (d+n) w k) := by
  induction k with
  | zero => simp [Safe,RawPointerWords.blocks]
  | succ k ih =>
    rw [RawPointerWords.blocks,safe_cat]
    refine ⟨ih,?_⟩
    intro i m
    obtain ⟨p,f,rfl⟩ := List.mem_map.mp m
    have := h p f
    unfold sh;split <;>omega

theorem nozero_blocks (h : 0 ∉ w) (n k : ℕ) :
    0 ∉ RawPointerWords.blocks n w k := by
  induction k with
  | zero => simp [RawPointerWords.blocks]
  | succ k ih =>
    rw [RawPointerWords.blocks]
    intro e
    rcases List.mem_append.mp e with v|v
    · exact ih v
    obtain ⟨p,f,y⟩ := List.mem_map.mp v
    have : p ≠ 0 := by rintro rfl;exact h f
    unfold sh at y
    split at y <;>omega


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.lower_cut
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.lower_end
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.lower_blocks
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.Safe.blocks
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.nozero_blocks
