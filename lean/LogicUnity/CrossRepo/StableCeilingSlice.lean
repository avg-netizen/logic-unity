import LogicUnity.CrossRepo.StableCeilingBlock

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

open RawReplicaCompletion
variable {u v w z c l b q : ℕ} {S T : Row} {Y C A : Pat}

/-!
# Reading an interval with one completed row

All rows of a paired interval transform together when the two
insertion chains correspond under the partial application.
-/

theorem sort_reverse (descending : S.Pairwise (· > ·)) :
    S.insertionSort (· ≤ ·) = S.reverse := by
  have g : (S.insertionSort (· ≤ ·)).Perm S.reverse :=
    (List.perm_insertionSort ..).trans (List.reverse_perm _).symm
  exact g.eq_of_pairwise' (List.pairwise_insertionSort ..)
    (List.pairwise_reverse.mpr (descending.imp fun e => le_of_lt e))

def patch (U B : Pat) (j : ℕ) (s : Row × ℕ) (S : Row) : Pat :=
  B.take j ++ compBlock s (U.length+j+1) S ++
    (B.drop (j+1)).map (mapRow (sh (U.length+j+2) S.length))

theorem patch_length (U : Pat) (fit : j < B.length) (s : Row × ℕ) (S : Row) :
    (patch U B j s S).length = B.length+S.length := by
  simp only [patch,List.length_append,List.length_take,comp_block_length,
    List.length_map,List.length_drop]
  omega

theorem tail_row (U : Pat) (fit : j < B.length) :
    (U++B)[U.length+j]'(by simp [fit]) = B[j] := by
  simp

theorem patch_spec (v : Valid (U++B)) (fit : j < B.length)
    (e : S = inserted (U++B) (gapLo B[j]) (gapHi B[j])) (live : S ≠ []) :
    fullcomp (U++B) (U.length+j+1) = U ++ patch U B j B[j] S.reverse := by
  have ix : U.length+j < (U++B).length := by simp [fit]
  have atJ : (U++B)[U.length+j]? = some B[j] := by
    rw [List.getElem?_eq_getElem ix,tail_row _ fit]
  have eq : fullcomp (U++B) (U.length+j+1) = comp (U++B) (U.length+j+1) S := by
    rw [fullcomp,Nat.add_sub_cancel,atJ,e]
    rfl
  have row : RowAt (U.length+j+1) B[j] := (tail_row U fit) ▸ v.rows _ ix
  have b : gapHi B[j] ≤ (U++B).length := by
    have h := row.step_fits
    have mem : gapHi B[j] ∈ B[j].1 := by
      rw [gapHi,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have l := row.entry_le mem
    have bound := row.increasing
    have endAt := row.next
    have a : gapHi B[j] ≤ fromEnd B[j].1 2 := by
      rw [fromEnd,gapHi,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
      rcases (show B[j].2 ≤ B[j].1.length-2 by omega).eq_or_lt with q|q
      · exact le_of_eq (getElem_congr (Eq.refl B[j].1) q _)
      exact le_of_lt (List.pairwise_iff_getElem.mp bound _ _ _ _ q)
    rw [row.own] at a;omega
  have ds : S.Pairwise (· > ·) := e.symm ▸ (inserted_desc v (lo:=gapLo B[j]) b).1
  have a : (U++B).take (U.length+j) = U++B.take j := by
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have d : (U++B).drop (U.length+j+1) = B.drop (j+1) := by
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append, Nat.add_assoc,
      Nat.add_sub_cancel_left]
  have same : laterRow (U.length+j+1) S.reverse.length =
      mapRow (sh (U.length+j+2) S.reverse.length) := by
    funext r; unfold laterRow mapRow;rw [bump_eq]
  rw [eq,splice_relation _ atJ live,sort_reverse ds,splice,a,d,same,patch]
  simp only [List.append_assoc]

theorem paired_patch (v : Valid (U++B)) (tag : RowAt (Z.length+1) t)
    (low : cutLo t=U.length+1) (high : cutHi t=(U++B).length+1)
    (g : List.Forall₂ (Reads t) B D) (fit : j < B.length) (img : j < D.length)
    (awake : suitable B[j].1=true) (e : List.Forall₂ (Writes t) S T)
    (names : ∀ x ∈ S, x < U.length+j+1) :
    let f := sh (U.length+j+2) S.length
    List.Forall₂ (Reads (mapRow f t)) (patch U B j B[j] S)
      ((patch Z D j D[j] T).map (mapRow f)) := by
  intro f
  have u : RowAt (U.length+j+1) B[j] := (tail_row U fit) ▸ v.rows _ (by simp [fit])
  have bd : U.length+j+2 ≤ cutHi t := by rw [high,List.length_append];omega
  have bt : cutLo t < U.length+j+2 := by omega
  rw [patch,patch,List.map_append,List.map_append]
  apply pair_append
  · apply pair_append
    · apply List.forall₂_map_right_iff.mpr
      refine pair_imp (List.forall₂_take _ g) ?_
      intro s m r read
      apply read.early tag bt bd
      obtain ⟨z,l,h⟩ := List.getElem_of_mem m
      have zz : z < j := by rw [List.length_take] at l;omega
      have fz := zz.trans fit
      have row : RowAt (U.length+z+1) s := by
        rw [List.getElem_take] at h
        rw [←h,←tail_row U fz]
        exact v.rows _ _
      intro x hx
      have := row.entry_le hx
      omega
    · have read : Reads t B[j] D[j] := g.get fit img
      have eq := read.block e tag (by omega) bd u awake names
      have count : Z.length+1+(U.length+j+1)-cutLo t = Z.length+j+1 := by omega
      rw [count] at eq
      exact eq
  · rw [←e.length_eq]
    simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    refine List.Forall₂.imp (fun s r g => ?_) (List.forall₂_drop _ g)
    have h := g.late tag bt bd S.length
    rw [show Z.length+1+(U.length+j+2)-cutLo t=Z.length+j+2 by omega] at h
    exact h

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.patch_spec
#print axioms LogicUnity.CrossRepo.StableCeiling.paired_patch

