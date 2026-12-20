import LogicUnity.CrossRepo.StableCeilingAvoid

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

/-!
# Completing an affine interval and its image

An insertion in the read interval is matched by the insertion in
its affine image, followed by the same source completion.
-/

theorem stretch_twice (cut : U.length ≤ i) (fit : i < Z.length) (d : ℕ) :
    mapRow (sh (i+2) d) ∘ mapRow (sh (U.length+1) (Z.length-U.length)) =
      mapRow (sh (U.length+1) (Z.length+d-U.length)) := by
  funext r
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,sh]
  split_ifs <;> omega

def paste (Z U B : Pat) : Pat := Z ++ B.map (mapRow (sh (U.length+1) (Z.length-U.length)))

theorem paste_step (v : Valid Z) (src : Valid (U++B)) (keep : U++B <+: Z)
    (fit : j < B.length) (awake : suitable B[j].1=true) :
    let i := U.length+j
    let D := (fullcomp (U++B) (i+1)).drop U.length
    Normalizes (paste Z U B) (paste (fullcomp Z (i+1)) U D) := by
  intro i D
  have small : i < (U++B).length := by simp [i,fit]
  have a : suitable (U++B)[i].1 = true := by
    simp only [i,List.getElem_append_right (by omega : U.length≤U.length+j),Nat.add_sub_cancel_left]
    exact awake
  have fit' := small.trans_le keep.length_le
  have awake' : suitable Z[i].1=true := by rw [keep.getElem small] at a;exact a
  have keepU : U <+: Z := (List.prefix_append ..).trans keep
  have g : Normalizes (paste Z U B) (paste Z U D) := by
    have k : Z.length+j < (paste Z U B).length := by simp [paste,fit]
    have h : suitable (paste Z U B)[Z.length+j].1 = true := by
      have e := replica_source (U:=U) (X:=Z) fit
      change (paste Z U B)[Z.length+j] = _ at e
      rw [e]
      simpa only [mapRow,suitable,List.length_map] using awake
    have w := CompleteStep.atRow (P:=paste Z U B) _ k h
    have eq : fullcomp (paste Z U B) (Z.length+j+1) = paste Z U D :=
      replica_step src keepU fit awake
    rw [eq] at w
    exact .single w
  have k : i < (paste Z U D).length := by simp only [paste,List.length_append];omega
  have h : suitable (paste Z U D)[i].1 = true := by
    simp only [paste,List.getElem_append_left fit']
    exact awake'
  have w := CompleteStep.atRow (P:=paste Z U D) _ k h
  have eq : fullcomp (paste Z U D) (i+1) = paste (fullcomp Z (i+1)) U D := by
    unfold paste
    rw [full_append v fit' awake',List.map_map,stretch_twice (U:=U) (by unfold i;omega) fit',
      length_complete fit']
  rw [eq] at w
  exact g.tail w

theorem span_between (pre : U++B <+: Z) (low : cutLo t=U.length+1)
    (high : cutHi t=(U++B).length+1) : spanRows Z t = B := by
  obtain ⟨D,rfl⟩ := pre
  rw [spanRows,low,high,Nat.add_sub_cancel,List.length_append,List.append_assoc,List.drop_left]
  rw [show U.length+B.length+1-(U.length+1)=B.length by omega,List.take_left]

theorem span_parts (u : RowAt (Z.length+1) t) (lo : 0 < cutLo t) :
    ∃ U, U++spanRows Z t <+: Z ∧ cutLo t=U.length+1 ∧
      cutHi t=(U++spanRows Z t).length+1 := by
  have bd := cuts u
  refine ⟨Z.take (cutLo t-1),?_,?_,?_⟩
  · unfold spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  · rw [List.length_take];omega
  · rw [List.length_append,List.length_take,span_len u lo];omega

theorem full_band_prefix (v : Valid P) (p : P <+: Z) (fit : i < P.length)
    (awake : suitable P[i].1=true) :
    fullcomp P (i+1) <+: fullcomp Z (i+1) ∧ band P i = band Z i := by
  obtain ⟨D,rfl⟩ := p
  have e := full_append v fit awake D
  refine ⟨e.symm ▸ (List.prefix_append ..),?_⟩
  have h := congrArg List.length e
  rw [length_complete (i:=i) (by simp;omega),List.length_append,List.length_append,
    List.length_map,length_complete fit] at h
  omega

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.paste_step
#print axioms LogicUnity.CrossRepo.StableCeiling.span_parts
#print axioms LogicUnity.CrossRepo.StableCeiling.full_band_prefix

