import LogicUnity.CrossRepo.StableCeilingTwin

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

/-!
# Every earlier defect of a critical M call forces a moved name
-/

theorem copied_paste (v : Valid (Z++[t])) (pre : U++B <+: Z) (low : cutLo t=U.length+1)
    (high : cutHi t=(U++B).length+1) (cut : 3 ≤ cutLo t)
    (o : Omits (t.1.headD 0) (U.length+1) B) :
    copied (Z++[t]) = some (paste Z U B) := by
  have eq := span_between pre low high
  have aff : Omits (t.1.headD 0) (cutLo t) (spanRows Z t) := by rw [eq,low];exact o
  rw [copied_affine v cut aff,child,eq,low,Nat.add_sub_add_right]
  rfl

theorem lift_inside (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (pre : U++B <+: Z) (low : cutLo t=U.length+1) (high : cutHi t=(U++B).length+1)
    (cut : 3 ≤ cutLo t) (o : Omits (t.1.headD 0) (U.length+1) B)
    (fit : j < B.length) (awake : suitable B[j].1=true)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q) :
    let i := U.length+j
    Raw.case (fullcomp (Z++[t]) (i+1)) = .M ∧ M (fullcomp (Z++[t]) (i+1))=some Q := by
  intro i
  have vz : Valid Z := by
    have h := v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at h
  have vu : Valid (U++B) := vz.prefix (List.prefix_of_prefix_length_le vz.starts pre
    (by simp [base];omega)) pre
  have small : i < (U++B).length := by simp [i,fit]
  have a : suitable (U++B)[i].1 = true := by
    simp only [i,List.getElem_append_right (by omega : U.length≤U.length+j),Nat.add_sub_cancel_left]
    exact awake
  have fit' := small.trans_le pre.length_le
  have awake' : suitable Z[i].1=true := by rw [pre.getElem small] at a;exact a
  let W := fullcomp (U++B) (i+1)
  let D := W.drop U.length
  let X := fullcomp Z (i+1)
  let r := mapRow (sh (i+2) (band Z i)) t
  have e : fullcomp (Z++[t]) (i+1) = X++[r] := by
    rw [full_append vz fit' awake',List.map_singleton]
  have vx : Valid (X++[r]) := e ▸ (fullcomp_post v (k:=i) (by simp;omega)
    (by rwa [List.getElem_append_left fit'])).1
  have uw : U <+: W := by
    have h := (List.prefix_append U B).take i
    rw [List.take_of_length_le (by unfold i;omega : U.length ≤ i)] at h
    exact h.trans (fullcomp_keeps_before _ _)
  have eq : U++D = W := by
    unfold D
    exact (congrArg (· ++ W.drop U.length) (List.prefix_iff_eq_take.mp uw)).trans
      (List.take_append_drop ..)
  obtain ⟨kw,d⟩ := full_band_prefix vu pre small a
  have k : U++D <+: X := eq.symm ▸ kw
  have l : cutLo r = U.length+1 := by
    rw [(shifted_cuts (rowAt_last v) _ _).1,low]
    exact if_pos (by unfold i;omega)
  have h : cutHi r = (U++D).length+1 := by
    rw [(shifted_cuts (rowAt_last v) _ _).2,high,eq]
    unfold W
    rw [length_complete small,d,sh,if_neg (by omega)]
    omega
  have tag := (rowAt_last v).nontrivial
  have head : r.1.headD 0 = t.1.headD 0 := by
    have b := (head_le_cut (rowAt_last v).increasing (rowAt_last v).step_fits)
    change t.1.headD 0 ≤ cutLo t at b
    change (t.1.map _).headD 0 = _
    rw [head_getD,map_getD _ _ (by omega),←head_getD]
    exact if_pos (by unfold i;omega)
  have ok : Omits (r.1.headD 0) (U.length+1) D := by
    rw [head]
    exact o.complete vu fit awake
  have cp := copied_paste v pre low high cut o
  have cp' := copied_paste vx k l h (by omega) ok
  have w : copied (fullcomp (Z++[t]) (i+1)) = some (paste X U D) := by rw [e];exact cp'
  rw [M,cp,Option.map_some] at out
  have same : canonical (paste Z U B) = Q := Option.some.inj out
  rw [←same]
  exact lift_target v len fit' awake' c cp w (paste_step vz vu pre fit awake)

theorem Critical.stable_of_affine (hit : Critical Z t Q) (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (c : Raw.case (Z++[t])=.M) (out : M (Z++[t])=some Q)
    (aff : Affine (Z++[t])) : Stable Z := by
  have vz : Valid Z := by
    have h := v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at h
  apply to_stable vz
  intro i _ fit
  by_contra bad
  obtain ⟨left,right⟩ := hit.in_read v len c out fit bad
  obtain ⟨cut,o⟩ := (affine_snoc v).mp aff
  obtain ⟨U,pre,low,high⟩ := span_parts (rowAt_last v) (by omega)
  let B := spanRows Z t
  let j := i-U.length
  have e : i = U.length+j := by unfold j;omega
  have b : j < B.length := by rw [List.length_append] at high;unfold j B;omega
  have eq : B[j] = Z[i] := by
    have atB : U.length+j < (U++B).length := by simp [b]
    have h := pre.getElem atB
    simp only [List.getElem_append_right (by omega : U.length ≤ U.length+j),Nat.add_sub_cancel_left] at h
    exact h.trans (getElem_congr (Eq.refl Z) e.symm (by omega))
  rw [ReadyAt,List.getD_eq_getElem _ _ fit] at bad
  push Not at bad
  obtain ⟨awake,n⟩ := bad
  have live : 0 < band Z i := by rw [band_eq fit];exact List.length_pos_of_ne_nil n
  apply hit i fit awake live
  rw [e]
  rw [low] at o
  exact lift_inside v len pre low high cut o b (by rw [eq];exact awake) c out

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.lift_inside
#print axioms LogicUnity.CrossRepo.StableCeiling.Critical.stable_of_affine

