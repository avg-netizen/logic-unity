import LogicUnity.CrossRepo.StableCeilingShift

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
# Completion outside the read interval preserves the exact M target
-/

def band (P : Pat) (i : ℕ) : ℕ :=
  let r := P.getD i ([],0)
  (inserted P (gapLo r) (gapHi r)).length

theorem band_eq (fit : i < P.length) :
    band P i = (inserted P (gapLo P[i]) (gapHi P[i])).length := by
  simp only [band,List.getD_eq_getElem _ _ fit]

theorem length_complete (fit : i < P.length) :
    (fullcomp P (i+1)).length = P.length + band P i := by
  rw [band_eq fit]
  exact full_length fit

theorem full_append (v : Valid Z) (fit : i < Z.length) (awake : suitable Z[i].1=true) (B : Pat) :
    fullcomp (Z++B) (i+1) = fullcomp Z (i+1) ++ B.map (mapRow (sh (i+2) (band Z i))) := by
  have eq : laterRow (i+1) (band Z i) = mapRow (sh (i+2) (band Z i)) := by
    funext t
    unfold laterRow mapRow
    rw [bump_eq]
  rw [←eq,band_eq fit]
  exact fullcomp_append v fit awake

theorem map_low (u : RowAt j r) (l : j < i+1) (d : ℕ) : mapRow (sh (i+2) d) r = r := by
  rw [mapRow]
  have e : r.1.map (sh (i+2) d) = r.1 := by
    apply List.map_congr_left (g:=id) (l:=r.1) ?_ |>.trans (List.map_id _)
    intro x hx
    have := u.entry_le hx
    exact if_pos (by omega)
  simp only [e]

theorem get_earlier (fit : j < P.length) (lo : j < i) :
    ∃ b : j < (fullcomp P (i+1)).length, (fullcomp P (i+1))[j] = P[j] := by
  have mem : j < (P.take i).length := by simp [lo,fit]
  have e := (fullcomp_keeps_before P i).getElem mem
  exact ⟨_, e.symm.trans (List.getElem_take ..)⟩

theorem get_later (fit : j < P.length) (lo : i < j) :
    ∃ b : j+band P i < (fullcomp P (i+1)).length,
      (fullcomp P (i+1))[j+band P i] = mapRow (sh (i+2) (band P i)) P[j] := by
  rw [band_eq (lo.trans fit)]
  obtain ⟨a,b⟩ := later_fullcomp lo fit
  rw [laterRow,bump_eq] at b
  exact ⟨a,b⟩

theorem span_len (u : RowAt (Z.length+1) t) (lo : 0 < cutLo t) :
    (spanRows Z t).length = cutHi t-cutLo t := by
  have := cuts u
  rw [spanRows,List.length_take,List.length_drop]
  omega

theorem span_position (v : Valid Z) (u : RowAt (Z.length+1) t) (lo : 0 < cutLo t)
    (fit : i < Z.length) (side : Outside (i+2) t) :
    spanRows (fullcomp Z (i+1)) (mapRow (sh (i+2) (band Z i)) t) =
      (spanRows Z t).map (mapRow (sh (i+2) (band Z i))) := by
  let f := sh (i+2) (band Z i)
  let t' := mapRow f t
  let Z' := fullcomp Z (i+1)
  have len : Z'.length = Z.length + band Z i := length_complete fit
  obtain ⟨a,b⟩ := shifted_cuts u (i+2) (band Z i)
  change cutLo t'=f (cutLo t) at a
  change cutHi t'=f (cutHi t) at b
  have bd := cuts u
  unfold Outside at side
  have width : (spanRows Z' t').length = (spanRows Z t).length := by
    rw [span_len u lo,spanRows,List.length_take,List.length_drop,a,b,len]
    simp only [f,sh]
    split_ifs <;> omega
  apply List.ext_getElem (by rw [List.length_map]; exact width)
  intro k l r
  have hk : k < (spanRows Z t).length := by simpa only [List.length_map] using r
  have bound : k < cutHi t - cutLo t := by rwa [span_len u lo] at hk
  obtain ⟨j,hz⟩ := span_get k hk
  change k < (spanRows Z' t').length at l
  obtain ⟨j',hz'⟩ := span_get k l
  change (spanRows Z' t')[k] = (List.map (mapRow f) (spanRows Z t))[k]
  rw [hz',List.getElem_map,hz]
  rcases side with left|right
  · have eq : cutLo t'-1+k = cutLo t-1+k+band Z i := by
      rw [a,show f (cutLo t) = cutLo t + band Z i from if_neg (by omega)]
      omega
    obtain ⟨_,e⟩ := get_later (i:=i) j (by omega)
    exact (getElem_congr (Eq.refl Z') eq j').trans e
  · have eq : cutLo t'-1+k = cutLo t-1+k := by
      rw [a,show f (cutLo t) = cutLo t from if_pos (by omega)]
    obtain ⟨_,e⟩ := get_earlier (i:=i) j (by omega)
    exact (getElem_congr (Eq.refl Z') eq j').trans (e.trans
      (map_low (v.rows _ j) (i:=i) (by omega) (band Z i)).symm)

theorem lift_copy_outside (v : Valid (Z++[t])) (len : 2 ≤ Z.length)
    (fit : i < Z.length) (awake : suitable Z[i].1=true) (side : Outside (i+2) t)
    (cp : copied (Z++[t]) = some B) :
    copied (fullcomp (Z++[t]) (i+1)) = some (fullcomp B (i+1)) := by
  have u := rowAt_last v
  have vc := fullcomp_post v (k:=i) (by simp;omega)
    (by rwa [List.getElem_append_left fit])
  have lo := span_positive cp
  have vz : Valid Z := by
    have g := v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at g
  let f := sh (i+2) (band Z i)
  have lt : 0 < cutLo (mapRow f t) := by
    rw [(shifted_cuts u _ _).1]
    exact lt_of_le_of_lt (Nat.zero_le _) (shift_mono _ _ lo)
  have g := vc.1
  rw [full_append vz fit awake,List.map_singleton] at g ⊢
  rw [span_copy g (by rw [length_complete fit];omega) lt,
    span_position vz u lo fit side,
    opt_shift (mapRow f) (mapRow f) _ _ _ (remap_shift u lo (by omega) side (band Z i))]
  rw [span_copy v len lo] at cp
  obtain ⟨D,e,rfl⟩ := Option.map_eq_some_iff.mp cp
  rw [e,full_append vz fit awake]
  rfl

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.span_position
#print axioms LogicUnity.CrossRepo.StableCeiling.lift_copy_outside

