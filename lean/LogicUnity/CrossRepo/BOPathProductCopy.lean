import LogicUnity.CrossRepo.BOPathProductRemap

/-!
# Copying beyond the first owner

The copy identities of RawFrozenSuffixCopy use a cut after the base.
Here we freeze the first owner as well. Failure also transports.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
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

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


@[simp] theorem stem_len : stem.length=3 := rfl

theorem lay_snoc : lay pivot U (V++[t])=lay pivot U V++[mapRow (jump pivot U.length) t] := by
  simp [lay,relabel]

theorem span_place {H U V : Pat} {t : Row×ℕ} (fit : t.2+2≤ t.1.length)
    (len : H.length=3) (lo : 4≤ cutLo t) (cd : cutLo t≤ cutHi t) :
    spanRows (H++U++V.map (mapRow (jump pivot U.length)))
        (mapRow (jump pivot U.length) t)=
      (spanRows (H++V) t).map (mapRow (jump pivot U.length)) := by
  have cτ : cutLo (mapRow (jump pivot U.length) t)=cutLo t+U.length := by
    change fromEnd (t.1.map (jump pivot U.length)) (t.2+2)=_
    rw [fromEnd_map _ _ (by omega) fit]
    exact raised _ _ lo
  have dτ : cutHi (mapRow (jump pivot U.length) t)=cutHi t+U.length := by
    change fromEnd (t.1.map (jump pivot U.length)) (t.2+1)=_
    rw [fromEnd_map _ _ (by omega) (by omega)]
    exact raised _ _ (lo.trans cd)
  unfold spanRows
  rw [cτ,dτ]
  have e1 : (H++U++V.map (mapRow (jump pivot U.length))).drop (cutLo t+U.length-1)=
      (V.map (mapRow (jump pivot U.length))).drop (cutLo t-1-H.length) := by
    rw [List.drop_append,List.drop_of_length_le (by simp; omega),List.nil_append]
    congr 1
    simp; omega
  have e2 : (H++V).drop (cutLo t-1)=V.drop (cutLo t-1-H.length) := by
    rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append]
  rw [e1,e2,List.map_take,List.map_drop]
  congr 1
  omega

def body (V : Pat) (t : Row×ℕ) : Option Pat := optMap (remap t) (spanRows (stem++V) t)

private theorem copy_positive {Z : Pat} {t : Row×ℕ} (v : Valid (Z++[t]))
    (h : 0<cutLo t) (len : 2≤Z.length) :
    copied (Z++[t])=(optMap (remap t) (spanRows Z t)).map (Z++·) := by
  have u := rowAt_last v
  have b := cuts u
  have fit := u.step_fits
  obtain ⟨a,l⟩ := t
  rw [copied_concat (by omega)]
  change (if a.length<l+2 ∨ cutLo (a,l)<1 then none else
    (optMap (remap (a,l)) (spanRows (Z++[(a,l)]) (a,l))).map ((Z++[(a,l)]).dropLast++·))=_
  change l+2≤a.length at fit
  rw [if_neg (by omega),span_snoc (by omega) b.1 b.2,List.dropLast_concat]

theorem copy_stem (v : Valid (stem++V++[t])) (lo : 4 ≤ cutLo t) :
    copied (stem++V++[t])=(body V t).map (stem++V++·) :=
  copy_positive v (by omega) (by simp;omega)

theorem copy_lay (u : Valid (stem++U)) (v : Valid (stem++V++[t])) (lo : 4 ≤ cutLo t) :
    copied (lay pivot U V++[mapRow (jump pivot U.length) t])=
      (body V t).map (fun W=>lay pivot U (V++W)) := by
  let d := U.length
  let f := jump pivot d
  have z := rowAt_last v
  have sp : spanRows (lay pivot U V) (mapRow f t)=(spanRows (stem++V) t).map (mapRow f) :=
    span_place (H:=stem) (U:=U) (V:=V) z.step_fits rfl lo (cuts z).1.le
  have mv := lay_valid (pivot:=pivot) u (V:=V++[t]) (by rwa [←List.append_assoc])
  rw [lay_snoc] at mv
  have hh : 0 < cutLo (mapRow f t) := by
    change 0 < fromEnd (t.1.map f) (t.2+2)
    rw [fromEnd_map f t.1 (by omega) z.step_fits]
    change 0 < jump pivot d (cutLo t)
    rw [raised _ _ lo]
    omega
  have len : 2≤(lay pivot U V).length := by simp [lay];omega
  rw [copy_positive mv hh len,sp,map_options (mapRow f) (mapRow f) _ _ _ (fun s _=>remap_shift (pivot:=pivot) z lo d s)]
  unfold body
  rw [Option.map_map]
  simp only [Function.comp_def,lay,relabel,List.map_append,List.append_assoc,f,d]


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_snoc
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.lay_valid
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_stem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.copy_lay

