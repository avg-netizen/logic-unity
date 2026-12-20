import LogicUnity.CrossRepo.BOPathWordEstimate

/-!
# The relative rank theorem for arbitrary legal pointers

Fold all earlier links to slot 3 into roots and rebase the suffix.
Its new rank x gives an upper bound a·ω^x. Without literal root
markers in the suffix, that expression is the exact rank.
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


theorem Estimate.link (l : 3 < point D) {g : ℕ → O} (pos : 0<t.length)
    (z : Estimate D a (s++t) x)
    (c : ∀ m, Estimate D a (s++RawPointerWords.blocks (s.length+3) t (2^(m+1))) (g m)) :
    Estimate D a ((s++t)++[s.length+3]) (⨆ m, g m) := by
  intro w sw e
  obtain ⟨u,v,rfl,y,q⟩ := lower_link e
  have uv := (safe_cat.mp sw).1
  have ⟨su,sv⟩ := safe_cat.mp uv
  have lv : 0 < v.length := by rw [← lower_len (d:=point D),q]; exact pos
  obtain ⟨_,h,_⟩ := z uv (by rw [lower_cat,y,q])
  let seq (m : ℕ) := u++RawPointerWords.blocks (point D + u.length) v (2^(m+1))
  have at_m (m : ℕ) : ∃ b, Solid (place D (seq m)) b ∧ b ≤ a * ω^(g m) ∧
      (0 ∉ seq m → b = a * ω^(g m)) := by
    apply c m (v:=seq m) (safe_cat.mpr ⟨su,sv.blocks _ _⟩)
    have len : u.length=s.length := by simpa using congrArg List.length y
    dsimp only [seq]
    rw [lower_cat,y,lower_blocks,q,len]
  choose f hf lf eq using at_m
  refine ⟨_,internal l lv (sv.good l.le) h (f:=f) hf,?_⟩
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.mul_iSup]
  refine ⟨Ordinal.iSup_le fun m => (lf m).trans (Ordinal.le_iSup _ m),?_⟩
  intro nz
  have nz' : 0 ∉ u++v := fun r => nz (List.mem_append_left _ r)
  apply congrArg sSup
  apply congrArg Set.range
  funext m
  apply eq
  intro k
  rcases List.mem_append.mp k with r|r
  · exact nz' (List.mem_append_left _ r)
  exact nozero_blocks (fun o => nz' (List.mem_append_right _ o)) _ _ r

theorem estimate_closed (h : Solid D a) : Closed (Estimate D a) :=
  ⟨initial h,fun z => z.root,fun pos z c => z.link (point_gt h.pos) pos c⟩

theorem relative (h : Solid D a) (sv : Safe (point D) v)
    (ok : Allowed (lower (point D) v)) (r : HasRankRaw (encode (lower (point D) v)) x) :
    ∃ b, Solid (place D v) b ∧ b ≤ a * ω^x ∧ (0 ∉ v → b = a * ω^x) :=
  (estimate_closed h).all ok r sv rfl


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.Estimate.link
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.estimate_closed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.relative
