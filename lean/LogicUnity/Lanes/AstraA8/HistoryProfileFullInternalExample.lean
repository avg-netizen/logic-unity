import LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal
import LogicUnity.Lanes.AstraA8.HistoryProfileInternalExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.ArchivedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder

def lowBody : Pat := [([0,3,4],1),nodeRow 0 4]
def lowTag : R := ([0,3,4,5,6],2)
def limitTag : R := nodeRow 3 5

theorem archived_bases :
    Ren H.length K.length (fun _=>True) f ∧ ArchiveMap H K f (fun _=>True) ∧ Stable H ∧ Stable K := by
  have vH : Valid H := valid_iff_syntax.mpr (by decide)
  have ok := (SeamExample.valid_literal true).prefix (by decide : base<+:SeamExample.literalPrefix true)
    (List.prefix_append ..)
  exact ⟨shift_ren (by decide : 3 ≤ 3) 1,ArchiveMap.shift_prefix vH (by decide : H<+:K),
    RawStableFrontier.stable_prefix ok (SeamExample.stable_literal true) (by decide),
    RawStableFrontier.stable_prefix ok (SeamExample.stable_literal true) (by decide)⟩

theorem low_head_mirrors : Raw.case (H++lowBody++[lowTag])=.M ∧ hd lowTag=0 ∧
    ∃ D, M (H++lowBody++[lowTag])=some (H++D) ∧
      M (K++lowBody.map (mapRow f)++[mapRow f lowTag])=some (K++D.map (mapRow f)) := by
  obtain ⟨F,A,h,k⟩ := archived_bases
  have v : Valid (H++lowBody++[lowTag]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (K++lowBody.map (mapRow f)++[mapRow f lowTag]) := valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy_pos w (by decide) (by decide) (by decide)
  obtain ⟨D,run,copy,_,_⟩ := archived_internal_M_pos F A v w h k (fun _ _ _ _=>True.intro) (by decide) fit
  exact ⟨by decide,by decide,D,run,copy⟩

theorem internal_limit_all_indices (n : ℕ) :
    ∃ D, rawStep (H++lowBody++[limitTag]) n=some (H++D) ∧
      rawStep (K++lowBody.map (mapRow f)++[mapRow f limitTag]) n=some (K++D.map (mapRow f)) := by
  obtain ⟨F,A,_,_⟩ := archived_bases
  have v : Valid (H++lowBody++[([0,1,2,3,5,6],3)]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (K++lowBody.map (mapRow f)++[([0,1,2,f 3,f 5,f 6],3)]) :=
    valid_iff_syntax.mpr (by decide)
  obtain ⟨D,run,copy,_,_⟩ :=
    archived_internal_limit F A v w (fun _ _ _ _=>True.intro) (by decide : H.length<3) (n:=n)
  exact ⟨D,run,copy⟩

#print axioms low_head_mirrors
#print axioms internal_limit_all_indices
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.ArchivedExample
