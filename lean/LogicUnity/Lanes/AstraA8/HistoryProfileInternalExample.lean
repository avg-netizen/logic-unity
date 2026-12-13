import LogicUnity.Lanes.AstraA8.HistoryProfileInternalAccess
import LogicUnity.Lanes.AstraA8.HistoryProfileArchiveExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.ArchivedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open SeamExample

def H : Pat := base
def K : Pat := base++[nodeRow 0 3]
def B : Pat :=
  [nodeRow 0 3,nodeRow 3 4,([0,2,3,5,6],2),nodeRow 0 6,nodeRow 4 7,nodeRow 0 8]
def f : ℕ→ℕ := sh 3 1

theorem live_completion :
    ∃ D, D.length=9 ∧ M (H++B++[literalTag])=some (H++D) ∧
      M (K++B.map (mapRow f)++[mapRow f literalTag])=some (K++D.map (mapRow f)) ∧
      ArchiveMap (H++D) (K++D.map (mapRow f)) f (fun _=>True) := by
  have Hvalid : Valid H := valid_iff_syntax.mpr (by decide)
  have W := (valid_literal true).prefix (by decide : base<+:literalPrefix true) (List.prefix_append ..)
  have stable := stable_literal true
  have a : Stable H := RawStableFrontier.stable_prefix W stable (by decide)
  have b : Stable K := RawStableFrontier.stable_prefix W stable (by decide)
  have F : Ren H.length K.length (fun _=>True) f := shift_ren (by decide : 3 ≤ 3) 1
  have A : ArchiveMap H K f (fun _=>True) :=
    ArchiveMap.shift_prefix Hvalid (by decide : H<+:K)
  have v : Valid (H++B++[literalTag]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (K++B.map (mapRow f)++[mapRow f literalTag]) :=
    valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy w (by decide) (by decide)
  have on : OnRows (fun _=>True) (B++[literalTag]) := fun _ _ _ _=>True.intro
  obtain ⟨D,native,shifted,archive,_⟩ := archived_internal_M F A v w a b on
    (by decide) (by decide) fit
  refine ⟨D,?_,native,shifted,archive⟩
  have e := literal_completion_changes.2.2.2.2
  change (M (H++B++[literalTag])).map List.length=some 11 at e
  rw [native,Option.map_some,Option.some.injEq,List.length_append] at e
  change 2+D.length=11 at e
  omega

#print axioms live_completion
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.ArchivedExample
