import LogicUnity.Lanes.AstraA8.CutAlternatives

/-! Two successive literal copies with the same lower cut.
The same external supplier is exposed at two different images. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {x y : Checked}

theorem Checked.no_back (sub : x.input<+:y.input) :
    ¬TransGen (StepR rawStep) y.input x.input := by
  intro back
  have reach := (below_rank y.test.valid y.test.clean y.test.ranked
    (.pre .self sub x.test.valid.starts)).2.2.2
  have loop := join_literal back reach
  have imp {P : Pat} (a : A P) : ¬TransGen (StepR rawStep) P P := by
    induction acc_transGen_iff.mpr a with
    | intro _ _ ih => exact fun e=>ih _ e a e
  exact imp y.test.ranked loop

theorem Checked.crop_switch {W : Pat} {t q : R}
    (l : Link x.op x.arg t W q) (hi : 3≤hd q)
    (a : Test (copyOp W q) (spanRows W q))
    (go : StepR rawStep ((copyOp W q).out (spanRows W q)) (W++[q]))
    (ctx : x.op.K<+:y.op.K)
    (cut : FromContext x y (copyOp W q) (spanRows W q))
    (sub : x.input<+:y.input) : Switch y x := by
  refine ⟨x,.refl,⟨t,W,q,_,_,_,l,.copy hi,a,go,List.prefix_refl _,?_,ctx,
    .inr cut⟩,Checked.no_back sub⟩
  rw [cut.2.2.2.2.2,Op.out,Op.out,List.map_take]
  rw [List.prefix_append_right_inj]; exact List.take_prefix ..

namespace Disagreement
def donor : R := ([5,7,8],1)
def blocker : R := ([3,4,5,6,8,9],3)
def front := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6]
def tape := front++[donor,blocker]
def first : R := ([5,6,7,8,9,10],2)
def second : R := ([7,9,10],1)

set_option maxRecDepth 5000 in
theorem different :
    ∃ x y : Checked, FixedCut y x ∧ Switch y x ∧
      x.op=copyOp tape first ∧ y.op=copyOp tape second ∧
      x.arg=[donor] ∧ y.arg=[donor,blocker] ∧
      Link x.op x.arg donor tape second ∧
      src donor≤x.op.H.length ∧ x.op.f (src donor)=7 ∧ y.op.f (src donor)=5 ∧
      A x.output ∧ A y.output := by
  have k : Valid tape := valid_iff_syntax.mpr (by decide)
  have ak := (ranked_iff_acc k).mp (colored_ranked (by decide))
  have s : Six (tape++[first]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  obtain ⟨v,g⟩ := copy_test k s.1 s.2.1 ak (by decide) (fits_of_copy s.1 (by decide) (by decide))
  have m : Six (tape++[second]) := six_step s g
  obtain ⟨u,h⟩ := copy_test k m.1 m.2.1 ak (by decide) (fits_of_copy m.1 (by decide) (by decide))
  let x : Checked := ⟨_,_,v,m⟩
  let y : Checked := ⟨_,_,u,six_step m h⟩
  have l : Link x.op x.arg donor tape second :=
    LowReturn.last_link (o:=copyOp tape first) (B:=[]) (t:=donor) v (by decide) ak
  have sub : x.input<+:y.input := ⟨[blocker],rfl⟩
  have sw : Switch y x := Checked.crop_switch l (by decide) u h (List.prefix_refl _)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ sub
  have ex : Exposed x := by
    refine ⟨⟨donor,by change donor∈[donor];simp,by change 5≤6;decide,
      by change ¬LowSource 7 7 3;unfold LowSource;decide⟩,?_⟩
    intro p _ _ light
    refine ⟨donor,by change donor∈[donor];simp,by change 5≤6;decide,?_⟩
    change ¬SmallExit p 7 7 3
    rintro (low|⟨rfl,_⟩)
    · unfold LowSource at low;omega
    exact (show ¬Light 7 tape by unfold Light LowSource;decide) light
  have ey : Exposed y := by
    refine ⟨⟨donor,by change donor∈[donor,blocker];simp,by change 5≤6;decide,
      by change ¬LowSource 5 5 3;unfold LowSource;decide⟩,?_⟩
    intro p _ _ light
    refine ⟨donor,by change donor∈[donor,blocker];simp,by change 5≤6;decide,?_⟩
    change ¬SmallExit p 5 5 3
    rintro (low|⟨rfl,_⟩)
    · unfold LowSource at low;omega
    exact (show ¬Light 5 tape by unfold Light LowSource;decide) light
  have ay : A x.output := (ranked_iff_acc m.1).mp (colored_ranked (by decide))
  exact ⟨x,y,⟨⟨.single sw,sub,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,
    sub,by change 1≤2;decide⟩,ex,ey,rfl,⟨[blocker],rfl⟩⟩,sw,rfl,rfl,rfl,rfl,l,
    l.2.1,rfl,rfl,ay,ay.inv h⟩

end Disagreement

#print axioms Checked.no_back
#print axioms Checked.crop_switch
#print axioms Disagreement.different
end LogicUnity.Lanes.AstraA8.Transform
