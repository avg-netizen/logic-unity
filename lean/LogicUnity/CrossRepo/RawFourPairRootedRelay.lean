import LogicUnity.CrossRepo.RawFourPairRelay
import LogicUnity.Lanes.AstraA7.OrbitRootedTwelve
import LogicUnity.Lanes.AstraA7.OrbitRootedNine

/-! The W12 objection at A-R947 is discharged by the
actual older rooted world. There is no assumed compatible
read and no literal snapshot of the varying older packet. -/
namespace LogicUnity.CrossRepo.RawFourPairRootedRelay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawStableFrontier RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open RawFourPairFixture RawFourPairRelay RawTransplantShape

def oldStack : StackMark := ⟨.start,[11,7,3],by decide,by decide⟩
noncomputable def deck20 : Deck := rootStackDeck oldStack (h:=15) (b:=19) (c:=20)
  (by decide) (by decide) (by decide)
noncomputable def site20 : Site := .up deck20

theorem old_ordinary_view : View donorWorld firstDonor rootStackWorld oldStack :=
  StackMark.root_donor_view rfl ⟨[11],rfl⟩

noncomputable def mark21 : DonorMark := ⟨⟨site20,21,by change 20<21;decide⟩,22,by decide⟩
noncomputable def deck27 : Deck := donorDeck mark21 (h:=23) (b:=26) (c:=27)
  (by decide) (by decide) (by decide)
noncomputable def site27 : Site := .up deck27

theorem row20_anchor : AnchorRich site20 [openingFace] :=
  anchor_rich_from_projected_face root_stack_per firstDonor.mark
    ((donor_forget firstDonor).trans old_ordinary_view)
    (i:=15) (j:=19) (k:=20) (by decide) (by decide) (by decide)

theorem width10_root_action : Anchored.Allows (rooted 0) site20 [] 21 [firstReplay] :=
  projected_donor_frame (z:=deck20) firstDonor (old_ordinary_view.trans (visit_view root_stack_per oldStack [])) 21

theorem width12_root_action : Anchored.Allows (rooted 1) site20 [21] 22 [widerReplay] :=
  rooted_w12 (H:=[]) (a:=3) (i:=7) (j:=11) (X:=oldStack) rfl

theorem relayed_child (n : ℕ) : Red donorWorld mark21 23 26
    ((first4.take 64).drop 25++copies 65 [sAt 41 65] n) := by
  have k : Ready site27 ([faceRow site20 21 23 26 27]++relayEnding site27 (capTen site20 21 22 23 26 27 28) n) :=
    relay_ending_ready (donor_face_anchor mark21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide))
      (donor_wide_frame mark21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide) 28) n
  have k' := reflect_red donor_per mark21
    (k _ rfl (donor_deck_node mark21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide)))
  change Red donorWorld mark21 23 26
    ([rowNode site20 23 26]++([faceRow site20 21 23 26 27]++relayEnding site27 (capTen site20 21 22 23 26 27 28) n)) at k'
  rw [relay_with_stripes] at k'
  have tail : ([rowNode site20 23 26]++([faceRow site20 21 23 26 27]++
      (relayEnding site27 (capTen site20 21 22 23 26 27 28) 0 ++ copies 65 [sAt 41 65] n))) =
      (first4.take 64).drop 25 ++ copies 65 [sAt 41 65] n := by
    rw [←List.append_assoc [faceRow site20 21 23 26 27],←List.append_assoc [rowNode site20 23 26]]
    rfl
  exact tail ▸ k'

theorem ready_at_first_face (n : ℕ) :
    Ready site20 ((first4.take 64).drop 19++copies 65 [sAt 41 65] n) := by
  have l1 : rooted 1 site20 [21] [openingFace,firstReplay] :=
    ⟨by change 20<21;decide,by simp,_,_,rfl,rfl,⟨rfl,row20_anchor⟩,
      width10_root_action,⟨firstReplay,[],rfl,by change 3≤10;decide,rfl⟩⟩
  have l2 : rooted 2 site20 [22,21] [openingFace,firstReplay,widerReplay] :=
    ⟨by change 20<22;decide,by decide,_,_,rfl,rfl,l1,width12_root_action,
      ⟨widerReplay,[],rfl,by change 3≤12;decide,rfl⟩⟩
  have ret := relayed_child n _ root_donor_rules [openingFace,firstReplay,widerReplay]
    relayFrame (by decide) (by decide) (by decide) l2 (rooted_frame_nine site20 21 22 23)
  change Ready site20 ([openingFace,firstReplay,widerReplay]++relayFrame++
     ((first4.take 64).drop 25++copies 65 [sAt 41 65] n)) at ret
  have eq : [openingFace,firstReplay,widerReplay]++relayFrame++(first4.take 64).drop 25 =
      (first4.take 64).drop 19 := rfl
  rwa [←List.append_assoc,eq] at ret

theorem red_at_outer_frame (n : ℕ) : OnRootStack oldStack 15 19
    ((first4.take 64).drop 18++copies 65 [sAt 41 65] n) := by
  have node : Block deck20.M.world deck20.x 15 19 [rowNode .start 15 19] :=
    ((root_stack_forget oldStack).trans (visit_view root_stack_per oldStack [])).block
      (site_node .start 15 19)
  have rd := ready_at_first_face n _ rfl node
  change Red (sample root_stack_per oldStack).world [] 15 19
    ([rowNode .start 15 19]++((first4.take 64).drop 19++copies 65 [sAt 41 65] n)) at rd
  have eq : [rowNode .start 15 19]++(first4.take 64).drop 19=(first4.take 64).drop 18 := rfl
  rw [←List.append_assoc,eq] at rd
  exact reflect_root_stack rd

#print axioms red_at_outer_frame
end LogicUnity.CrossRepo.RawFourPairRootedRelay
