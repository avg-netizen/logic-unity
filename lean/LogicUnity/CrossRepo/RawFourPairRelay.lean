import LogicUnity.CrossRepo.RawTransplantShape
import LogicUnity.CrossRepo.RawFourPairFixture

/-! Feed every four-pair stripe child through the whole
late relay, all the way to the early width-eight face.
Only the earlier (wider) receiver action is left as input. -/
namespace LogicUnity.CrossRepo.RawFourPairRelay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawStableFrontier RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open RawFourPairFixture RawTransplantShape

def firstDonor : DonorMark := ⟨⟨.start,3,by decide⟩,7,by decide⟩
noncomputable def d20 : Deck := donorDeck firstDonor (h:=15) (b:=19) (c:=20)
  (by decide) (by decide) (by decide)
noncomputable def l20 : Site := .up d20
noncomputable def x21 : DonorMark := ⟨⟨l20,21,by change 20<21;decide⟩,22,by decide⟩
noncomputable def d27 : Deck := donorDeck x21 (h:=23) (b:=26) (c:=27)
  (by decide) (by decide) (by decide)
noncomputable def l27 : Site := .up d27
noncomputable def openingFace : R := faceRow firstDonor.mark.site 3 15 19 20
noncomputable def firstReplay : R := capTen firstDonor.mark.site 3 7 15 19 20 21
noncomputable def widerReplay : R := ([0,1,2,3,7,11,15,19,20,21,22,23],6)
noncomputable def relayFrame : Pat := Stages.block [l20.h,l20.b,l20.c,21] 22 23 2 0

theorem relay_red (n : ℕ) : Red donorWorld x21 23 26
    ((first4.take 64).drop 25++copies 65 [sAt 41 65] n) := by
  have k : Ready l27 ([faceRow l20 21 23 26 27]++relayEnding l27 (capTen l20 21 22 23 26 27 28) n) :=
    relay_ending_ready (donor_face_anchor x21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide))
      (donor_wide_frame x21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide) 28) n
  have k' := reflect_red donor_per x21
    (k _ rfl (donor_deck_node x21 (h:=23) (b:=26) (c:=27) (by decide) (by decide) (by decide)))
  change Red donorWorld x21 23 26
    ([rowNode l20 23 26]++([faceRow l20 21 23 26 27]++relayEnding l27 (capTen l20 21 22 23 26 27 28) n)) at k'
  rw [relay_with_stripes] at k'
  have tail : ([rowNode l20 23 26]++([faceRow l20 21 23 26 27]++
      (relayEnding l27 (capTen l20 21 22 23 26 27 28) 0 ++ copies 65 [sAt 41 65] n))) =
      (first4.take 64).drop 25 ++ copies 65 [sAt 41 65] n := by
    rw [←List.append_assoc [faceRow l20 21 23 26 27],←List.append_assoc [rowNode l20 23 26]]
    rfl
  -- Both tails have the same native rows, not just the same widths.
  exact tail ▸ k'

/-- A single earlier cap action at the width-eight
world suffices for the complete suffix, uniformly in
the actual limit child's expansion index. -/
theorem ready_from_wider_replay
    (wide : Anchored.Allows (Anchored.levels 1) l20 [21] 22 [widerReplay]) (n : ℕ) :
    Ready l20 ((first4.take 64).drop 19++copies 65 [sAt 41 65] n) := by
  have anchor : AnchorRich l20 [openingFace] :=
    donor_face_anchor firstDonor (h:=15) (b:=19) (c:=20) (by decide) (by decide) (by decide)
  have l1 : Anchored.levels 1 l20 [21] [openingFace,firstReplay] :=
    ⟨by change 20<21;decide,by simp,_,_,rfl,rfl,⟨rfl,anchor⟩,
      donor_wide_frame firstDonor (h:=15) (b:=19) (c:=20) (by decide) (by decide) (by decide) 21⟩
  have l2 : Anchored.levels 2 l20 [22,21] [openingFace,firstReplay,widerReplay] :=
    ⟨by change 20<22;decide,by decide,_,_,rfl,rfl,l1,wide⟩
  have ret := relay_red n _ donor_rules [openingFace,firstReplay,widerReplay] relayFrame (by decide) (by decide) (by decide)
    l2 (frame_nine l20 21 22 23)
  change Ready l20 ([openingFace,firstReplay,widerReplay]++relayFrame++
    ((first4.take 64).drop 25++copies 65 [sAt 41 65] n)) at ret
  have early_eq : [openingFace,firstReplay,widerReplay]++relayFrame++(first4.take 64).drop 25 =
      (first4.take 64).drop 19 := rfl
  rw [←List.append_assoc, early_eq] at ret
  exact ret

#print axioms relay_red
#print axioms ready_from_wider_replay
end LogicUnity.CrossRepo.RawFourPairRelay
