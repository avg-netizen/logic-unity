import LogicUnity.Lanes.AstraA7.OrbitReusableThree

/-! A relay can forward a three-layer continuation,
not merely the terminal panel. Both the returned
action and its world survive sampling. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def relaySoon (l : Site) (t : R) : Pat :=
  [t] ++ Stages.block [l.h,l.b,l.c] (l.c+1) (l.c+2) 1 1

noncomputable def relayDonor (l : Site) : DonorMark :=
  ⟨⟨l,l.c+1,by omega⟩,l.c+2,by change l.c+1<l.c+2;omega⟩

noncomputable def relayDeck (l : Site) : Deck :=
  donorDeck (relayDonor l) (h:=l.c+5) (b:=l.c+8) (c:=l.c+9)
    (by change l.c+2<l.c+5;omega) (by omega) (by omega)

def relayFace (l : Site) : R := faceRow l (l.c+1) (l.c+5) (l.c+8) (l.c+9)
def relayCap (l : Site) : R := capTen l (l.c+1) (l.c+2) (l.c+5) (l.c+8) (l.c+9) (l.c+10)

noncomputable def relayEnding (l : Site) (t : R) (n : ℕ) : Pat :=
  relaySoon l t ++ Stages.block [l.h,l.b,l.c,l.c+1] (l.c+2) (l.c+5) 2 0 ++
   ([rowNode l (l.c+5) (l.c+8)]++
    ([relayFace l]++middleFeed (.up (relayDeck l)) (relayCap l)
      (threeEnding (.up (middleDeck (.up (relayDeck l)))) n)))

theorem relay_ending_ready {l : Site} {r t : R} (a : AnchorRich l [r])
    (cap : Allows (levels 0) l [] (l.c+1) [t]) (n : ℕ) :
    Ready l ([r]++relayEnding l t n) := by
  let i := l.c+1
  let j := l.c+2
  let h := l.c+5
  let b := l.c+8
  let x := relayDonor l
  let d := relayDeck l
  let o : Site := .up d
  let B := Stages.block [l.h,l.b,l.c] i j 1 1
  let C := Stages.block [l.h,l.b,l.c,i] j h 2 0
  let T := middleFeed o (relayCap l) (threeEnding (.up (middleDeck o)) n)
  have first : levels 1 l [i] ([r]++[t]) :=
    ⟨by change l.c<l.c+1;omega,by simp,_,_,rfl,rfl,⟨rfl,a⟩,cap⟩
  have y : levels 2 l [j,i] (([r]++[t])++B) :=
    ⟨by change l.c<l.c+2;omega,by simp [i,j],_,_,rfl,rfl,first,middle_frame l i j⟩
  have work : Ready o ([relayFace l]++T) := middle_feed_ready
    (donor_face_anchor x (h:=h) (b:=b) (c:=b+1)
      (by change j<h;dsimp [j,h];omega) (by dsimp [h,b];omega) (by omega))
    (donor_wide_frame x (h:=h) (b:=b) (c:=b+1)
      (by change j<h;dsimp [j,h];omega) (by dsimp [h,b];omega) (by omega) (b+2))
    (three_ending_ready (middle_feed_face_anchor o) n)
  have red : Red donorWorld x h b ([rowNode l h b]++([relayFace l]++T)) := by
    apply reflect_red donor_per x
    exact work _ rfl (donor_deck_node x (h:=h) (b:=b) (c:=b+1)
      (by change j<h;dsimp [j,h];omega) (by dsimp [h,b];omega) (by omega))
  have u := red _ donor_rules (([r]++[t])++B) C (by change j<h;dsimp [j,h];omega)
    (by change l.c+(([r]++[t])++B).length=l.c+5; rfl)
    (by rw [Stages.size]) y (frame_nine l i j h)
  simpa only [relayEnding,relaySoon,List.append_assoc,B,C,T,i,j,h,b,o,d,x,relayDonor] using u

#print axioms relay_ending_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
