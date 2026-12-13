import LogicUnity.Lanes.AstraA7.OrbitReusableTail
import LogicUnity.Lanes.AstraA7.OrbitGenericTen

/-! The complete three-layer terminating pattern is
a reusable suffix over any reflected anchor. In
particular, its root does not have to live at row 2. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem donor_deck_node (x : DonorMark) {h b c : ℕ} (hh : x.stop<h) (hb : h<b) (bc : b<c) :
    Block (donorDeck x hh hb bc).M.world (donorDeck x hh hb bc).x h b [rowNode x.mark.site h b] :=
  ((anchor_mark_view x.mark).trans ((donor_forget x).trans
    (visit_view donor_per x []))).block (site_node x.mark.site h b)

def threeEarly (l : Site) : Pat :=
  Stages.block [l.h,l.b] l.c (l.c+1) 0 2 ++
  Stages.block [l.h,l.b,l.c] (l.c+1) (l.c+4) 1 1

noncomputable def threeDonor (l : Site) : DonorMark :=
  ⟨⟨l,l.c+1,by omega⟩,l.c+4,by change l.c+1<l.c+4;omega⟩

noncomputable def threeDeck (l : Site) : Deck :=
  donorDeck (threeDonor l) (h:=l.c+7) (b:=l.c+10) (c:=l.c+11)
    (by change l.c+4<l.c+7;omega) (by omega) (by omega)

def threeFace (l : Site) : R := faceRow l (l.c+1) (l.c+7) (l.c+10) (l.c+11)
def threeCap (l : Site) : R := capTen l (l.c+1) (l.c+4) (l.c+7) (l.c+10) (l.c+11) (l.c+12)

noncomputable def threeEnding (l : Site) (n : ℕ) : Pat :=
  threeEarly l ++ Stages.block [l.h,l.b,l.c,l.c+1] (l.c+4) (l.c+7) 2 0 ++
   ([rowNode l (l.c+7) (l.c+10)]++
    ([threeFace l]++middleFeed (.up (threeDeck l)) (threeCap l)
      (twoEnding (.up (middleDeck (.up (threeDeck l)))) n)))

theorem three_ending_ready {l : Site} {r : R} (a : AnchorRich l [r]) (n : ℕ) :
    Ready l ([r]++threeEnding l n) := by
  let i := l.c+1
  let j := l.c+4
  let h := l.c+7
  let b := l.c+10
  let x := threeDonor l
  let d := threeDeck l
  let o : Site := .up d
  let A := Stages.block [l.h,l.b] l.c i 0 2
  let B := Stages.block [l.h,l.b,l.c] i j 1 1
  let C := Stages.block [l.h,l.b,l.c,i] j h 2 0
  let T := middleFeed o (threeCap l) (twoEnding (.up (middleDeck o)) n)
  have first : levels 1 l [i] ([r]++A) :=
    ⟨by change l.c<l.c+1;omega,by simp,_,_,rfl,rfl,⟨rfl,a⟩,two_pair_frame l i⟩
  have y : levels 2 l [j,i] (([r]++A)++B) :=
    ⟨by change l.c<l.c+4;omega,by simp [i,j],_,_,rfl,
      by change l.c+([r]++A).length=l.c+4; rfl,first,middle_frame l i j⟩
  have work : Ready o ([threeFace l]++T) := middle_two_ending
    (donor_face_anchor x (h:=h) (b:=b) (by change j<h;dsimp [j,h];omega)
      (by dsimp [h,b];omega) (by omega))
    (donor_wide_frame x (h:=h) (b:=b) (c:=b+1)
      (by change j<h;dsimp [j,h];omega) (by dsimp [h,b];omega) (by omega) (b+2)) n
  have red : Red donorWorld x h b ([rowNode l h b]++([threeFace l]++T)) := by
    apply reflect_red donor_per x
    exact work _ rfl (donor_deck_node x (h:=h) (b:=b) (c:=b+1)
      (by change j<h;dsimp [j,h];omega) (by dsimp [h,b];omega) (by omega))
  have u := red _ donor_rules (([r]++A)++B) C (by change j<h;dsimp [j,h];omega)
    (by change l.c+(([r]++A)++B).length=l.c+7; rfl)
    (by rw [Stages.size]) y (frame_nine l i j h)
  simpa only [threeEnding,threeEarly,List.append_assoc,A,B,C,T,i,j,h,b,o,d,x,threeDonor] using u

#print axioms three_ending_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
