import LogicUnity.Lanes.AstraA7.OrbitReusableRelay

namespace LogicUnity.CrossRepo.RawTransplantShape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawStableFrontier RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

def sAt (c p : ℕ) : R := pointRow (c+19) (c+21) (c+22) (c+23) p

theorem group_at_any_site (h b c n : ℕ) (hb : h < b) (bc : b < c) :
    groupRows h b c n=groupRows h b c 0++copies (c+2) [pointRow h b c (c+1) (c+2)] n := by
  induction n with
  | zero => simp [RawTransientClosure.copies]
  | succ n ih =>
    have eq : groupWord (n+1)=groupWord n++[.ptr 3] := by simp [groupWord,List.replicate_add]
    have app : groupRows h b c (n+1)=groupRows h b c n++[pointRow h b c (c+1) (c+2+n)] := by
      rw [groupRows,eq,Frames.append]
      have add : c+1+(groupWord n).length=c+2+n := by simp [groupWord];omega
      rw [add]
      rfl
    rw [app,ih,RawTransientClosure.copies,←List.append_assoc]
    have step : ([pointRow h b c (c+1) (c+2)] : Pat).map (mapRow (sh (c+2) (([pointRow h b c (c+1) (c+2)] : Pat).length*n))) =
        [pointRow h b c (c+1) (c+2+n)] := by
      simp [pointRow,mapRow,sh,show h<c+2 by omega,show b<c+2 by omega,
        show c<c+2 by omega,show c+1<c+2 by omega,show ¬c+2+1<c+2 by omega]
      omega
    rw [step]

theorem three_seed_eq (l : Site) :
    threeEnding l 0=tr (rename l.h l.b l.c) (spine25.drop 2) := rfl

theorem three_with_stripes (l : Site) (n : ℕ) :
    threeEnding l n=tr (rename l.h l.b l.c) (spine25.drop 2)++
      copies (l.c+24) [sAt l.c (l.c+24)] n := by
  let y := Site.up (middleDeck (Site.up (threeDeck l)))
  have h := group_at_any_site (y.c+3) (y.c+5) (y.c+5+1) n (by omega) (by omega)
  rw [←three_seed_eq]
  unfold threeEnding middleFeed twoEnding
  dsimp only
  rw [h]
  simp only [sAt,List.append_assoc]
  rfl

theorem relay_with_stripes (l : Site) (t : R) (n : ℕ) :
    relayEnding l t n=relayEnding l t 0++copies (l.c+38) [sAt (l.c+14) (l.c+38)] n := by
  let y := Site.up (middleDeck (Site.up (relayDeck l)))
  have eq (n : ℕ) : threeEnding y n=threeEnding y 0++copies (l.c+38) [sAt (l.c+14) (l.c+38)] n := by
    rw [three_with_stripes y n, three_seed_eq y]
    rfl
  unfold relayEnding middleFeed
  rw [eq]
  simp only [List.append_assoc]
  rfl

#print axioms three_with_stripes
end LogicUnity.CrossRepo.RawTransplantShape
