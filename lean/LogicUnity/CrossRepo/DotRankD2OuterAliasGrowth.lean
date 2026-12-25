import LogicUnity.CrossRepo.DotRankD2OuterCloseRaw
import LogicUnity.CrossRepo.DotRankRelativeMacroRoot

/-! The close2 call over a flexible even alias root creates exactly
one alias root with the two new named aims, copying arbitrary
support-fitting old tail rows. Retained relay may itself be a
wide alias rather than the literal pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawPairWords
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)
open DotRankWidthFiveReplay (close2 move2 close2_plain_mid)

variable {K:DotMacroClass} {d:Deck} {L:List ℕ} {S H W:Pat} {i a:ℕ} {r mid:Row×ℕ}

theorem alias_clear_body (mode:K.mode (.up d) L i r) (rs:rooted L.length (.up d) L S)
    (bi:L.headD d.c < i) (fit:RowsFit (L.headD d.c) i (i+1) W):
    Clear (L.headD d.c) i ([r]++W) := by
  intro z mz
  rcases List.mem_append.mp mz with m|m
  · exact K.clear mode rs bi z m
  · have e:=fit z m
    refine ⟨fun u hu=>?_,fun su=>?_⟩
    · rcases e.1 u hu with lo|same|hi
      · exact .inl lo
      · exact .inr (by omega)
      · exact .inr (by omega)
    · have t:=e.2 su
      omega

theorem alias_close2_grow (mode:K.mode (.up d) L i r)
    (rs:rooted L.length (.up d) L S)
    (bi:L.headD d.c < i) (pin:H.length+1=i) (i3:3 ≤ i)
    (ad:i+([r]++W).length=a)
    (fit:RowsFit (L.headD d.c) i (i+1) W)
    (v:Valid (H++([r]++W)++[mid,close2 (L.headD d.c) i a]))
    (st:Stable (H++([r]++W)++[mid])):
    let b:=L.headD d.c
    let g:=move2 b i a
    K.mode (.up d) (a::i::L) (a+1) (mapRow g r) ∧
    (∀ u,u < b→g u=u) ∧ g b=a ∧ g i=a+1 ∧ Tail (i+1) g ∧
    Raw.case (H++([r]++W)++[mid,close2 b i a])=.M ∧
    M (H++([r]++W)++[mid,close2 b i a])=
      some (H++([r]++W)++[mid]++([mapRow g r]++tr g W)) := by
  dsimp only
  let b:=L.headD d.c
  let g:=move2 b i a
  have ca:i < a:=by simp at ad;omega
  have dle:d.c ≤ b:=(base_of_rooted rs).1
  have fx:∀ u,u < b→g u=u:=fun _ h=>if_pos h
  have gb:g b=a:=by
    change move2 b i a b=a
    unfold move2
    rw [if_neg (lt_irrefl _),if_pos (show b < i from bi)]
  have gi:g i=a+1:=by simp [g,move2,show ¬ i < b by omega];omega
  have tg:Tail i g:=by
    refine ⟨by rw [gi];omega,?_⟩
    intro u hu
    simp [g,move2,show ¬ u < b by omega,show ¬ u < i by omega,gi]
  have pr:Prior (.up d) (.up d) g:=prior_fix d (fun u hu=>fx u (by have :=d.hb;have :=d.bc;omega))
  have names:(stageNames (.up d) L).map g=
      (stageNames (.up d) (a::i::L)).take (L.length+2):=by
    rw [stageNames_push,stageNames_push,List.append_assoc]
    rw [List.take_append_of_le_length (by rw [stageNames_len])]
    rw [List.take_of_length_le (by rw [stageNames_len])]
    exact (List.map_congr_left (g:=id) (fun u m=>fx u (stageNames_low rs _ m))).trans (List.map_id _)
  have new:K.mode (.up d) (a::i::L) (a+1) (mapRow g r):=by
    have e:=K.rebase mode pr tg (by simp;omega) names (by change g b=a;exact gb)
    rwa [gi] at e
  obtain ⟨ca',ma⟩:=close2_plain_mid pin bi ca i3 ad (alias_clear_body mode rs bi fit) v st
  refine ⟨new,fx,gb,gi,tg.after (by omega),?_,?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using ca'
  · simpa only [List.map_append,List.map_singleton,List.map_cons,tr,List.append_assoc,List.singleton_append] using ma

#print axioms alias_clear_body
#print axioms alias_close2_grow
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
