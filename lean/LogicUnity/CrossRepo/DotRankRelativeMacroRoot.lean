import LogicUnity.CrossRepo.DotRankMovingHeaderLooseAliasClass
import LogicUnity.CrossRepo.RoadRankLinkFrame
import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

/-! A root packet can be a genuine native frame or one certified
aliasRow. The pair growth operation must copy the latter verbatim:
its arity changes semantically but its length need not increase. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawPairWords
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit raiseAt grow_tail)
open DotRankWidthFiveReplay (pair_plain)

inductive DotFlexRoot (K:DotMacroClass) (l:Site) (L:List ℕ) (i:ℕ) : Pat→Prop
  | native : DotFlexRoot K l L i (proposedStage l L i 0)
  | aliasRow {r:Row×ℕ} : K.mode l L i r→DotFlexRoot K l L i [r]

variable {K:DotMacroClass} {l o:Site} {L:List ℕ} {i:ℕ} {R:Pat} {f:ℕ→ℕ}

theorem DotFlexRoot.pos (r:DotFlexRoot K l L i R):0<R.length:=by
  cases r <;> simp [proposedStage]

theorem DotFlexRoot.allows (r:DotFlexRoot K l L i R):Allows (rooted L.length) l L i R:=by
  cases r with
  | native=>exact zero_native_frame l L i
  | aliasRow m=>exact K.allows m

theorem DotFlexRoot.head (r:DotFlexRoot K l L i R):RootHead (L.headD l.c) R:=by
  cases r with
  | native=>exact block_root_head _ _ _ _ _
  | aliasRow m=>exact K.head m

theorem DotFlexRoot.map (r:DotFlexRoot K l L i R) (a:Across l o f) (t:Tail i f):
    DotFlexRoot K o (L.map f) (f i) (tr f R):=by
  cases r with
  | native=>
    rw [proposedStage_map a t]
    exact .native
  | @aliasRow v m=>
    change DotFlexRoot K o (L.map f) (f i) [mapRow f v]
    apply DotFlexRoot.aliasRow
    apply K.rebase m a.prev t (by simp) ?_ (headD_relocate a L).symm
    rw [stageNames_map a,List.take_of_length_le]
    rw [stageNames_len,List.length_map]

/-- A move from the old root to the new root. The function fixes
the saved header, moves the base to the old root, and translates
the entire tail. The after-root address is explicit because a
aliasRow stays a singleton while a native root gains a row. -/
structure DotFlexMove (b i k a k':ℕ) (g:ℕ→ℕ) : Prop where
  fixed : ∀ u, u<b→g u=u
  base : g b=i
  root : g i=a
  tail : Tail k g
  after : g k=k'

theorem dot_flex_grow {d:Deck} {L:List ℕ} {S H R W:Pat} {i a:ℕ}
    (root:DotFlexRoot K (.up d) L i R)
    (rs:rooted L.length (.up d) L S)
    (bi : L.headD d.c < i) (pin:H.length+1=i)
    (i3 : 3 ≤ i) (ad:i+R.length+W.length=a)
    (fit:RowsFit (L.headD d.c) i (i+R.length) W)
    (v:Valid (H++R++W++[Stages.pair (L.headD d.c) i a]))
    (st:Stable (H++R++W)):
    ∃ (Q:Pat) (g:ℕ→ℕ),
      DotFlexRoot K (.up d) (i::L) a Q ∧
      DotFlexMove (L.headD d.c) i (i+R.length) a (a+Q.length) g ∧
      Raw.case (H++R++W++[Stages.pair (L.headD d.c) i a])=.M ∧
      M (H++R++W++[Stages.pair (L.headD d.c) i a])=
        some (H++R++W++(Q++tr g W)) := by
  let b:=L.headD d.c
  have ca:i<a:=by have :=root.pos;omega
  have dle:d.c≤b:=(base_of_rooted rs).1
  cases root with
  | native=>
    let R:=proposedStage (.up d) L i 0
    let Q:=proposedStage (.up d) (i::L) a 0
    let g:=raiseAt b i (i+L.length+1) a
    have rlen:R.length=L.length+1:=by simp [R,proposedStage]
    have qlen:Q.length=L.length+2:=by simp [Q,proposedStage]
    have ft:RowsFit b i (i+L.length+1) W:=by
      rw [show i+L.length+1=i+R.length by rw [rlen];omega]
      exact fit
    have old: R=Stages.block (stageNames (.up d) L) b i L.length 0:=rfl
    have next:Q=Stages.block (stageNames (.up d) L++[b]) i a (L.length+1) 0:=by
      simp only [Q,proposedStage,stageNames_push,List.headD_cons,List.length_cons,b]
      rfl
    obtain ⟨cs,ma⟩:=grow_tail (H:=H) (W:=W) (N:=stageNames (.up d) L)
      (b:=b) (c:=i) (j:=L.length) (n:=a)
      pin (stageNames_len _ _) (stageNames_low rs) bi i3 ft (by change i+R.length+W.length=a at ad; rw [←rlen]; omega) v st
    rw [←old] at cs
    rw [←old,←next] at ma
    refine ⟨Q,g,.native,⟨?_,?_,?_,?_,?_⟩,cs,?_⟩
    · intro u bu
      exact if_pos bu
    · simp only [g,raiseAt];split_ifs <;> omega
    · simp only [g,raiseAt];split_ifs <;> omega
    · rw [rlen,show i+(L.length+1)=i+L.length+1 by omega]
      exact raise_tail ca.le (by omega) (by omega)
    · rw [rlen,qlen]
      simp only [g,raiseAt];split_ifs <;> omega
    exact ma
  | @aliasRow r mode=>
    let g:=att b i (a-i)
    have fx:∀ u,u<b→g u=u:=fun _ h=>if_pos h
    have gb:g b=i:=by simp only [g,att];split_ifs <;> omega
    have gi:g i=a:=by simp only [g,att];split_ifs <;> omega
    have tg:Tail i g:=by
      refine ⟨by rw [gi];omega,fun u hu=>?_⟩
      simp only [g,att] at *
      split_ifs <;> omega
    have pr:Prior (.up d) (.up d) g:=prior_fix d (fun u hu=>fx u (by have :=d.hb;have :=d.bc;omega))
    have ns:(stageNames (.up d) L).map g=(stageNames (.up d) (i::L)).take (L.length+2):=by
      rw [stageNames_push,List.take_append_of_le_length (by rw [stageNames_len])]
      rw [List.take_of_length_le (by rw [stageNames_len])]
      exact (List.map_congr_left (g:=id) (fun u m=>fx u (stageNames_low rs _ m))).trans (List.map_id _)
    have new:K.mode (.up d) (i::L) a (mapRow g r):=by
      have t:=K.rebase mode pr tg (by simp) ns (by change g (L.headD d.c)=i; exact gb)
      rwa [gi] at t
    have fit':Clear b i ([r]++W):=by
      intro z mz
      rcases List.mem_append.mp mz with m|m
      · exact K.clear mode rs bi z m
      have e:=fit z m
      refine ⟨fun u hu=>?_,fun su=>?_⟩
      · rcases e.1 u hu with lo|same|hi
        · exact .inl lo
        · exact .inr (by omega)
        · exact .inr (by simp at hi;omega)
      · have t:=e.2 su
        simp at t;omega
    have vc:Valid (H++([r]++W)++[Stages.pair b i a]):=by simpa only [List.append_assoc] using v
    have sc:Stable (H++([r]++W)):=by simpa only [List.append_assoc] using st
    obtain ⟨cs,ma⟩:=pair_plain pin bi ca i3
      (show i+([r]++W).length=a by simp; simp at ad;omega) fit' vc sc
    refine ⟨[mapRow g r],g,.aliasRow new,⟨fx,gb,gi,?_,?_⟩,?_,?_⟩
    · exact tg.after (by simp)
    · simp only [List.length_singleton,g,att];split_ifs <;> omega
    · simpa only [List.append_assoc] using cs
    · simpa only [List.append_assoc,List.map_append,List.map_singleton,tr] using ma

#print axioms DotFlexRoot.map
#print axioms dot_flex_grow
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
