import LogicUnity.Lanes.AstraA7.OrbitPortableEleven

/-! A higher read returns through the reflected
two-aim interpreter. The literal W11 rank step
covers any admissible one-layer donor when its
older live aim is rooted in the base anchor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {x : DonorMark} {i j : ℕ} {S T E : Pat}

theorem donor_child (q : Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i T)
    (u : Block donorWorld x i j E) (ad : i+T.length=j) :
    Allows (levels 2) x.mark.site [x.stop,x.mark.aim] i (T++E) :=
  donor_extend q ⟨u.1,fun _ _ a=>⟨(u.2 _ _ a).1,(u.2 _ _ a).2 _ donor_rules⟩⟩ ad

variable {l : Site} {a i h b : ℕ}

def threeFaces (l : Site) (a i h b : ℕ) : Pat :=
  [rowNode l h b,faceRow l a h b (b+1),capTen l a i h b (b+1) (b+2)]

def RootedAim (l : Site) (a : ℕ) (S : Pat) : Prop :=
  fromEnd (S.getD (a-l.c) ([],0)).1 3=l.c

/-- The W11 carries its whole one-layer read to a
W8/W10 stack. The rooted-old-aim hypothesis is
exactly the extra named predecessor match, not a
rank assumption on the output. -/
theorem portable_eleven_ready (y : levels 3 l [h,i,a] S) (ad : l.c+S.length=b)
    (rooted : RootedAim l a S) :
    Ready l (S++(threeFaces l a i h b++[capEleven l a i h b (b+1) (b+3)])) := by
  obtain ⟨lh,low,A,T,rfl,al,level2,u⟩ := y
  have hb : h < b := by rw [List.length_append] at ad;have := u.1;omega
  obtain ⟨li,low',B,D,rfl,bl,y1,d⟩ := level2
  have la := y1.1
  have ai := low' a (by simp)
  have ih := low i (by simp)
  have fit : i+D.length=h := by rw [List.length_append] at al;omega
  let x : DonorMark := ⟨⟨l,a,la⟩,i,ai⟩
  have block := higher_ribbon_block (x:=x) d ih hb
  have lower : levels 2 l [i,a] (B++D) := ⟨li,low',B,D,rfl,bl,y1,d⟩
  have finish := (donor_child u block (by rw [List.length_append] at ad;omega)).more al lower
  have donor := d.apply li low' bl y1
  apply ready_step
  intro V _ pin valid stable
  let Z := V++((B++D)++T)++threeFaces l a i h b
  have vz : Valid (Z++[capEleven l a i h b (b+1) (b+3)]) :=
    by simpa only [Z,List.append_assoc] using valid
  have sz : Stable (Z++[capEleven l a i h b (b+1) (b+3)]) :=
    by simpa only [Z,List.append_assoc] using stable
  have dst : Z.length+1=b+3 := by
    simp only [Z,List.length_append,threeFaces,List.length_cons,List.length_nil] at ad ⊢
    omega
  have up : V++B++D<+:Z := by
    dsimp only [Z]
    rw [List.append_assoc V B D,←List.append_assoc V (B++D) T]
    exact (List.prefix_append (V++(B++D)) T).trans (List.prefix_append ..)
  have old : predecessor Z l.c=l.b := by
    have key := (lower.rich.get.anchor.predecessor pin)
    have p' : V++(B++D)<+:Z := by rwa [←List.append_assoc]
    obtain ⟨Y,e⟩ := p'
    have inside : l.c-1<(V++(B++D)).length := by simp only [List.length_append];have := lower.rich.pos;omega
    unfold predecessor at *
    rwa [←e,List.getD_append _ _ _ _ inside]
  have oldLive : predecessor Z a=l.c := by
    have pe : V++((B++D)++T)<+:Z := List.prefix_append ..
    have idx : a-1<(V++((B++D)++T)).length := by simp only [List.length_append];omega
    obtain ⟨K,ex⟩ := pe
    unfold predecessor
    rw [←ex,List.getD_append _ _ _ _ idx,List.getD_append_right _ _ _ _ (by omega)]
    unfold RootedAim at rooted
    rwa [show a-1-V.length=a-l.c by omega]
  have loc : (V++((B++D)++T)).length+1=b := by
    simp only [Z,List.length_append,threeFaces,List.length_cons,List.length_nil] at dst ⊢
    omega
  have new : predecessor Z (b+1)=b := by
    unfold predecessor
    rw [show b+1-1=(V++((B++D)++T)).length+1 by omega]
    change fromEnd ((V++((B++D)++T)++threeFaces l a i h b).getD
      ((V++((B++D)++T)).length+1) ([],0)).1 3=b
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    rfl
  have newLive : predecessor Z (b+2)=b+1 := by
    unfold predecessor
    rw [show b+2-1=(V++((B++D)++T)).length+2 by omega]
    change fromEnd ((V++((B++D)++T)++threeFaces l a i h b).getD
      ((V++((B++D)++T)).length+2) ([],0)).1 3=b+1
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨cs,ma⟩ := portable_eleven_literal
    (by simp only [List.length_append];omega : (V++B).length+1=i)
    fit dst up la ai ih hb (by omega) (by omega)
    (allows_stack_portable y1 d li low' bl) (fun t mt=>donor.high _ (List.mem_append_right _ mt))
    old oldLive new newLive vz (stable_prefix vz sz (List.prefix_append ..))
  let Q := Z++tr (launchWith l a i h b (b+1) (b+3)) D
  have step : rawStep (Z++[capEleven l a i h b (b+1) (b+3)]) 0=some Q := by rw [rawStep,cs,ma];rfl
  have br : Branch (Z++[capEleven l a i h b (b+1) (b+3)]) (fun _=>Q) :=
    ⟨fun _=>.single ⟨0,step⟩,(transRank cs ma).trans ⟨fun r _=>r,fun r=>r 0⟩⟩
  refine ⟨_,by simpa only [Z,List.append_assoc] using br,fun _=>⟨_,?_,finish.rich⟩⟩
  simp only [x,Q,Z,threeFaces,List.append_assoc,List.cons_append,List.nil_append]

#print axioms portable_eleven_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
