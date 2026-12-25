import LogicUnity.CrossRepo.DotRankD2OuterExcessBlock
import LogicUnity.Lanes.AstraA7.OrbitExcessReady

/-! The raw ribbon copies an independently certified lower interval,
regardless of whether the interval above it is independently rooted.
The three named columns and the older predecessor suffice. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay
variable {l:Site} {S D V Z:Pat} {i h b:ℕ}

theorem dot_excess0_read (seed:rooted 0 l [] S)
    (q:Allows (rooted 0) l [] i D) (pin:V.length+1=l.c)
    (atI:l.c+S.length=i) (atH:i+D.length=h)
    (pre:V++S++D<+:Z) (hh:h < b) (atB:Z.length+1=b+2)
    (newEdge:predecessor Z (b+1)=b)
    (v:Valid (Z++[columns [l.h,l.b,l.c] [h,b,b+1] i [] (b+2)]))
    (s:Stable Z):
    let r:=columns [l.h,l.b,l.c] [h,b,b+1] i [] (b+2)
    let g:=CapMap r
    Branch (Z++[r]) (fun _=>Z++tr g D) ∧
      (∀ u,u<l.h→g u=u) ∧ g l.h=h ∧ g l.b=b ∧ g l.c=b+1 ∧ g i=b+2 ∧ Tail i g := by
  dsimp only
  let r:=columns [l.h,l.b,l.c] [h,b,b+1] i [] (b+2)
  let g:=CapMap r
  have late:l.c < i:=by have :=((rooted_usable _).rich seed).pos;omega
  have ij:i<h:=by have :=q.1;omega
  have ord:=l.ord
  have lo:cutLo r=i:=columns_cutLo _ _ _ _ _ (by simp)
  have hi:cutHi r=h:=by
    rw [show r=columns [l.h,l.b,l.c] [h,b,b+1] i [] (b+2) from rfl,
      columns_cutHi _ _ _ _ _ (by simp) (by simp)]
    rfl
  have hdEq:hd r=l.h:=rfl
  have shape:=rooted_stack_portable seed q late (by simp) atI
  have rich:=((rooted_usable _).rich ((rooted_usable _).close q atI seed))
  have high:∀ t∈D,suitable t.1=true → l.c≤gapHi t:=fun t m=>rich.get.high t (List.mem_append_right _ m)
  have row:=rowAt_last v
  have col:[l.h,l.b,l.c].map g=[h,b,b+1]:=columns_image _ _ _ _ _ (by simp) row.increasing
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at col
  have fit:V.length+S.length+1=i:=by omega
  have atLo:cutLo r=(V++S).length+1:=by simp [lo];omega
  have atHi:cutHi r=(V++S).length+D.length+1:=by simp [hi];omega
  have i3:3≤cutLo r:=by omega
  have contains:=pre.trans (List.prefix_append Z [r])
  have vv:Valid (V++S++D):=v.prefix (List.prefix_of_prefix_length_le v.starts contains
      (by simp only [List.length_append,show base.length=2 from rfl];omega)) contains
  have keys:∀ a∈[l.h,l.b,l.c],a∈r.1:=by
    intro a m
    simp only [r,columns,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at m ⊢
    tauto
  have admitted:AdmittedBody r D:=by
    intro t mt u mu
    have bound:=valid_suffix_bounds vv rfl (show (V++S).length+1=i by simp;omega) t mt u mu
    refine ⟨by omega,?_⟩
    rcases shape t mt u mu with p|rfl|rfl|rfl|p|p
    · exact .inl (hdEq ▸ p)
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · exact .inr (.inl (keys _ (by simp)))
    · simp at p
    · exact .inr (.inr (lo ▸ p))
  have old:predecessor Z l.c=l.b:=by
    have e:=((rooted_usable _).rich seed).get.anchor.predecessor pin
    have pr:(V++S)<+:Z:=(List.prefix_append ..).trans pre
    obtain ⟨T,eq⟩:=pr
    unfold predecessor at *
    rwa [←eq,List.getD_append _ _ _ _ (by simp;omega)]
  have named:NamedStops r Z [l.c]:=by
    intro u mu
    obtain rfl:=List.mem_singleton.mp mu
    rw [old]
    change Admitted r l.b ∧ predecessor Z (g l.c) ≤ g l.b
    rw [col.2.2,newEdge,col.2.1]
    exact ⟨⟨by rw [hi];omega,.inr (.inl (keys _ (by simp)))⟩,le_rfl⟩
  have cp:=actual_table_copy pre atLo atHi i3 admitted v
  have clear:=external_from_named_stops pre v s atLo i3 admitted (lo.symm ▸ shape) high named
  have mm:=(cap_replay_iff pre atLo atHi i3 admitted v s).mpr clear
  have ca:=cap_M_case (by omega : 2≤Z.length) (by simp [r,columns] : 7≤r.1.length) cp
  have tail:=table_tail row
  refine ⟨⟨fun _=>.single ⟨0,by change rawStep (Z++[r]) 0=some (Z++tr g D);rw [rawStep,ca];exact mm⟩,
    (Two.transRank ca mm).trans ⟨fun z _=>z,fun z=>z 0⟩⟩,?_,col.1,col.2.1,col.2.2,?_,lo ▸ tail.2⟩
  · intro u hu
    exact if_pos (hdEq.symm ▸ hu)
  · change g i=b+2
    calc g i = g (cutLo r) := congrArg g lo.symm
         _ = Z.length+1 := tail.1
         _ = b+2 := atB

#print axioms dot_excess0_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
