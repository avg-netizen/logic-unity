import LogicUnity.CrossRepo.DotRankD2VirtualReplacement

/-! The virtual native stage reads the actual macro roles
under arbitrary saved-site rebase and arbitrary certified macro class. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open Packets Band

variable {d:Deck} {i:ℕ} {H mid S:Pat} {r:Row×ℕ}

theorem capMove_tail {c i : ℕ} (ci:c< i) : Tail (i+1) (capMove c i) := by
  refine ⟨by simp [capMove,show ¬ i+1<c by omega,show i+1≠c by omega],?_⟩
  intro u hu
  simp [capMove,show ¬ u<c by omega,show u≠c by omega,show u≠i by omega,
    show ¬ i+1<c by omega,show i+1≠c by omega]

theorem faceMove_tail {c i : ℕ} (ci:c< i) : Tail i (faceMove c i) := by
  refine ⟨by simp [faceMove,show ¬ i<c by omega,show i≠c by omega],?_⟩
  intro u hu
  simp [faceMove,show ¬ u<c by omega,show u≠c by omega,show ¬ i<c by omega,show i≠c by omega]

theorem virtual_cap_read {J:DotPairClass}
    (mode:J.mode (.up d) d.c i (i+1) r) (ci:d.c< i)
    (pin:H.length+1=i+1)
    (v:Valid (H++[r]++mid++[virtualCap d.c i]))
    (st:Stable (H++[r]++mid)):
    J.mode (.up d) (i+2) (i+3) (i+4) (mapRow (capMove d.c i) r) ∧
    Raw.case (H++[r]++mid++[virtualCap d.c i])=.M ∧
    M (H++[r]++mid++[virtualCap d.c i])=
      some (H++[r]++mid++[mapRow (capMove d.c i) r]) := by
  let l:=Site.up d
  let g:=capMove d.c i
  have co:=d.bc
  have ho:=d.hb
  have hpos:=d.hh
  have mp:ap r.1 (virtualCap d.c i).1 (virtualCap d.c i).2=some (r.1.map g):=by
    apply ap_of_entries (by change ¬(7<5∨i+1=0);omega)
    intro x hx
    obtain ⟨bound,fit⟩:=J.support mode le_rfl ci (by omega) x hx
    apply cap_entry ci bound
    change x<d.h ∨ x=d.h ∨ x=d.b ∨ x=d.c ∨ x=i ∨ i+1≤x at fit
    omega
  have kM:kind (H++[r]++mid++[virtualCap d.c i])=.M:=by
    rw [kind_concat (by have :=(Site.up d).ord; simp;omega)]
    simp [virtualCap]
  have hsize:2≤(H++[r]++mid).length:=by simp;omega
  have read:=single_even_read (t:=virtualCap d.c i) (g:=g) (by exact pin) (by rfl)
    (J.even mode) mp hsize kM v st
  have pr:Prior l l g:=prior_fix d (fun u hu=>by change capMove d.c i u=u; simp [capMove,show u<d.c by omega])
  have fh:g l.h=l.h:=by change capMove d.c i d.h=d.h; simp [capMove,show d.h<d.c by omega]
  have fb:g l.b=l.b:=by change capMove d.c i d.b=d.b; simp [capMove,d.bc]
  have e:=J.rebase mode pr fh fb (capMove_tail ci)
  have ec:g d.c=i+2:=by simp [g,capMove]
  have ei:g i=i+3:=by simp [g,capMove,show ¬i<d.c by omega,show i≠d.c by omega]
  have ea:g (i+1)=i+4:=by simp [g,capMove,show ¬i+1<d.c by omega,show i+1≠d.c by omega] <;> omega
  change J.mode (.up d) (g d.c) (g i) (g (i+1)) _ at e
  rw [ec,ei,ea] at e
  exact ⟨e,read⟩

theorem virtual_face_read {K:DotMacroClass}
    (mode:K.mode (.up d) [] i r) (rs:rooted 0 (.up d) [] S) (ci:d.c< i)
    (pin:H.length+1=i)
    (v:Valid (H++[r]++mid++[virtualMovedFace d.c i]))
    (st:Stable (H++[r]++mid)):
    K.mode (.up d) [i+3,i+2,i+1,i] (i+4) (mapRow (faceMove d.c i) r) ∧
    Raw.case (H++[r]++mid++[virtualMovedFace d.c i])=.M ∧
    M (H++[r]++mid++[virtualMovedFace d.c i])=
      some (H++[r]++mid++[mapRow (faceMove d.c i) r]) := by
  let l:=Site.up d
  let g:=faceMove d.c i
  have co:=d.bc
  have ho:=d.hb
  have hpos:=d.hh
  have mp:ap r.1 (virtualMovedFace d.c i).1 (virtualMovedFace d.c i).2=some (r.1.map g):=by
    apply ap_of_entries (by change ¬(6<5∨i=0);omega)
    intro x hx
    obtain ⟨bound,fit⟩:=K.support mode rs ci x hx
    apply face_entry ci bound
    simp only [columnNames,List.reverse_nil,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false] at fit
    change x<d.h ∨ (x=d.h ∨ x=d.b ∨ x=d.c) ∨ i≤x at fit
    omega
  have kM:kind (H++[r]++mid++[virtualMovedFace d.c i])=.M:=by
    rw [kind_concat (by simp;omega)]
    simp [virtualMovedFace,show d.c≠0 by omega]
  have hsize:2≤(H++[r]++mid).length:=by simp;omega
  have read:=single_even_read (t:=virtualMovedFace d.c i) (g:=g) (by exact pin) (by rfl)
    (K.even mode) mp hsize kM v st
  have pr:Prior l l g:=prior_fix d (fun u hu=>by change faceMove d.c i u=u; simp [faceMove,show u<d.c by omega])
  have fh:g l.h=l.h:=by change faceMove d.c i d.h=d.h; simp [faceMove,show d.h<d.c by omega]
  have fb:g l.b=l.b:=by change faceMove d.c i d.b=d.b; simp [faceMove,d.bc]
  have ec:g d.c=i+3:=by simp [g,faceMove]
  have ei:g i=i+4:=by simp [g,faceMove,show ¬i<d.c by omega,show i≠d.c by omega]
  have names:(stageNames l []).map g=(stageNames l [i+3,i+2,i+1,i]).take ([]:List ℕ).length.succ.succ:=by
    change [g d.h,g d.b]=[d.h,d.b]
    simp [show g d.h=d.h from fh,show g d.b=d.b from fb]
  have e:=K.rebase mode pr (faceMove_tail ci) (show ([]:List ℕ).length≤[i+3,i+2,i+1,i].length by simp)
    names (show g l.c=([i+3,i+2,i+1,i]:List ℕ).headD l.c from ec)
  change K.mode (.up d) [i+3,i+2,i+1,i] (g i) _ at e
  rw [ei] at e
  exact ⟨e,read⟩

#print axioms virtual_cap_read
#print axioms virtual_face_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
