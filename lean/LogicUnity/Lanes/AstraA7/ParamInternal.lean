import LogicUnity.Lanes.AstraA7.ParamRoot
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}
theorem internal (vu : Valid U) (v : Valid (U++[t])) (s : Stable (U++[t]))
    (lo : 2≤cutLo t) (pre : Acts w U)
    (next : ∀ Q,Raw.case (U++[t])=.M → M (U++[t])=some Q → Acts w Q) :
    Acts w (U++[t]) := by
  intro x h b c
  refine ⟨by have := body_len v h b c;have := v.base_len;omega,fun y f a D eq z=>?_⟩
  have hh' := (w.high _).trans_lt a.pos
  rw [body_map _ (show Uniform.Over h b c f from ⟨a.toMove,hh',a.lt,a.bc⟩)]
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with x|x
    · exact (z.get hh hb).1 _ x
    have m := safe_body v hb bc _ x
    exact ⟨fun u e=>by have := m.1 u e;omega,m.2⟩
  apply Red.step
  intro W _ ad w sw
  let g := rename (f h) (f b) (f c)
  let V := W++D
  have e (P : Pat) : W++(D++body (f h) (f b) (f c) P)=image V g P :=
    (List.append_assoc ..).symm
  rw [e,image_snoc vu] at w sw
  have A := assignment hb bc
  have size : V.length=f c-2+1 := by rw [show V=W++D by rfl,List.length_append];omega
  have len := vu.base_len
  have n : 2≤(image V g U).length := by rw [image_len (by omega) size];omega
  have p := List.prefix_append (image V g U) [mapRow g t]
  have wv := w.prefix (List.prefix_of_prefix_length_le w.starts p (show base.length≤_ from n)) p
  by_cases cp : copied (image V g U++[mapRow g t])=none
  · have ca : Raw.case (image V g U++[mapRow g t])=.del := by
      rw [Raw.case,if_neg (by simp;omega),if_pos cp]
    have br : Branch (image V g U++[mapRow g t]) (fun _=>image V g U) := by
      refine ⟨fun _=>.single ⟨0,by simp [rawStep,ca]⟩,?_⟩
      simp only [forall_const]
      constructor
      · exact fun r=>RawLiteralReach.Reaches.ranked (.single ⟨0,by simp [rawStep,ca]⟩) r
      rintro ⟨α,r⟩
      exact ⟨α,.del ca (by simpa using r)⟩
    apply single _ (by rw [e,image_snoc vu];exact br)
    exact fun _=>⟨_,(e U).symm,(pre y _ _ _).get z eq⟩
  have ca := high w wv (rowAt_last v) A (by change 0<f h;omega) cp
  obtain ⟨Q,m,ma,mb⟩ := A.call size v vu (stable_prefix v s (List.prefix_append ..))
    lo w wv (stable_prefix w sw p) cp
  have br : Branch (image V g U++[mapRow g t]) (fun _=>image V g Q) :=
    ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact mb⟩,by simp only [forall_const];exact transRank ca mb⟩
  apply single _ (by rw [e,image_snoc vu];exact br)
  exact fun _=>⟨_,(e Q).symm,(next Q m ma y _ _ _).get z eq⟩


theorem root_case (per : Persistent w) (q : Acts w P) (v : Valid P) (ad : P.length+1=i) :
    Acts w (P++[rt i]) := by
  intro x h b c
  refine ⟨by simp [body];have := v.base_len;omega,fun y f a D eq z=>?_⟩
  rw [body_map _ (show Uniform.Over h b c f from
    ⟨a.toMove,(w.high _).trans_lt a.pos,a.lt,a.bc⟩),body_add v]
  let l : Level w := ⟨y,f h,f b,f c,a.pos,a.lt,a.bc⟩
  let j := f c+(i-2)
  have hi := v.base_len
  have len : f c+(body (f h) (f b) (f c) P).length=j := by
    have := body_len v (f h) (f b) (f c)
    unfold j;omega
  rw [show tr (rename (f h) (f b) (f c)) [rt i]=[translated (f h) (f b) (f c) j] by
    simp [tr,translated,row,rt,mapRow,rename,j,show i≠0 by omega,show i≠1 by omega];omega]
  exact (((root per l j).get (q y _ _ _) len).get z eq).get a.pos a.lt

theorem seat_case (per : Persistent w) (q : Acts w P) (v : Valid P) (ad : P.length+1=i) :
    Acts w (seat P i) := by
  intro x h b c
  refine ⟨by simp [body,seat],fun y f a D eq z=>?_⟩
  rw [body_map _ (show Uniform.Over h b c f from
    ⟨a.toMove,(w.high _).trans_lt a.pos,a.lt,a.bc⟩),seat,List.append_assoc,body_add v,tr_add]
  let l : Level w := ⟨y,f h,f b,f c,a.pos,a.lt,a.bc⟩
  let j := f c+(i-2)
  have hi := v.base_len
  have len : f c+(body (f h) (f b) (f c) P).length=j := by
    have := body_len v (f h) (f b) (f c)
    unfold j;omega
  let g := rename (f h) (f b) (f c)
  have e₁ : tr g [rt i]=[translated (f h) (f b) (f c) j] := by
    simp [g,tr,translated,row,rt,mapRow,rename,j,show i≠0 by omega,show i≠1 by omega];omega
  have e₂ : tr g [pt i (i+1)]=[pointRow (f h) (f b) (f c) j (j+1)] := by
    simp [g,tr,pt,pointRow,mapRow,rename,j,show i≠0 by omega,show i≠1 by omega];omega
  rw [e₁,e₂]
  have u := (root per l j).child (node per l j (j+1)) rfl
  exact ((u.get (q y _ _ _) len).get z eq).get a.pos a.lt

#print axioms internal
#print axioms root_case
#print axioms seat_case
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

