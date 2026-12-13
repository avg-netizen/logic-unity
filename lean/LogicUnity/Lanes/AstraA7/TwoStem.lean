import LogicUnity.Lanes.AstraA7.TwoFrontier
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawPairWords (att)

/-- The copy by the image of the old row 2 is a reattachment at b. -/
theorem leading_call (z : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : b+D.length=c) (v : Valid (U++D++[Stages.pair h b c])) (s : Stable (U++D)) :
    Branch (U++D++[Stages.pair h b c]) (fun _=>U++D++tr (action h b c b) D) := by
  let t := Stages.pair h b c
  have head : 3≤hd t := hh.le
  have span : spanRows (U++D) t=D := by
    rw [spanRows,show cutLo t-1=U.length by change b-1=_;omega,List.drop_left,
      show cutHi t-cutLo t=D.length by change c-b=_;omega,List.take_length]
  have p := List.prefix_append (U++D) [t]
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts p
    (by change 2≤_;rw [List.length_append];omega)) p
  have bd := valid_suffix_bounds w rfl ad
  have y := (z.get hh hb).1
  have k := z.1
  have cp : copied (U++D++[t])=some (U++D++tr (action h b c b) D) := by
    rw [copied_form v head,span]
    suffices e : optMap (remap t) D=some (tr (action h b c b) D) by rw [e];rfl
    apply optMap_eq_map
    intro r hr
    unfold remap t Stages.pair
    simp only [RawPairEncoding.ap_pair (show b≠0 by omega)]
    rw [optMap_eq_map (g:=action h b c b) (by
      intro x hx
      have a := (y _ hr).1 _ hx
      rw [RawPairEncoding.apEntry_pair_keep hb (by omega) (by have := bd r hr x hx;omega)
        (by omega)]
      unfold att action
      split_ifs <;> simp;omega)]
    rfl
  have cb := high_case v head (fits_of_copy v head (by erw [cp];simp))
  have mb := Five.scheduled v s cp (by
    intro r hr su mv
    rw [span] at hr
    exact False.elim ((not_lt.mpr ((y _ hr).2 su)) mv.2))
  exact ⟨fun _=>.single ⟨0,by erw [rawStep,cb];exact mb⟩,
    by simp only [forall_const];exact transRank cb mb⟩

theorem leading (h b c) : Stem h b c [Stages.pair h b c] := by
  refine ⟨by simp,fun f a D eq z=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  rw [show tr f [Stages.pair h b c]=[Stages.pair (f h) (f b) (f c)] by
    simp [tr,Stages.pair,mapRow,a.add]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact (z.get hh hb).1 _ hr
    obtain rfl := List.mem_singleton.mp hr
    simp [Stages.pair,suitable];omega
  apply Live.step
  intro U ad v s
  rw [←List.append_assoc] at v s
  have br := leading_call z hh hb ad eq v (stable_prefix v s (List.prefix_append ..))
  apply live_one _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,List.append_assoc ..,child z (acted z hh hb le_rfl bc) eq⟩

def body (h b c : ℕ) (P : Pat) := tr (rename h b c) (P.drop 1)
def ActsOn (P : Pat) := ∀ h b c,Stem h b c (body h b c P)

theorem body_add (v : Valid P) (h b c B) :
    body h b c (P++B)=body h b c P++tr (rename h b c) B := by
  have := v.base_len
  rw [body,List.drop_append_of_le_length (by omega),tr_add];rfl

theorem body_len (v : Valid P) (h b c) : (body h b c P).length+1=P.length := by
  have := v.base_len
  rw [body,tr_len,List.length_drop];omega

theorem body_map (P : Pat) (a : Over h b c f) :
    tr f (body h b c P)=body (f h) (f b) (f c) P := by
  rw [body,body,tr_comp]
  congr 1
  funext x
  rcases x with _|_|x <;> simp [rename,a.add]

theorem base_acts : ActsOn base := by
  intro h b c
  rw [show body h b c base=[Stages.pair h b c] by simp [body,tr,base,mapRow,rename,Stages.pair]]
  exact leading h b c

theorem safe_body (v : Valid P) (_hb : h<b) (bc : b<c) : Safe h b (body h b c P) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,u⟩ := row_mem v (List.mem_of_mem_drop ht)
  constructor
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    unfold rename;split_ifs <;> omega
  intro su
  have low := gap_two u (by simpa [mapRow,suitable] using su)
  have := u.step_fits
  rw [gapHi,mapRow,mapped _ _ (by omega)]
  unfold gapHi at low
  change b≤rename h b c (t.1.getD t.2 0)
  rw [rename,if_neg (by omega),if_neg (by omega)];omega

theorem root_acts (x : ActsOn P) (v : Valid P) : ActsOn (P++[rt (P.length+1)]) := by
  intro h b c
  have l := v.base_len
  have e : tr (rename h b c) [rt (P.length+1)]=
      [translated h b c (c+(body h b c P).length)] := by
    have := body_len v h b c
    simp [tr,rt,mapRow,translated,row,rename,show P.length≠0 by omega];omega
  rw [body_add v,e]
  exact (root _ _ _ _).get (x h b c) rfl

theorem acts_child (x : ActsOn P) (z : Good h b D) (ad : b+D.length=c)
    (y : Good c (c+(body h b c P).length) E) :
    Good h b (D++(body h b c P++E)) :=
  ((x h b c).child y rfl).get z ad

#print axioms leading_call
#print axioms leading
#print axioms body_add
#print axioms body_len
#print axioms body_map
#print axioms base_acts
#print axioms safe_body
#print axioms root_acts
#print axioms acts_child
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
