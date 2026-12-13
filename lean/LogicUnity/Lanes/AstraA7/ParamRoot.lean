import LogicUnity.Lanes.AstraA7.ParamLayer
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {w : World} {x y z : w.Ctx}

theorem entry (per : Persistent w) (x : w.Ctx) (h b c) :
    Stem w x h b c [Stages.pair h b c] := by
  refine ⟨by simp,fun y f a D eq z=>?_⟩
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
  apply Red.step
  intro U _ ad v s
  rw [←List.append_assoc] at v s
  have br := leading_call (z.get hh hb).1 z.1 ((w.high _).trans_lt hh) hb ad eq v
    (stable_prefix v s (List.prefix_append ..))
  apply single _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,List.append_assoc ..,child per z (acted z hh hb le_rfl bc) eq⟩

theorem root (per : Persistent w) (l : Level w) (i) :
    Layer w l i [translated l.h l.b l.c i] := by
  refine ⟨by simp,?_⟩
  intro m f rel a ci D S eq ad z t
  have hh := m.hh
  have hb := m.hb
  have bc := m.bc
  have y := (z.get hh hb).1
  change w.mor l.prev m.prev f ∧ f l.h=m.h ∧ f l.b=m.b ∧ f l.c=m.c at rel
  rw [show tr f [translated l.h l.b l.c i]=[translated m.h m.b m.c (f i)] by
    simp [tr,translated,row,mapRow,a.add,rel.2.1,rel.2.2.1,rel.2.2.2]]
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact ((t.get z eq).get hh hb).1 _ hr
    obtain rfl := List.mem_singleton.mp hr
    simp [translated,row,suitable,gapHi];omega
  apply Red.step
  intro U _ u v s
  rw [←List.append_assoc] at v s
  have br := root_copy y ((w.high _).trans_lt hh) hb u eq (Z:=U++(D++S))
    (by rw [←List.append_assoc];exact List.prefix_append ..) v s
  have k := (t.child per (acted z hh hb bc.le ci) ad).get z eq
  apply single _ (by rw [←List.append_assoc];exact br)
  exact fun _=>⟨_,by simp only [List.append_assoc,tr],k⟩

def Acts (w : World) (U : Pat) := ∀ x h b c,Stem w x h b c (body h b c U)

theorem base_case (per : Persistent w) : Acts w base := by
  intro x h b c
  rw [show body h b c base=[Stages.pair h b c] by simp [body,tr,base,mapRow,rename,Stages.pair]]
  exact entry per _ _ _ _

theorem frame (per : Persistent w) (old : Acts w P) (new : Acts w.push P)
    (v : Valid P) (ad : P.length+1=i) :
    Acts w (seat P i++body i (i+1) (i+2) P) := by
  intro x h b c
  refine ⟨by simp [body,seat],fun y f a D eq z=>?_⟩
  have mor : Uniform.Over h b c f :=
    ⟨a.toMove,(w.high _).trans_lt a.pos,a.lt,a.bc⟩
  rw [body_map _ mor]
  let l : Level w := ⟨y,f h,f b,f c,a.pos,a.lt,a.bc⟩
  let j := f c+(i-2)
  let H := body (f h) (f b) (f c) P
  have len : f c+H.length=j := by
    have : H.length+1=P.length := body_len v _ _ _
    unfold j;omega
  have u := (root per l j).child
    ((new l j (j+1) (j+2)).get (node per l j (j+1)) rfl) rfl
  have t := (u.get (old y _ _ _) len).get z eq
  have hi := v.base_len
  have e : body (f h) (f b) (f c) (seat P i++body i (i+1) (i+2) P) =
      H++([translated (f h) (f b) (f c) j]++
        ([pointRow (f h) (f b) (f c) j (j+1)]++body j (j+1) (j+2) P)) := by
    rw [seat,List.append_assoc P,List.append_assoc P,body_add v,tr_add,tr_add]
    let g := rename (f h) (f b) (f c)
    have e₁ : tr g [rt i]=[translated (f h) (f b) (f c) j] := by
      simp [g,tr,translated,row,rt,mapRow,rename,j,show i≠0 by omega,show i≠1 by omega];omega
    have e₂ : tr g [pt i (i+1)]=[pointRow (f h) (f b) (f c) j (j+1)] := by
      simp [g,tr,pt,pointRow,mapRow,rename,j,show i≠0 by omega,show i≠1 by omega];omega
    rw [e₁,e₂]
    apply congrArg (fun T : Pat=>H++([translated (f h) (f b) (f c) j]++
      ([pointRow (f h) (f b) (f c) j (j+1)]++T)))
    rw [body,body,tr_comp]
    congr 1
    funext n
    simp only [Function.comp_apply]
    rcases n with _|_|n <;> simp [j,rename] <;> split_ifs <;> omega
  rw [e]
  exact t.get a.pos a.lt

#print axioms entry
#print axioms root
#print axioms base_case
#print axioms frame
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
