import LogicUnity.Lanes.AstraA7.TwoLow
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- A root is indexed by x=y=2. At a six, x is its upper cut and
y is the target of the moved head. -/
def ReadAt (i : ℕ) (t : R) (x y : ℕ) :=
  (t=rt i ∧ x=2 ∧ y=2) ∨ (2≤x ∧ x<y ∧ y< i ∧ t=([0,1,x,y,i,i+1],3))

def answer (U : Pat) (x p j : ℕ) :=
  [pt p j]++tr (rename p j (j+1)) ((U.drop 1).take (x-2))

theorem answer_eq (hh : 3<h) (hb : h<b) (U : Pat) (x p j : ℕ) :
    tr (action h b j p) ([pt h b]++(body h b (b+1) U).take (x-2))=answer U x p j := by
  have a : tr (action h b j p) [pt h b]=[pt p j] := Frames.image hh hb j p [] 0
  have e : action h b j p ∘ rename h b (b+1)=rename p j (j+1) := by
    funext z
    simp only [Function.comp_apply,action,rename]
    split_ifs <;> omega
  rw [answer,tr_add,a,body,show ∀ L : Pat,
      (tr (rename h b (b+1)) L).take (x-2)=tr (rename h b (b+1)) (L.take (x-2))
      from fun _=>(List.map_take ..).symm,tr_comp,e]

theorem read_call {x y : ℕ} (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (vu : Valid U) (a : ReadAt (U.length+1) t x y) :
    let f := rename h b (b+1)
    let Z := image (V++[pt h b]) f U
    Valid (Z++[mapRow f t]) → Stable (Z++[mapRow f t]) →
    Branch (Z++[mapRow f t]) (fun _=>Z++answer U x (f y) (f (U.length+1))) := by
  intro f Z v s
  let D := [pt h b]++(body h b (b+1) U).take (x-2)
  have d : Safe h b D := by
    intro r hr
    rcases List.mem_append.mp hr with g|g
    · exact ((pointer h b).get hh hb).1 _ g
    exact safe_body vu hb (by omega : b<b+1) _ (List.mem_of_mem_take g)
  have pre : V++D <+: Z := by
    unfold D
    rw [←List.append_assoc]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix ..)
  have len := vu.base_len
  have eq : b+D.length=f x := by
    have e : x≤U.length := by unfold ReadAt at a;omega
    have z : 2≤x := by unfold ReadAt at a;omega
    have size := body_len vu h b (b+1)
    simp [D,f,rename,show x≠0 by omega,show x≠1 by omega];omega
  rw [←answer_eq hh hb]
  have next : f (U.length+1+1)=f (U.length+1)+1 := by simp [f,rename,show U≠[] by intro e;simp [e] at len];omega
  rcases a with ⟨rfl,rfl,rfl⟩|⟨_,_,_,rfl⟩
  · have e : mapRow f (rt (U.length+1))=row h b (f 2) (f (U.length+1)) .root := by
      simp [mapRow,rt,row,next,show f 0=h by rfl,show f 1=b by rfl]
    rw [e] at v s ⊢
    exact root_copy d hh hb ad eq pre v s
  have e : mapRow f ([0,1,x,y,U.length+1,U.length+1+1],3)=
      pointRow h b (f x) (f y) (f (U.length+1)) := by
    simp [mapRow,pointRow,next,show f 0=h by rfl,show f 1=b by rfl]
  rw [e] at v s ⊢
  exact point_copy d hh hb ad eq pre v s

#print axioms answer_eq
#print axioms read_call
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
