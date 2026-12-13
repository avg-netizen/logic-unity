import LogicUnity.CrossRepo.RawThreePairCapsuleControl
import LogicUnity.Lanes.AstraA7.Stages

/-! The earlier read in the width-ten face is
equivariant only when the three actual rows are
retained. Validity recovers the affine coordinates
of those rows, even from a non-affine old map. -/
namespace LogicUnity.CrossRepo.RawThreePairFirst
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawStableSweep RawStableCopy RawStableFrontier RawAffineTransient

def movedFace (a b c x h j k p : ℕ) : Row×ℕ :=
  ([a,b,c,x,x+3,h,j,k,p,p+1],5)
def readPacket (a b c x : ℕ) : Pat := Stages.block [a,b] c x 0 2

theorem moved_capsule_literal {P U V : Pat} {f : ℕ→ℕ} (valid : Valid P)
    (read : P=U++exactCapsule.map (mapRow f)++V) (pin : U.length+1=f 3)
    (stop : (exactCapsule.map (mapRow f)).length+f 3=f 6) :
    exactCapsule.map (mapRow f)=readPacket (f 0) (f 1) (f 2) (f 3) ∧ f 6=f 3+3 := by
  subst P
  let D := exactCapsule.map (mapRow f)
  have dl : D.length=3 := rfl
  have row (j : ℕ) (small : j<3) :
      RowAt (U.length+j+1) (D.getD j ([],0)) := by
    have inside : U.length+j<(U++D++V).length := by simp only [List.length_append,dl];omega
    have info : RowAt (U.length+j+1) ((U++D++V).getD (U.length+j) ([],0)) := by
      rw [List.getD_eq_getElem _ _ inside]
      exact valid.rows _ inside
    rw [List.getD_append _ _ _ _ (by simp only [List.length_append,dl];omega),
      List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left] at info
    exact info
  have at0 := row 0 (by decide)
  have at1 := row 1 (by decide)
  have a := at0.next
  have b := at1.next
  change f 4=U.length+1+1 at a
  change f 5=U.length+1+1+1 at b
  have len : f 6=f 3+3 := by simp [exactCapsule] at stop;omega
  refine ⟨?_,len⟩
  change [([f 0,f 1,f 2,f 3,f 4],2),([f 2,f 3,f 4,f 5],1),
      ([f 2,f 3,f 5,f 6],1)]=_
  rw [a,b,len,pin]
  rfl

set_option maxHeartbeats 1500000 in
private theorem moved_face_ap {a b c x h j k p : ℕ}
    (ab : a<b) (bc : b<c) (cx : c<x) (xp : x+3<h) (hj : h<j) (jk : j<k) (kp : k<p) :
    optMap (fun r : Row×ℕ=>(ap r.1 (movedFace a b c x h j k p).1 5).map (fun s=>(s,r.2)))
      (readPacket a b c x)=some (readPacket h j k p) := by
  let t := (movedFace a b c x h j k p).1
  have ord : Increasing t := by simp [t,movedFace,Increasing,List.pairwise_cons];omega
  have e (n : ℕ) (lo : x≤n) (hi : n≤x+3) : apEntry t 5 n=some (p+n-x) :=
    entry_affine ord (by change 7≤10;decide) lo hi
  have ea : apEntry t 5 a=some h := by
    have aB : a≠b := by omega
    have aC : a≠c := by omega
    simp [t,movedFace,apEntry,fromEnd,List.getD,show ¬x+3<a by omega,show a<x by omega]
  have eb : apEntry t 5 b=some j := by
    have bA : b≠a := by omega
    simp [t,movedFace,apEntry,fromEnd,List.getD,show ¬ x+3<b by omega,show ¬ b<a by omega,
      show b<x by omega,bA,ab.ne]
  have ec : apEntry t 5 c=some k := by
    have cA : c≠a := by omega
    have cB : c≠b := by omega
    simp [t,movedFace,apEntry,fromEnd,List.getD,show ¬ x+3<c by omega,show ¬ c<a by omega,
      show c<x by omega,cA,cB,(ab.trans bc).ne,bc.ne]
  change optMap (fun r : Row×ℕ=>(ap r.1 t 5).map (fun s=>(s,r.2)))
    [([a,b,c,x,x+1],2),([c,x,x+1,x+2],1),([c,x,x+2,x+3],1)]=
    some [([h,j,k,p,p+1],2),([k,p,p+1,p+2],1),([k,p,p+2,p+3],1)]
  have guard : ¬(t.length<5+2 ∨ fromEnd t (5+2)=0) := by change ¬(10<7 ∨ x=0);omega
  have e0 : apEntry t 5 x=some p := by rw [e x (by omega) (by omega),Nat.add_sub_cancel]
  have e1 : apEntry t 5 (x+1)=some (p+1) := by rw [e _ (by omega) (by omega)];congr 1;omega
  have e2 : apEntry t 5 (x+2)=some (p+2) := by rw [e _ (by omega) (by omega)];congr 1;omega
  have e3 : apEntry t 5 (x+3)=some (p+3) := by rw [e _ (by omega) (by omega)];congr 1;omega
  simp [ap,guard,optMap,ea,eb,ec,e0,e1,e2,e3]

/-- A moved old read gives exactly the native
two-pair write, and completion does not insert
additional rows at this predecessor anchor. -/
theorem moved_wide_face {P U V : Pat} {f : ℕ→ℕ} {h j k p : ℕ}
    (pin : P.length+1=p) (enter : U.length+1=f 3)
    (exit : (exactCapsule.map (mapRow f)).length+f 3=f 6)
    (read : P=U++exactCapsule.map (mapRow f)++V)
    (pred : predecessor P k=j) (st : Stable P)
    (v : Valid (P++[([f 0,f 1,f 2,f 3,f 6,h,j,k,p,p+1],5)])) :
    Raw.case (P++[([f 0,f 1,f 2,f 3,f 6,h,j,k,p,p+1],5)])=.M ∧
    M (P++[([f 0,f 1,f 2,f 3,f 6,h,j,k,p,p+1],5)])=
      some (P++readPacket h j k p) := by
  have pl : 3 ≤ P.length := by rw [read];simp [exactCapsule] <;> omega
  have drop := v.dropLast (by simp only [List.length_append,List.length_singleton];omega)
  have vv : Valid P := by simpa only [List.dropLast_concat] using drop
  obtain ⟨shape,validExit⟩ := moved_capsule_literal vv read enter exit
  rw [validExit] at v ⊢
  let a := f 0
  let b := f 1
  let c := f 2
  let x := f 3
  let r := movedFace a b c x h j k p
  change Valid (P++[r]) at v
  change Raw.case (P++[r])=.M ∧ M (P++[r])=some (P++readPacket h j k p)
  have inc := (rowAt_last v).increasing
  have all : a<b ∧ b<c ∧ c<x ∧ x+3<h ∧ h<j ∧ j<k ∧ k<p := by
    simp [r,movedFace,Increasing,List.pairwise_cons] at inc
    omega
  obtain ⟨ab,bc,cx,xh,hj,jk,kp⟩ := all
  have src : ((P++[r]).drop (x-1)).take 3=readPacket a b c x := by
    conv_lhs => rw [read,shape,List.append_assoc,List.append_assoc]
    rw [show x-1=U.length by change f 3-1=_;omega,List.drop_left,
      List.take_append_of_le_length (by rfl)]
    rfl
  have cp : copied (P++[r])=some (P++readPacket h j k p) := by
    have z : P.length≠1 := by change U.length+1=x at enter;omega
    rw [show r=(r.1,r.2) from rfl,copied_concat z,copiedWith]
    change (if 10<7 ∨ x<1 then none else
      (optMap (fun s : Row×ℕ=>(ap s.1 r.1 5).map (fun t=>(t,s.2)))
        (((P++[r]).drop (x-1)).take (x+3-x))).map ((P++[r]).dropLast++·))=_
    rw [if_neg (by omega),show x+3-x=3 by omega,src,List.dropLast_concat,
      moved_face_ap ab bc cx xh hj jk kp]
    rfl
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp),
      show r=(r.1,r.2) from rfl,kind_concat (by omega)]
    simp [r,movedFace]
  apply M_of_triv cp
  intro t member suit
  rcases List.mem_append.mp member with old|new
  · exact st _ _ old suit
  change t∈[([h,j,k,p,p+1],2),([k,p,p+1,p+2],1),([k,p,p+2,p+3],1)] at new
  simp only [List.mem_cons,List.not_mem_nil,or_false] at new
  rcases new with rfl|rfl|rfl
  · apply triv_of_predecessor (by change j<k;omega)
    change predecessor (P++readPacket h j k p) k≤j
    unfold predecessor at *
    rw [List.getD_append _ _ _ _ (by omega),pred]
  · simp [suitable] at suit
  · simp [suitable] at suit

#print axioms moved_capsule_literal
#print axioms moved_wide_face
end LogicUnity.CrossRepo.RawThreePairFirst
