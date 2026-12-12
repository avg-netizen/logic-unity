import LogicUnity.Lanes.AstraA8.Second

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

/-- The failed interpretation of a clear interval. -/
def Slide (c : ℕ) (o : Op) :=
  c≤o.H.length ∧ (∀ x,o.S x → x≤o.H.length → x≤c) ∧ ∀ x,x≤c → o.f x=x

def Slip (c : ℕ) (X : Pat) :=
  ∃ o V, Slide c o ∧ Test o V ∧ X=o.H++V ∧ Six (o.out V) ∧ ¬A (o.out V)

theorem slip_of_tail (lo : 3≤c) (lt : c<p) (le : p≤H.length+1)
    (v : Valid (H++B)) (g : Clean (H++B)) (a : A (H++B))
    (s : OnRows (band c (H.length+1)) B) (len : H.length≤K.length)
    (ak : A K) (out : Six (K++B.map (mapRow (sh (H.length+1) (K.length-H.length)))))
    (no : ¬A (K++B.map (mapRow (sh (H.length+1) (K.length-H.length))))) :
    Slip c (H++B) := by
  have F := shift_ren (show 3≤H.length+1 by omega) (K.length-H.length)
  exact ⟨⟨H,K,band c (H.length+1),sh (H.length+1) (K.length-H.length),fun _=>True⟩,B,
    ⟨by change c≤H.length;omega,by change ∀ x, band _ _ x → x≤H.length → _;unfold band;omega,
      fun _ l=>if_pos (by omega)⟩,
    ⟨⟨by change 2≤H.length;omega,len,fun _ h=>.inl (by omega),F.fix,fun _ h=>.inr h,
      fun x h=>if_neg (by change H.length<x at h;omega),fun _ _ l=>shift_mono _ _ l⟩,
      List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by change 2≤H.length;omega),
      List.prefix_of_prefix_length_le out.1.starts (List.prefix_append ..) (by change 2≤K.length;omega),
      ak,trivial,s,v,g,a,out.1,out.2.1⟩,rfl,out,no⟩

theorem slip_of_rigid (lo : 3≤c) (lt : c<p) (le : p≤T.length)
    (x : Valid T) (g : Clean T) (a : A T) (s : ClearAt c p T) (n : ¬Flex p T) :
    Slip c T := by
  unfold Flex at n
  push Not at n
  obtain ⟨d,K,i,six,ak,no⟩ := n
  have len := i.len
  have h : (T.take (p-1)).length+1=p := by rw [List.length_take];omega
  have k : (K.take (p+d-1)).length=p+d-1 := by rw [List.length_take];omega
  have eq : K.take (p+d-1)++(T.drop (p-1)).map
      (mapRow (sh ((T.take (p-1)).length+1) ((K.take (p+d-1)).length-(T.take (p-1)).length)))=K := by
    rw [h,show (K.take (p+d-1)).length-(T.take (p-1)).length=d by omega,
      ←i.tailEq,List.take_append_drop]
  have u := slip_of_tail (H:=T.take (p-1)) (B:=T.drop (p-1)) lo lt h.ge
    (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop])
    (by rwa [List.take_append_drop]) (by rw [h];exact s) (by omega) ak (by rwa [eq]) (by rwa [eq])
  rwa [List.take_append_drop] at u

/-- Pull a later interval through the affine part of the link. The cut
in the source is p minus the original translation. -/
theorem pull (lo : 3≤c) (sl : Slide c o) (v : Test o V) (l : Link o V t T r)
    (lt : o.K.length<p) (le : p≤T.length) (cl : ClearAt c p T) (n : ¬Flex p T) :
    ∃ X, TransGen (StepR rawStep) X (o.H++V) ∧ Slip c X ∧
      T.drop (p-1)=(X.drop (p-(o.K.length-o.H.length)-1)).map (mapRow o.f) ∧
      ∃ u, r=mapRow o.f u ∧ A (X++[u]) ∧ RawLiteralReach.Reaches (o.H++V) (X++[u]) ∧
        TransGen (StepR rawStep) X (X++[u]) := by
  obtain ⟨B,rfl,s,x,g,down,source⟩ := l.strict v
  let j := p-(o.K.length-o.H.length)
  let X := o.H++B
  have F := v.ren
  have a := F.le
  have low := sl.1
  have big : o.H.length<j := by unfold j;omega
  have fj : o.f j=p := by rw [F.shift _ big];unfold j;omega
  have tail : (o.out B).drop (p-1)=(X.drop (j-1)).map (mapRow o.f) := by
    rw [←fj];exact F.drop big B
  refine ⟨X,down,?_,tail,source⟩
  unfold Flex at n
  push Not at n
  obtain ⟨d,Y,i,six,ay,no⟩ := n
  have lk := i.len
  have ob : (o.out B).length=o.K.length+B.length := by simp [Op.out]
  have xl : X.length=o.H.length+B.length := List.length_append
  have jl : j≤X.length := by unfold j;omega
  have h : (X.take (j-1)).length+1=j := by rw [List.length_take];omega
  have k : (Y.take (p+d-1)).length=p+d-1 := by rw [List.length_take];omega
  have delta : (Y.take (p+d-1)).length-(X.take (j-1)).length=o.K.length-o.H.length+d := by
    unfold j at *;omega
  have gap (z : R) (m : z∈X.drop (j-1)) (b : ℕ) (mb : b∈z.1) : b≤c ∨ j≤b := by
    have u := s z (tail_drop big B m) b mb
    have clear := cl _ (by rw [tail];exact List.mem_map_of_mem m : mapRow o.f z∈_)
      _ (List.mem_map_of_mem mb)
    by_cases small : b≤o.H.length
    · exact .inl (sl.2.1 _ u small)
    rw [F.shift _ (by omega)] at clear
    unfold j;omega
  have eq : Y.take (p+d-1)++(X.drop (j-1)).map
      (mapRow (sh ((X.take (j-1)).length+1) ((Y.take (p+d-1)).length-(X.take (j-1)).length)))=Y := by
    conv_rhs => rw [←List.take_append_drop (p+d-1) Y,i.tailEq,tail]
    rw [List.map_map,delta,h]
    congr 1
    apply List.map_congr_left
    intro z mz
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro b mb
    simp only [Function.comp_apply]
    rcases gap z mz b mb with small|large
    · rw [sl.2.2 _ small,sh,if_pos (by omega),sh,if_pos (by omega)]
    rw [F.shift _ (by omega),sh,if_neg (by omega),sh,if_neg (by unfold j at large;omega)];omega
  have ax := acc_transGen_iff.mp ((acc_transGen_iff.mpr v.ranked).inv down)
  have u := slip_of_tail (H:=X.take (j-1)) (B:=X.drop (j-1)) lo (show c<j by omega) h.ge
    (by rwa [List.take_append_drop]) (by rwa [List.take_append_drop])
    (by rwa [List.take_append_drop]) (by rw [h];exact gap) (by omega) ay (by rwa [eq]) (by rwa [eq])
  rwa [List.take_append_drop] at u

#print axioms pull
end LogicUnity.Lanes.AstraA8.Transform
