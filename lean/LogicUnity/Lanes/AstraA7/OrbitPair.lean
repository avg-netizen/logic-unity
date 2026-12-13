import LogicUnity.Lanes.AstraA7.OrbitRoot
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

open RawStableCopy
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 finish_last)
variable {x y z' : ℕ}

/- A9 Completion's pair computation only uses an entry at z and stability
of the prefix with the root. In particular the prefix may contain caps. -/
section
variable {z : ℕ}
theorem pair_copy (xy : x<y) (yz : y<z) (zi : z< i) (sz : 2≤z) (e : P.length+1=i) :
    copied (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (P++[w5 x y z i]++[w5 x y i (i+1)]) := by
  have d : i+1+(i+1)-i=i+2 := by omega
  rw [← List.append_nil (P++[w5 x y z i])]
  apply copied_block (pre:=P) (blk:=[w5 x y z i]) (mid:=[]) (blk':=[w5 x y i (i+1)])
    (t:=[z,i,i+1,i+1+1]) (l:=1) (by simp) e
  · change 1=i+1-i; omega
  · change P.length+1+0 ≠ 1; omega
  · simp [optMap,w5,ap,apEntry,fromEnd,show i ≠ 0 by omega,xy.trans yz,yz,
      zi,show ¬ i<z by omega,show ¬ i+1<z by omega,show ¬ i+1<x by omega,
      show ¬ i+1<y by omega,show ¬ i+1< i by omega,d]

/-- The copied root has gap (y,i). The chain i,z,y inserts exactly z. -/
theorem pair_complete (mem : ∃ H D,P=H++[w4 x y z]++D ∧ H.length+1=z) (yz : y<z) (zi : z< i) (sz : 2≤z) (e : P.length+1=i) :
    let U := P++[w5 x y z i]
    fullcomp (U++[w5 x y i (i+1)]) (U.length+1) =
      AstraA9.frame P x y z i++[w7 x y z i] := by
  let U := P++[w5 x y z i]
  let V := U++[w5 x y i (i+1)]
  have h : U.length=i := by simp [U,e]
  have atI : V.getD (i-1) ([],0)=w5 x y z i := by
    simp [V,U,List.getD_eq_getElem?_getD,show i-1=P.length by omega]
  have atZ : V.getD (z-1) ([],0)=w4 x y z := by
    obtain ⟨H,D,q,d⟩ := mem
    change H.length+1=z at d
    simp [V,U,q,List.getD_eq_getElem?_getD,show z-1=H.length by omega]
  have chain : chainXs V y i i=[i,z,y] := by
    rw [chain_head V (yz.trans zi)]
    have hi : predecessor V i=z := by unfold predecessor; rw [atI]; rfl
    rw [hi,show i-1=i-2+1 by omega,chainXs,if_pos yz,atZ]
    change i::z::chainXs V y (i-2) y = _
    rw [chainXs_stop V (lt_irrefl y)]
  have last : V[U.length]?=some (w5 x y i (i+1)) := by simp [V]
  change fullcomp V (U.length+1)=_
  simp only [fullcomp,Nat.add_sub_cancel,last]
  change comp V (U.length+1) ((chainXs V y i i).drop 1).dropLast=_
  rw [chain]
  change comp V (U.length+1) [z]=_
  simp only [comp,Nat.add_sub_cancel,last,List.insertionSort]
  have tk : V.take U.length=U := by simp [V]
  have dr : V.drop (U.length+1)=[] := by simp [V]
  rw [tk,dr,h]
  simp only [List.map_nil,List.append_nil]
  rfl

end

def duo (l : Site) (i : ℕ) := [rowRoot l i,Stages.pair l.c i (i+1)]

theorem pair (l : Site) (n L i) : Allows (levels n) l L i (duo l i) := by
  refine ⟨by simp [duo],fun o f a t hi _ S e y=>?_⟩
  have q := y.rich
  obtain ⟨hb,bc,hc⟩ := o.ord
  rw [show tr f (duo l i)=[rowRoot o (f i)]++[Stages.pair o.c (f i) (f i+1)] by
    simp [tr,duo,rowRoot,translated,row,Stages.pair,mapRow,a.h,a.b,a.c,t.add,
      (t.after (show i≤ i+1 by omega)).add],←List.append_assoc]
  have r := ((root o n _ _).more e y).rich
  have h := r.get
  refine ⟨h.head.trans (List.prefix_append ..),?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.safe x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable];omega
  · intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact h.high x m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.pair,suitable]
  apply ready_internal r (by change 2≤f i;omega)
  intro V sz v s _
  have ad : (V++S).length+1=f i := by rw [List.length_append];omega
  have mem : ∃ H D,V++S=H++[w4 o.h o.b o.c]++D ∧ H.length+1=o.c := by
    obtain ⟨D,d⟩ := q.get.head
    exact ⟨V,D,by rw [←d,List.append_assoc];rfl,sz⟩
  have u := (read_cap o (n+1) (f i) (f i+1) (L.map f)).join (root o n _ _) rfl
  refine ⟨_,?_,(u.more e y).rich⟩
  rw [←List.append_assoc V] at v s
  have ma := finish_last (stable_prefix v s (List.prefix_append ..)) (pair_copy hb bc hi hc ad)
    (by simp [suitable,w5]) (B:=[w6 o.h o.b o.c (f i) (f i+1),w7 o.h o.b o.c (f i)])
    (by erw [pair_complete mem bc hi hc ad,AstraA9.frame,List.append_assoc (_++[_])];rfl)
  simp only [List.append_assoc] at ma ⊢;exact ma

#print axioms pair_copy
#print axioms pair_complete
#print axioms pair
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
