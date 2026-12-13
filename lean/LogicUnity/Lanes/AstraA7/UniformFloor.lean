import LogicUnity.Lanes.AstraA7.UniformPoint
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


def cap (i : ℕ) : R := ([0,1,2,3,i,i+1,i+2],3)
def pair (i : ℕ) : Pat := [pt 3 i,cap i]

theorem cap_branch (hi : 3< i) (ad : U.length+1=i)
    (v : Valid (U++pair i)) (s : Stable (U++pair i)) :
    Branch (U++pair i) (fun _=>U++([pt 3 i]++[pt i (i+1)])) := by
  let Z := U++[pt 3 i]
  let r := Stages.pair 3 i (i+1)
  have eq : U++pair i=Z++[cap i] := by simp [Z,pair]
  rw [eq] at v s ⊢
  have z : Z.length≠1 := by simp [Z];intro e;simp [e] at ad;omega
  have st := stable_prefix v s (List.prefix_append ..)
  have cp : copied (Z++[cap i])=some (Z++[r]) := by
    have pre : base<+:Z := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
      (by change 2≤_;simp [Z];omega)
    obtain ⟨D,e⟩ := pre
    rw [←e]
    apply copied_block (pre:=[([0,1,2],1)]) (blk:=[([0,1,2,3],1)]) (mid:=D)
      (t:=[0,1,2,3,i,i+1,i+2]) (l:=3) (by simp) rfl rfl (by simp;omega)
    simp [optMap,ap,apEntry,fromEnd,r,Stages.pair]
  have ca : case (Z++[cap i])=.M := by
    rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp)]
    unfold cap
    rw [kind_concat z]
    simp
  have ma : M (Z++[cap i])=some (Z++[r]) := by
    simpa [Packets.attach,Packets.faces,r,Stages.pair,suitable] using Packets.M_attach v st cp
  have v' := M_valid v ma
  have cp' : copied (Z++[r])=some (Z++[pt i (i+1)]) := by
    suffices e : copied (U++[pt 3 i]++[]++[r])=some (U++[pt 3 i]++[]++[pt i (i+1)]) by
      simpa [Z] using e
    apply copied_block (pre:=U) (blk:=[pt 3 i]) (mid:=[]) (t:=[3,i,i+1,i+2]) (l:=1)
      (by simp) ad (by simp [fromEnd]) (by simpa [Z] using z)
    simp [optMap,ap,apEntry,fromEnd,pt,hi,show i≠0 by omega,show ¬i<3 by omega,show ¬i+1<3 by omega]
    all_goals omega
  have cb := high_case v' (show 3≤hd r by exact le_rfl) (fits_of_copy v' le_rfl (by simp [cp']))
  have mb : M (Z++[r])=some (Z++[pt i (i+1)]) := by
    simpa [Packets.attach,Packets.faces,pt,suitable] using Packets.M_attach v' st cp'
  rw [←List.append_assoc]
  refine ⟨fun _=>.head (b:=Z++[r]) ⟨0,by erw [rawStep,cb];exact mb⟩
    (.single ⟨0,by erw [rawStep,ca];exact ma⟩),?_⟩
  simp only [forall_const]
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=2)
    (by erw [moves,if_pos ca,ma,Option.bind_some,moves,if_pos cb,mb];rfl)

inductive Lower (i : ℕ) : Pat → Prop
  | start : Lower i (pair i)
  | add {D E : Pat} : Lower i D → Good i (i+D.length) E → Lower i (D++E)

theorem Lower.pos (x : Lower i D) : 0<D.length := by
  induction x with
  | start => simp [pair]
  | add _ _ ih => rw [List.length_append];omega

theorem Lower.shift (x : Lower i D) (hi : 3< i) (d) : Lower (i+d) (tr (sh i d) D) := by
  induction x with
  | start =>
    suffices tr (sh i d) (pair i)=pair (i+d) by rw [this];exact .start
    simp [tr,pair,pt,cap,mapRow,sh,hi,show 2< i by omega,show 1< i by omega,
      show 0< i by omega];omega
  | @add D E a z ih =>
    rw [tr_add]
    apply Lower.add ih
    rw [tr_len,Nat.add_right_comm]
    have r := z.map (show At i (i+D.length) (sh i d) from
      ⟨(Move.shift hi d).after (by omega),by simp [sh];omega,by have := a.pos;simp [sh];omega⟩)
    simpa [sh] using r

inductive Ledger (U : Pat) : Pat → Prop
  | nil : Ledger U U
  | snoc {V D : Pat} : Ledger U V → Lower (V.length+1) D → Ledger U (V++D)

theorem Ledger.trans (x : Ledger U V) (y : Ledger V W) : Ledger U W := by
  induction y with
  | nil => exact x
  | snoc _ a ih => exact .snoc ih a

theorem Ledger.copies (ad : U.length+1=i) (hi : 3< i) (x : Lower i D) (n) :
    Ledger U (U++RawTransientClosure.copies i D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using (Ledger.nil : Ledger U U)
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    apply Ledger.snoc ih
    rw [List.length_append,copies_len,Nat.add_right_comm,ad]
    exact x.shift hi _

#print axioms cap_branch
#print axioms Lower.pos
#print axioms Lower.shift
#print axioms Ledger.trans
#print axioms Ledger.copies

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
