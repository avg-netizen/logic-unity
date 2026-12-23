import LogicUnity.CrossRepo.DotCrossRootJunkUnion
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawFrozenSuffixCopy RawIsolatedProduct
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk
open _root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open scoped Ordinal
open Tm
variable {P Q U D : Pat} {x y : O} {i j : CutAddr}

def Ready (P : Pat) : Prop := ∃ K,∀ k,K≤k→Some' fun f=>unionComp f k P

theorem Ready.alt (V : Valid P) {K : ℕ}
    (H : ∀ k,K≤k→Some' fun f=>unionAlt (unionComp f k) f (k+1) P) : Ready P := by
  refine ⟨K+1,?_⟩
  rintro (_|k) L
  · omega
  obtain ⟨N,H⟩:=H k (by omega)
  refine ⟨N,fun f F=>?_⟩
  show (unionComp f (k+1) P).isSome=true
  unfold unionComp
  rw [if_pos (valid_iff_syntax.mp V)]
  exact H f F

theorem Ready.leaf (V : Valid P) {K : ℕ} (H : ∀ k,K≤k→Some' fun f=>unionLeaf f (k+1) P) : Ready P := by
  refine .alt V (K:=K) fun k L=>?_
  obtain ⟨N,H⟩:=H k L
  exact ⟨N,fun f F=>orElse_left (orElse_left (orElse_left (H f F)))⟩

theorem Ready.clear (V : Valid P) (C : Clear P) : Ready P := by
  obtain ⟨N,H⟩:=clearName_halts V C
  exact .leaf V (K:=0) fun _ _=>⟨N,fun f l=>orElse_left (orElse_left (H f l))⟩

theorem Ready.composite (H : CompositeInput P) : Ready P := by
  obtain ⟨K,D⟩:=_root_.LogicUnity.CrossRepo.RoadCrossRoot.Compose.CompositeInput.done H
  refine .leaf (input_valid H) (K:=K) fun k L=>?_
  obtain ⟨N,F⟩:=D (k+1) (by omega)
  exact ⟨N,fun f l=>orElse_left (orElse_right (F f l))⟩

theorem Ready.word (V : Valid P) (H : AllW P) : Ready P := by
  obtain ⟨K,H⟩:=allWS_solves H
  refine .leaf V (K:=K) fun k L=>⟨0,fun f l=>orElse_right ?_⟩
  rw [Option.isSome_map]
  exact H (k+1) (by omega)

theorem Ready.settle (H : Ready P) : ∃ K,∀ k,K≤k→∃ i x,Settles (fun f=>unionComp f k P) i∧denotesE epsStep i x := by
  obtain ⟨K,H⟩:=H
  refine ⟨K,fun k L=>?_⟩
  obtain ⟨i,S⟩:=(unionComp_ev k P).settle (H k L)
  obtain ⟨_,x,_,D⟩:=unionComp_sound _ k (S.choose_spec _ le_rfl)
  exact ⟨i,x,S,D⟩

theorem Ready.sum (eu : Ready U) (ed : Ready (base++D)) (vu : Valid U) (vd : Valid (base++D))
    (s : Stable U) (d : Isolated D) : Ready (inflate U D) := by
  rcases eq_or_ne D [] with rfl|dn
  · simpa [inflate,Lift] using eu
  have two := vu.base_len
  rcases two.lt_or_eq with two|two
  swap
  · obtain ⟨E,e⟩ := vu.starts
    have : E = [] := by
      have := congrArg List.length e
      rw [List.length_append,show base.length = 2 from rfl] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [List.append_nil] at e
    subst e
    have e : inflate base D = base++D := by
      show base++Lift 0 D = base++D
      rw [_root_.LogicUnity.CrossRepo.RoadCrossRoot.Walk.lift_zero]
    rwa [e]
  have dp := List.length_pos_iff.mpr dn
  obtain ⟨K,eu⟩:=eu.settle
  obtain ⟨M,ed⟩:=ed.settle
  refine .alt (inflate_valid vu vd) (K:=max K M) fun k L=>?_
  obtain ⟨i,x,su,du⟩:=eu k (by omega)
  obtain ⟨j,y,sd,dd⟩:=ed k (by omega)
  obtain ⟨m,sm,_⟩:=addR_settles epsilon_jump du dd
  obtain ⟨N,H⟩:=su.bind (q:=fun f i=>(unionComp f k (base++D)).bind fun j=>addR epsStep f i j)
    (sd.bind (q:=fun f j=>addR epsStep f i j) sm)
  refine ⟨N,fun f hf=>orElse_left (orElse_right ?_)⟩
  have ln : (inflate U D).length=U.length+D.length := by simp [inflate,Lift]
  refine firstSome_hits (c:=U.length) ?_ (by omega)
  have t : (inflate U D).take U.length=U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length)=D := by rw [inflate,List.drop_left];exact unLift_lift _ _
  unfold sumAt
  dsimp only
  rw [t,r,if_pos ⟨⟨two,by omega⟩,rfl,(stableOK_iff vu).mpr s,isolatedOK_iff.mpr d⟩]
  have w := H f hf
  dsimp only at w
  rw [w];rfl

theorem Ready.times (ed : Ready (base++D)) (vd : Valid (base++D)) (s : Stable (base++D))
    (d : Isolated D) (l : 0<D.length) : Ready (omegaPointer D) := by
  obtain ⟨M,ed⟩:=ed.settle
  refine .alt (omega_valid vd l) (K:=M) fun k L=>?_
  obtain ⟨j,y,sd,dd⟩:=ed k L
  obtain ⟨m,sm,_⟩:=timesOmegaR_settles epsilon_jump dd
  obtain ⟨N,H⟩:=sd.bind (q:=fun f j=>timesOmegaR epsStep f j) sm
  refine ⟨N,fun f hf=>orElse_left (orElse_left (orElse_right ?_))⟩
  have e : (omegaPointer D).dropLast.drop 2=D := by unfold omegaPointer;rw [List.dropLast_concat];rfl
  unfold omegaName
  dsimp only
  rw [e,if_pos ⟨rfl,(stableOK_iff vd).mpr s,isolatedOK_iff.mpr d,l⟩]
  have w := H f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

theorem Ready.back (eq : Ready Q) (v : Valid P) (w : Unary P Q) : Ready P := by
  obtain ⟨M,eq⟩:=eq.settle
  refine .alt v (K:=M) fun k L=>?_
  obtain ⟨j,y,sq,dq⟩:=eq k L
  obtain ⟨m,sm⟩:=backR_settles epsilon_jump P dq
  obtain ⟨N,H⟩:=sq.bind (q:=fun f i=>backR epsStep f P i) sm
  refine ⟨N,fun f hf=>orElse_right ?_⟩
  unfold backName
  rw [childOf_iff.mpr w,Option.bind_some]
  have w := H f hf
  dsimp only at w
  exact (congrArg Option.isSome w).trans rfl

/-- Full recursive closure of the former disjoint translator classes,
including the new decidable M-free class. -/
inductive UnionInput : Pat→Prop
  | clear {P : Pat} : Valid P→Clear P→UnionInput P
  | composite {P : Pat} : CompositeInput P→UnionInput P
  | word {P : Pat} : Valid P→AllW P→UnionInput P
  | sum {U D : Pat} : UnionInput U→UnionInput (base++D)→Stable U→Isolated D→UnionInput (inflate U D)
  | times {D : Pat} : UnionInput (base++D)→Stable (base++D)→Isolated D→0<D.length→UnionInput (omegaPointer D)
  | back {P Q : Pat} : UnionInput Q→Valid P→Unary P Q→UnionInput P

theorem UnionInput.valid {P : Pat} (H : UnionInput P) : Valid P := by
  induction H with
  | clear V _=>exact V
  | composite H=>exact input_valid H
  | word V _=>exact V
  | sum _ _ _ _ V W=>exact inflate_valid V W
  | times _ _ _ L V=>exact omega_valid V L
  | back _ V _ _=>exact V

theorem UnionInput.ready {P : Pat} (H : UnionInput P) : Ready P := by
  induction H with
  | clear V C=>exact .clear V C
  | composite H=>exact .composite H
  | word V H=>exact .word V H
  | sum A B S D IH JH=>exact IH.sum JH A.valid B.valid S D
  | times A S D L IH=>exact IH.times A.valid S D L
  | back _ V W IH=>exact IH.back V W

theorem unionName_halts (H : UnionInput P) : ∃ N,∀ f,N≤f→(unionName f P).isSome=true := by
  obtain ⟨K,d⟩:=H.ready
  obtain ⟨N,H⟩:=d K le_rfl
  exact ⟨max N K,fun f hf=>firstSome_hits (c:=K) (H f (by omega)) (by omega)⟩

theorem unionName_cmp {f g : ℕ} (H : unionName f P=some i) (J : unionName g Q=some j)
    (R : HasRankRaw P x) (S : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨_,_,r,d⟩:=unionName_sound H
  obtain ⟨_,_,s,e⟩:=unionName_sound J
  rw [hasRankRaw_unique R r,hasRankRaw_unique S s]
  exact cmpE_spec epsilon_jump d e

#print axioms UnionInput.ready
#print axioms unionName_halts
#print axioms unionName_cmp
end LogicUnity.CrossRepo.DotCrossRootJunkWord
