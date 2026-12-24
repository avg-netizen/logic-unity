import LogicUnity.CrossRepo.DotEClosureSubcapSweep

/-!
# The exact weaker maximal-family invariant for the native sweep
A pointwise absence of a long pin packet with a farther reachable
point is all the active-base exclusion ever requires. Unlike a
finite universal guard, this condition is closed under arbitrary
unions of initial segments.
-/
namespace LogicUnity.CrossRepo.DotEClosureSubcapCover

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsClosureLimitHorizon
open JointPinsClosureTerminalPin DotEClosureTerminalGuard DotEClosureTerminalSweep
open DotEClosureSubcapSweep
open SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg:OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d r b j c t δ q a w k l : Ω}

/-- Pointwise packet exclusion. Every ordinary/native cofinal
cover implies this; strict-subcap absorbed pieces imply it too.
There is no requirement concerning unrelated pins at a cap. -/
def PacketCover (d r : Ω) : Prop :=
  ∀ u,d<u → u<r → AnyMotion (o) d u →
    ∀ b,PinInterval u b → ∀ v,b<v → Reach u v → False

theorem cover_to_packet (C:CofinalCover (o) d r) : PacketCover hreg d r := by
  intro u du ur M b P v bv R
  obtain ⟨a,p,w,k,da,pb,Q,aw,wk,kb,J,L⟩:=P
  obtain ⟨s,c,su,I,Top⟩:=C u du ur (Q.cofinal da)
  have ma:=Q.active hreg M da
  have K:=I (su.trans da.le) ma J.reach
    (J.motion ((botElem_le hreg _).trans_lt (du.trans da)) aw)
    (bv.trans_le (Top R))
  exact K.2 wk kb

theorem PacketCover.mono (C:PacketCover hreg d r) (jr:j≤r) : PacketCover hreg d j :=
  fun u du uj M b P v bv R=>C u du (uj.trans_le jr) M b P v bv R

theorem PacketCover.extend (C:PacketCover hreg d r)
    (I:ImmediateBetween (o) d r c)
    (Closed:∀ ⦃v y⦄,d<v→v≤c→Reach v y→y≤c)
    (K:c⋖j) : PacketCover hreg d j := by
  intro u du uj M b P v bv R
  rcases lt_or_ge u r with ur|ru
  · exact C u du ur M b P v bv R
  obtain ⟨a,p,w,k,da,pb,Q,aw,wk,kb,J,L⟩:=P
  have ma:=Q.active hreg M da
  have V:=Closed du (K.le_of_lt uj) R
  have H:=I (ru.trans da.le) ma J.reach
    (J.motion ((botElem_le hreg _).trans_lt (du.trans da)) aw) (bv.trans_le V)
  exact H.2 wk kb

/-- The original finite active-base exclusion proof now uses
literally just the pointwise packet invariant, nothing else. -/
theorem PacketCover.exclude (C:PacketCover hreg d r) (P:PinInterval d b)
    (bj:b<j) (R:Reach d j) :
    ∃ A:Finset Ω,(∀ u∈A,u≤j) ∧
      ∀ ⦃F s f⦄,A⊆F → PosCopy s d F f → AnyMotion (o) d (f d) → r≤f d := by
  classical
  obtain ⟨a,p,w,k,da,pb,Q,aw,wk,kb,H,L⟩:=P
  let A:Finset Ω:={d,a,p,w,k,b,j}
  refine ⟨A,?_,?_⟩
  · intro u hu
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [reach_le R,(reach_le L).trans bj.le,pb.trans bj.le,
      (wk.trans (kb.trans bj)).le,(kb.trans bj).le,bj.le,le_rfl]
  intro F s f S PC M
  by_contra! fd
  have dF:d∈F:=S (by simp [A])
  have aF:a∈F:=S (by simp [A])
  have pF:p∈F:=S (by simp [A])
  have wF:w∈F:=S (by simp [A])
  have kF:k∈F:=S (by simp [A])
  have bF:b∈F:=S (by simp [A])
  have jF:j∈F:=S (by simp [A])
  have Packet:PinInterval (f d) (f b):=
    ⟨f a,f p,f w,f k,PC.mono _ dF _ aF da,
      pb.eq_or_lt.elim (fun e=>(congrArg f e).le) (fun e=>(PC.mono _ pF _ bF e).le),
      Q.map PC dF aF pF, PC.mono _ aF _ wF aw, PC.mono _ wF _ kF wk,
      PC.mono _ kF _ bF kb,H.map PC aF wF bF,
      PC.keep 0 _ _ L (fun _ _=>⟨aF,bF⟩)⟩
  exact C _ M.choose_spec.1 fd M _ Packet _ (PC.mono _ bF _ jF bj)
    (PC.keep 0 _ _ R (fun _ _=>⟨dF,jF⟩))

theorem PacketCover.active (C:PacketCover hreg d r) (P:PinInterval d b)
    (bj:b<j) (R:Reach d j) (jr:j≤r) (T:BlockThrough d d j j) :
    ActiveLevel (o) d j := by
  classical
  obtain ⟨A,L,X⟩:=PacketCover.exclude hreg C P bj R
  obtain ⟨G,H,Z⟩:=T
  refine ⟨{d,j} ∪ A ∪ G,?_,?_⟩
  · intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hu
    rcases hu with ((rfl|rfl)|K)|K
    exacts [reach_le R,le_rfl,L _ K,H _ K]
  intro F s f S PC M
  rcases M with E|M
  · exact Z _ (Finset.subset_union_right.trans S) _ _ PC E E.ge
  have ff:=X (Finset.subset_union_right.trans (Finset.subset_union_left.trans S)) PC M
  obtain ⟨a,_,_,_,da,_,_,aw,wk,kb,_⟩:=P
  exact (jr.trans ff).trans
    (PC.mono _ (S (by simp)) _ (S (by simp)) (da.trans (aw.trans (wk.trans (kb.trans bj))))).le

/-- Every strict-subcap swept prefix extends the packet cover,
including the gap branch. No arbitrary exact-cap pin is tested. -/
theorem PacketCover.of_subcap_prefix {u : Ω} (C:PacketCover hreg d j)
    (H:NativeAnchoredPrefix d t δ j u) : PacketCover hreg d u := by
  intro s ds su M b P v bv R
  rcases lt_or_ge s j with sj|js
  · exact C s ds sj M b P v bv R
  obtain ⟨a,p,w,k,sa,pb,Q,aw,wk,kb,J,L⟩:=P
  rcases H s js su with ⟨p',c',ps,sc,_,D⟩|⟨NP,_,_⟩
  · have vc:v≤c':=D.top.2 (reach_trans ((show Reach p' c' from D.top.1).lower ps sc) R)
    exact (D.nativeImmediate _ _ _ (ps.trans sa.le) aw (bv.trans_le vc) J).2 wk kb
  · exact NP _ _ sa Q

/-- A weak maximal family truly closed under unions: unlike a
uniform finite guard property, a pointwise packet exclusion can
be inherited by the supremum. -/
structure MaxPacketCover (d r t δ : Ω) : Prop where
  below : ProtectedBelow (o) d r t δ
  cover : PacketCover hreg d r
  pin : ∃ b,b<r ∧ PinInterval d b
  bounds : ∀ j,ProtectedBelow (o) d j t δ→PacketCover hreg d j→j≤r
  limit : ¬Step r

theorem MaxPacketCover.exists_of_failure (U:QuietObstruction q d t δ)
    (J:LeastObstructionBound δ) (No:¬PathSuccess (o) q d t δ) :
    ∃ r,MaxPacketCover hreg d r t δ := by
  classical
  haveI : NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨b,X⟩:=MaxCover.exists_of_failure hreg U J No
  let A:Set Ω:={j|ProtectedBelow (o) d j t δ ∧ PacketCover hreg d j}
  have bA:b∈A:=⟨X.below,cover_to_packet hreg X.cover.cofinal⟩
  obtain ⟨r,P,T,V⟩:=ProtectedBelow.exists_max_of_family hreg A ⟨b,bA⟩ (fun _ m=>m.1)
  have C:PacketCover hreg d r:=by
    rcases V with h|⟨_,Y⟩
    · exact h.2
    intro u du ur M b P v bv R
    obtain ⟨_,h,uj,_⟩:=Y _ ur
    exact h.2 u du uj M b P v bv R
  obtain ⟨p,pb,Q⟩:=X.pin
  refine ⟨r,P,C,⟨p,pb.trans_le (T _ bA),Q⟩,fun _ H G=>T _ ⟨H,G⟩,?_⟩
  rintro ⟨s,K⟩
  have ds:=K.le_of_lt P.low
  obtain ⟨z,sz,zr,A'⟩:=P.activeLevel ds K.lt
  have zs:=le_antisymm (K.le_of_lt zr) sz
  subst z
  obtain ⟨a,ra,_,M,Early,I,Rows⟩:=unpassed_path_requires_interior_from hreg U J P No
  have H:∀ u,s<u → r≤u:=fun _ su=>le_of_not_gt (K.2 su)
  obtain ⟨w,k,c,D⟩:=InteriorE_sealed_above hreg U P ra M A' H (K.lt.trans ra) I Rows
  have Z:=D.protectedThroughAct_above hreg U J P ra ds A' H (K.lt.trans ra) M Early Rows
  obtain ⟨j,W⟩:=exists_covBy_of_noMaxOrder c
  exact (ra.trans ((reach_le D.reach).trans_lt W.lt)).not_ge
    (T _ ⟨Z.to_below W,PacketCover.extend hreg C (D.immediate_from hreg U ra Rows) Z.through.closed W⟩)

theorem MaxPacketCover.no_seal (X:MaxPacketCover hreg d r t δ)
    (U:QuietObstruction q d t δ) (J:LeastObstructionBound δ)
    (D:InteriorRoof (o) d r a w k c t δ) : ¬BlockThrough d d a c := by
  intro T
  have Y:=D.seal T
  haveI : NoMaxOrder Ω:=hreg.noMaxOrder
  obtain ⟨b,br,B⟩:=X.pin
  obtain ⟨j,K⟩:=exists_covBy_of_noMaxOrder c
  have rc:=D.above.trans D.roof_lt
  have C:=PacketCover.extend hreg X.cover (Y.immediate_from hreg U D.above D.rows)
    (fun _ _=>T.isolates Y.low Y.reach) K
  have R:=(U.limit.reach hreg U.lt.le).2.lower (X.below.low.trans rc).le D.bound
  have A:=PacketCover.active hreg C B (br.trans rc) R K.le
    (roof_blockThrough_from hreg U D.above D.active Y D.rows)
  have P:=Y.protectedThroughAct_of_roof hreg U J X.below D.above A D.active D.early D.rows
  exact (rc.trans K.lt).not_ge (X.bounds _ (P.to_below K) C)

#print axioms cover_to_packet
#print axioms PacketCover.extend
#print axioms PacketCover.exclude
#print axioms PacketCover.of_subcap_prefix
#print axioms MaxPacketCover.exists_of_failure
#print axioms MaxPacketCover.no_seal
end LogicUnity.CrossRepo.DotEClosureSubcapCover
