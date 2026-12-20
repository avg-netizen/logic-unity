import LogicUnity.CrossRepo.DotWilkenBridgePacketFanRealize
import LogicUnity.CrossRepo.DotWilkenBridgeTailNestedRank

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketFanMinimum
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnCarlsonIncompressible (IsIsoOn IsCovering)
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanDecode
open DotWilkenBridgePacketFanRealize DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgeExactRelativeGridFan (leastRack)
open DotWilkenBridgePairedFanLandmarks (fanCut)
open Alexander313.Wilken.PureRelations (R1_iff_finiteReflection)
open Wilken2021 (IsEps)

noncomputable section
set_option maxHeartbeats 2300000

def FiniteRootedDemand (R : Rows) (D : O→O→Prop) : Prop :=
  (∀ x e, D x e → 0<x ∧ x≤e ∧ R 1 x e) ∧
  (∀ x e, D x e → ∃ S : Finset O, x∈S ∧ e∈S ∧
    (∀ p∈S,x≤p ∧ p≤e) ∧ ∀ f, IsIsoOn R S f → D (f x) (f e))

def DecoratedFan (R : Rows) (D : O→O→Prop) (n : Nat) (d : O) : Prop :=
  ∃ r x e, Packet R r x e d ∧ LinkedTargets R r d (n+2) ∧ D x e

def Donor (R : Rows) (n : Nat) (t a : O) : Prop :=
  t<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧ GridFanHere R a n

theorem decorate_reflect_before_host {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D)
    {a r x e d : O} (aA : a<A) (K : kappaVal R a=a)
    (ra : a≤r) (da : d<lhVal a) {n : Nat}
    (P : Packet R r x e d) (H : LinkedTargets R r d (n+2)) (W : D x e) :
    ∃ b<a, DecoratedFan R D n b := by
  obtain ⟨l,len,Lp,Lt⟩ := H
  obtain ⟨T,xT,eT,TB,TC⟩ := D0.2 x e W
  let U := insert r (insert d (T∪l.toFinset))
  have Tsub : T⊆U := Finset.subset_union_left.trans
    ((Finset.subset_insert d _).trans (Finset.subset_insert r _))
  have rU : r∈U := by simp [U]
  have dU : d∈U := by simp [U]
  have xU := Tsub xT
  have eU := Tsub eT
  have lU (p : O) (pL : p∈l) : p∈U := by
    refine Finset.subset_insert _ _ (Finset.subset_insert _ _ ?_)
    exact Finset.mem_union_right _ (List.mem_toFinset.2 pL)
  have B (p : O) (hp : p∈U) : p<lhVal a := by
    rcases Finset.mem_insert.1 hp with rfl|hp
    · exact P.1.le.trans_lt (P.2.1.trans_lt (P.2.2.1.trans_lt da))
    rcases Finset.mem_insert.1 hp with rfl|hp
    · exact da
    rcases Finset.mem_union.1 hp with pT|pL
    · exact (TB p pT).2.trans_lt (P.2.2.1.trans_lt da)
    · exact (Lt p (List.mem_toFinset.1 pL)).2.1.trans_lt da
  have A1 : R 1 a (lhVal a) := by
    have J : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
    simpa only [K] using J
  have ag := RnWilken313.agree hR
  rw [ag.1] at A1
  obtain ⟨f,F,_,S⟩ := ((R1_iff_finiteReflection a (lhVal a)).1 A1).2 U B
  have ORD (p : O) (pU : p∈U) (q : O) (qU : q∈U) : f p<f q ↔ p<q := S.2.1 p pU q qU
  have R1 (p : O) (pU : p∈U) (q : O) (qU : q∈U) : R 1 (f p) (f q) ↔ R 1 p q := by
    rw [ag.1]; exact S.2.2.1 p pU q qU
  have R2 (p : O) (pU : p∈U) (q : O) (qU : q∈U) : R 2 (f p) (f q) ↔ R 2 p q := by
    rw [ag.2]; exact S.2.2.2 p pU q qU
  have wl (p : O) (pU : p∈U) (q : O) (qU : q∈U) (H : p≤q) : f p≤f q := by
    rcases H.lt_or_eq with J|rfl
    · exact ((ORD p pU q qU).2 J).le
    · exact le_rfl
  obtain ⟨RX,XE,ED,RD,XE1,RX2⟩ := P
  have P' : Packet R (f r) (f x) (f e) (f d) :=
    ⟨(ORD _ rU _ xU).2 RX,wl _ xU _ eU XE,wl _ eU _ dU ED,
      (R2 _ rU _ dU).2 RD,(R1 _ xU _ eU).2 XE1,fun J=> RX2 ((R2 _ rU _ xU).1 J)⟩
  have H' : LinkedTargets R (f r) (f d) (n+2) := by
    refine ⟨l.map f,by simpa using len,?_,?_⟩
    · apply List.pairwise_map.2
      exact Lp.imp_of_mem fun hp hq Z=>⟨(ORD _ (lU _ hp) _ (lU _ hq)).2 Z.1,
        (R1 _ (lU _ hp) _ (lU _ hq)).2 Z.2⟩
    · intro q Q
      obtain ⟨y,Y,rfl⟩ := List.mem_map.1 Q
      exact ⟨(ORD _ rU _ (lU _ Y)).2 (Lt y Y).1,wl _ (lU _ Y) _ dU (Lt y Y).2.1,
        (R2 _ rU _ (lU _ Y)).2 (Lt y Y).2.2⟩
  have W' : D (f x) (f e) :=
    TC f ⟨fun p pT q qT=>(ORD p (Tsub pT) q (Tsub qT)).2,
      fun p pT q qT=>(R1 p (Tsub pT) q (Tsub qT)).symm,
      fun p pT q qT=>(R2 p (Tsub pT) q (Tsub qT)).symm⟩
  exact ⟨f d,F d dU,f r,f x,f e,P',H',W'⟩

theorem decorated_fan_lower_donor {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {t : O}
    (T : IsLeast {e | ∃ x, D x e} t) {b d : O} (B : b≤nativeChainIndex 1)
    (DB : d<b) {n : Nat} (F : DecoratedFan R D n d) :
    ∃ a<b, Donor R n t a := by
  obtain ⟨r,x,e,P,H,W⟩ := F
  obtain ⟨a,ab,E,Fan,g,G,GB⟩ := decorated_fan_has_earlier_donor hR B DB P H
  obtain ⟨S,xS,eS,SB,SC⟩ := D0.2 x e W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    G p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W' : D (g x) (g e) := SC g ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  exact ⟨a,ab,(T.2 ⟨g x,W'⟩).trans_lt (GB e P.2.1 le_rfl).2,ab.trans_le B,E,Fan⟩

/-- A least donor strictly above the least signed payload top has no
slack in either its native μ cutoff or its outer wall. Both statements
follow by reflecting the *decorated* fan, not by forgetting the payload. -/
theorem least_guarded_donor_exact_mu_and_wall {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {t : O}
    (T : IsLeast {e | ∃ x, D x e} t) {a : O} {n : Nat} (M : IsLeast {a | Donor R n t a} a) :
    muVal R a=fanCut a n ∧ lhVal a=nuVal R a (fanCut a n)+leastRack a (n+1) := by
  obtain ⟨ta,aH,E,Fan⟩ := M.1
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have cut : fanCut a n≤muVal R a := (native_grid_fan_exact_cut hR aA E K n).1 Fan
  let v := nuVal R a (fanCut a n)
  let d := v+leastRack a (n+1)
  obtain ⟨x,W⟩ := T.1
  obtain ⟨X,XT,XR⟩ := D0.1 x t W
  obtain ⟨P,L,H,room⟩ := sharp_fan_carries_signed_payload hR aA E K n cut X XT ta XR
  obtain ⟨S,xS,tS,SB,SC⟩ := D0.2 x t W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W' : D (v+x) (v+t) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon E
  have va : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aA ai cut).1.1
  have No : ¬ d<lhVal a := by
    intro DD
    obtain ⟨q,qa,Q⟩ := decorate_reflect_before_host hR D0 aA K va DD P H W'
    obtain ⟨b,ba,BD⟩ := decorated_fan_lower_donor hR D0 T aH.le qa Q
    exact ba.not_ge (M.2 BD)
  have B := (sharp_fan_at_cut hR aA E K n cut).1
  have Ld := ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨_,cut,B⟩).2
  exact ⟨cut.antisymm' (le_of_not_gt fun J=>No (room J)),(le_of_not_gt No).antisymm Ld⟩

/-- Sharp lower bound among *all* decorated roofs, not just normalized
ones in the least donor's component. -/
theorem least_decorated_fan_roof {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {t : O}
    (T : IsLeast {e | ∃ x, D x e} t) {a : O} {n : Nat} (M : IsLeast {a | Donor R n t a} a) :
    IsLeast {d | DecoratedFan R D n d} (nuVal R a (fanCut a n)+leastRack a (n+1)) := by
  obtain ⟨ta,aH,E,Fan⟩ := M.1
  have HH := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have cut : fanCut a n≤muVal R a := (native_grid_fan_exact_cut hR aA E K n).1 Fan
  obtain ⟨mu,wall⟩ := least_guarded_donor_exact_mu_and_wall hR D0 T M
  let v := nuVal R a (fanCut a n)
  let d := v+leastRack a (n+1)
  have DH : d<nativeChainIndex 1 := wall.symm.trans_lt
    (HeightStopsThroughChain3.lhVal_lt_eps_of_le_nativeChainIndex_one hR HH.2.1 le_rfl a aH)
  obtain ⟨x,W⟩ := T.1
  obtain ⟨X,XT,XR⟩ := D0.1 x t W
  obtain ⟨P,L,H,_⟩ := sharp_fan_carries_signed_payload hR aA E K n cut X XT ta XR
  obtain ⟨S,xS,tS,SB,SC⟩ := D0.2 x t W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W' : D (v+x) (v+t) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  refine ⟨⟨v,v+x,v+t,P,H,W'⟩,?_⟩
  rintro b ⟨r,x,e,P0,H0,W0⟩
  by_contra! BD
  have bH := BD.trans DH
  obtain ⟨c,cH,EC,i,I,f,g,F,V,FD,G,GB⟩ :=
    packet_descends_with_outer_chart hR (b:=nativeChainIndex 1) le_rfl bH P0
  have cA := cH.trans (nativeChainIndex_lt_A 1)
  have KC := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR cH.le EC
  obtain ⟨S,xS,eS,SB,SC⟩ := D0.2 x e W0
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    G p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W : D (g x) (g e) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  have TC := (T.2 ⟨g x,W⟩).trans_lt (GB e P0.2.1 le_rfl).2
  have FF := linked_targets_copy F H0
  rw [V] at FF
  obtain ⟨l,N,Grid,U⟩ := decode_linked_nu_targets hR cA EC KC I FF
  have GU : GridFanHere R c n := ⟨i,I,l,N,Grid,fun x hx=>(U x hx).1⟩
  have AC := M.2 ⟨TC,cH,EC,GU⟩
  rcases AC.lt_or_eq with L|eq
  · have R0 := (nuVal_mem_nuSet hR (DotAnswerCoreWall.admissible_epsilon EC).1 cA
      (DotAnswerCoreWall.admissible_epsilon EC).2 I).1.1
    have rB := P0.1.le.trans (P0.2.1.trans P0.2.2.1)
    have J := (lhVal_lt_kappaVal_of_lt hR L cA).le.trans (R0.trans_eq V.symm)
    exact BD.not_ge ((wall ▸ J).trans ((F.le le_rfl rB le_rfl).trans FD))
  · subst c
    have IQ : i≤fanCut a n := I.trans_eq mu
    have EI : i=fanCut a n := IQ.antisymm (le_of_not_gt fun IL=>
      linked_fan_cannot_begin_before_sharp_cut hR aA E K n cut IL l N Grid
        (fun x hx=>(U x hx).1))
    subst i
    have Vb : v≤f b := V.symm.trans_le (F.le le_rfl (P0.1.le.trans (P0.2.1.trans P0.2.2.1)) le_rfl)
    have Top := DotWilkenBridgeExactRelativeGridFan.grid_chain_minimum_top E
      (n+1) l (f b-v) N Grid (fun x hx=>(add_le_add_iff_left v).1
        ((U x hx).2.trans_eq (Ordinal.add_sub_cancel_of_le Vb).symm))
    have roof : d≤f b := ((add_le_add_iff_left v).2 Top).trans_eq (Ordinal.add_sub_cancel_of_le Vb)
    exact BD.not_ge (roof.trans FD)

/-- Every finite rooted payload whose least top is below the first
three-chain host has guarded donors at every finite linked width.
Use the host's own cap to realize a strict chart and then reflect it. -/
theorem guarded_donor_exists_for_every_payload {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {t : O}
    (T : IsLeast {e | ∃ x, D x e} t) (TH : t<nativeChainIndex 1) (n : Nat) :
    ∃ a, Donor R n t a := by
  let a := nativeChainIndex 1
  have aA := nativeChainIndex_lt_A 1
  obtain ⟨_,E,μ⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have K := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  let b := HeightStopsTerminalCaps.nextEps a
  have EB := HeightStopsTerminalCaps.nextEps_isEps a
  have RB := DotWilkenBridgeExactRelativeGridFan.rootPower_below E n
  have Z : (ω:O)^DotWilkenBridgeExactRelativeGridFan.rootPower a n<b :=
    ((isNormal_opow one_lt_omega0).strictMono RB).trans_eq EB
  have J : fanCut a n<b := ((isNormal_opow one_lt_omega0).strictMono
    ((NativeMuFirstLevel.eps_limit EB (Wilken2021.one_lt_of_eps EB).pos).add_one_lt Z)).trans_eq EB
  have Strict : fanCut a n<muVal R a := J.trans_le μ
  obtain ⟨x,W⟩ := T.1
  obtain ⟨X,XT,XR⟩ := D0.1 x t W
  obtain ⟨P,L,G,room⟩ := sharp_fan_carries_signed_payload hR aA E K n Strict.le X XT TH XR
  let v := nuVal R a (fanCut a n)
  obtain ⟨S,xS,tS,SB,SC⟩ := D0.2 x t W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W' : D (v+x) (v+t) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon E
  have va : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aA ai Strict.le).1.1
  obtain ⟨d,dA,DD⟩ := decorate_reflect_before_host hR D0 aA K va (room Strict) P G W'
  obtain ⟨c,_,HD⟩ := decorated_fan_lower_donor hR D0 T (b:=a) le_rfl dA DD
  exact ⟨c,HD⟩

/-- If a specified epsilon has strictly more than the required native
μ, the first guarded donor is strictly earlier. The witness is the
same signed decorated fan reflected across that epsilon. -/
theorem guarded_donor_exists_below_strict_cap {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {t : O}
    (T : IsLeast {e | ∃ x, D x e} t) {a : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (TA : t<a) (n : Nat)
    (Strict : fanCut a n<muVal R a) :
    ∃ b<a, Donor R n t b := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨x,W⟩ := T.1
  obtain ⟨X,XT,XR⟩ := D0.1 x t W
  obtain ⟨P,L,G,room⟩ := sharp_fan_carries_signed_payload hR aA E K n Strict.le X XT TA XR
  let v := nuVal R a (fanCut a n)
  obtain ⟨S,xS,tS,SB,SC⟩ := D0.2 x t W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have W' : D (v+x) (v+t) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon E
  have va : a≤v := K.symm.trans_le (nuVal_mem_nuSet hR a1 aA ai Strict.le).1.1
  obtain ⟨d,dA,DD⟩ := decorate_reflect_before_host hR D0 aA K va (room Strict) P G W'
  exact decorated_fan_lower_donor hR D0 T AH dA DD

open DotWilkenBridgeTailNestedRank (NestedTail nested_lt tail_support)

theorem nested_tail_finite_rooted {R : Rows}
    (hR : presents (·≤2) false R) (n : Nat) : FiniteRootedDemand R (NestedTail R n) := by
  constructor
  · intro x e T
    have X : x<e := nested_lt T
    have R1 : R 1 x e := by
      cases n with
      | zero =>
        obtain ⟨y,z,F⟩ := T
        exact (RnKappaIndex.laws hR).trans (RnSerialCalibration.rows2_rows1 hR F.2.2.2.1) F.2.2.2.2.2
      | succ n =>
        obtain ⟨y,d,_,_,_,R1⟩ := T
        exact R1
    have XP : 0<x := by
      by_contra! XP
      have J : x=0 := nonpos_iff_eq_zero.1 XP
      have W := (kappaVal_spec hR (show (0:O)<A from zero_le.trans_lt
        (nativeChainIndex_lt_A 1))).2.1
      rw [kappaVal_zero hR,lhVal_zero] at W
      exact (show (0:O)<e from J ▸ X).not_ge (W.2 (J ▸ R1))
    exact ⟨XP,X.le,R1⟩
  · intro x e T
    obtain ⟨S,XS,ES,B,C⟩ := tail_support T
    exact ⟨S,XS,ES,B,fun f F=>C f F.toCovering⟩

#print axioms decorate_reflect_before_host
#print axioms decorated_fan_lower_donor
#print axioms least_guarded_donor_exact_mu_and_wall
#print axioms least_decorated_fan_roof
#print axioms guarded_donor_exists_for_every_payload
#print axioms guarded_donor_exists_below_strict_cap
#print axioms nested_tail_finite_rooted
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketFanMinimum
