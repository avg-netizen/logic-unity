import LogicUnity.CrossRepo.DotWilkenBridgePacketFanMinimum
import LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketFanCofinality
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le)
open DotWilkenHeight
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgePacketFanMinimum
open DotWilkenBridgePacketDescent (LocalIso)
open DotWilkenBridgePairedFanLandmarks (fanCut)
open DotWilkenBridgeExactRelativeGridFan (rootPower leastRack)
open Wilken2021 (IsEps one_lt_of_eps principal_of_eps epsMult₁₉)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open private proper_source_pos from LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
noncomputable section
set_option maxHeartbeats 2500000

/-- A bounded positive seed with a single native row-one roof. -/
def RoofedSeed (R : Rows) (Y : Finset O) (x e : O) : Prop :=
  x<e ∧ R 1 x e ∧
    ∃ f : O→O, SeedMap R Y f ∧ ∀ p∈Y, x<f p ∧ f p≤e

theorem roofed_seed_is_finite {R : Rows} (hR : presents (·≤2) false R) (Y : Finset O) :
    FiniteRootedDemand R (RoofedSeed R Y) := by
  refine ⟨fun x e H=>⟨proper_source_pos hR H.1 H.2.1,H.1.le,H.2.1⟩,?_⟩
  intro x e W
  obtain ⟨XE,R1,f,F,B⟩ := W
  let S := insert x (insert e (Y.image f))
  have XS : x∈S := by simp [S]
  have ES : e∈S := by simp [S]
  have MS (p : O) (pY : p∈Y) : f p∈S := by
    refine Finset.subset_insert _ _ (Finset.subset_insert _ _ ?_)
    exact Finset.mem_image.2 ⟨p,pY,rfl⟩
  refine ⟨S,XS,ES,?_,?_⟩
  · intro p pS
    rcases Finset.mem_insert.1 pS with rfl|pS
    · exact ⟨le_rfl,XE.le⟩
    rcases Finset.mem_insert.1 pS with rfl|pS
    · exact ⟨XE.le,le_rfl⟩
    obtain ⟨q,qY,rfl⟩ := Finset.mem_image.1 pS
    exact ⟨(B q qY).1.le,(B q qY).2⟩
  · intro g G
    have le (p : O) (pS : p∈S) (q : O) (qS : q∈S) (H : p≤q) : g p≤g q := by
      rcases H.lt_or_eq with J|rfl
      · exact (G.1 p pS q qS J).le
      · exact le_rfl
    refine ⟨G.1 x XS e ES XE,(G.2.1 _ XS _ ES).1 R1,g∘f,?_,?_⟩
    · exact ⟨fun p pY q qY H=>G.1 _ (MS p pY) _ (MS q qY) (F.1 _ pY _ qY H),
        fun p pY q qY H R1=>(G.2.1 _ (MS p pY) _ (MS q qY)).1 (F.2.1 _ pY _ qY H R1),
        fun p pY q qY H R2=>(G.2.2 _ (MS p pY) _ (MS q qY)).1 (F.2.2 _ pY _ qY H R2)⟩
    · intro p pY
      exact ⟨G.1 _ XS _ (MS p pY) (B p pY).1,le _ (MS p pY) _ ES (B p pY).2⟩

/-- A canonical earlier positive hard wall can be turned into a finite
rooted signed demand without leaving a fixed epsilon cut. -/
theorem finite_roofed_marker_between {R : Rows} (hR : presents (·≤2) false R)
    {a z : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a) (Z : z<a) :
    ∃ Y : Finset O,∃ t<a,z<t ∧ IsLeast {e | ∃ x, RoofedSeed R Y x e} t := by
  have A1 := one_lt_of_eps E
  have Limit := NativeMuFirstLevel.eps_limit E A1.pos
  have za : z+1<a := Limit.add_one_lt Z
  let c := lhVal (z+1)
  have ca : c<a := (lhVal_lt_kappaVal_of_lt hR za aA).trans_eq K
  have zc : z<c := (lt_add_one _).trans_le ((le_kappaVal hR (za.trans aA)).trans
    (kappaVal_le_lhVal hR (za.trans aA)))
  obtain ⟨Y,YB,YC⟩ := canonical_positive_seed_rank hR (lhVal_mem (za.trans aA)) ca
  let u := Y.sup id
  have ua : u<a := (Finset.sup_lt_iff A1.pos).2 (fun p P=>(YB p P).2)
  have uA : u+1<a := Limit.add_one_lt ua
  let i : O := (ω:O)^(u+1)
  have ia : i<a := ((isNormal_opow one_lt_omega0).strictMono uA).trans_eq E
  have iA := ia.trans aA
  let k := kappaVal R i
  let e := k+(u+1)
  have WL : lhVal i=k+lhVal (u+1) := by
    simpa only [zero_add] using (lhVal_add_opow hR (γ:=0) (β:=u+1)
      (show (0:O)+ω^(u+1)<A by simpa only [zero_add] using iA))
  have el : e≤lhVal i := ((add_le_add_iff_left k).2
    ((le_kappaVal hR (uA.trans aA)).trans (kappaVal_le_lhVal hR (uA.trans aA)))).trans_eq WL.symm
  have ea : e<a := el.trans_lt ((lhVal_lt_kappaVal_of_lt hR ia aA).trans_eq K)
  have ke : k<e := lt_add_of_pos_right _ (zero_le.trans_lt (lt_add_one _))
  have RE : R 1 k e := (laws hR).between (kappaVal_spec hR iA).2.1.1 ke.le el
  let f : O→O := (k+·)
  have C (p q : O) (pY : p∈Y) (L : p<q) :=
    min1_shift_iff hR (kappaVal_spec hR iA).1 (YB p pY).1 L.le
  have W : RoofedSeed R Y k e :=
    ⟨ke,RE,f,
      ⟨fun p _ q _ L=>(add_lt_add_iff_left _).2 L,
       fun p pY q _ L H=>(C p q pY L).1.2 H,
       fun p pY q _ L H=>(C p q pY L).2.2 H⟩,
      fun p pY=>⟨lt_add_of_pos_right _ (YB p pY).1,
        (add_le_add_iff_left _).2 ((Finset.le_sup (f:=id) pY).trans (lt_add_one u).le)⟩⟩
  obtain ⟨t,T⟩ := (show ∃ t, IsLeast {e | ∃ x, RoofedSeed R Y x e} t from
    ⟨_,isLeast_csInf ⟨e,k,W⟩⟩)
  obtain ⟨x,_,_,g,G,B⟩ := T.1
  exact ⟨Y,t,(T.2 ⟨k,W⟩).trans_lt ea,zc.trans_le (YC g G
    (fun p P=>zero_le.trans_lt (B p P).1) _ (fun p P=>(B p P).2)),T⟩

/-- Strict native fan capacity at a fixed epsilon yields cofinally
many earlier *exact* donors of that width, with their native whole
walls determined. It is a constraining transfinite reflection law. -/
theorem strict_fan_cap_has_cofinal_exact_guards {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (n : Nat) (M : fanCut a n<muVal R a) :
    ∀ z<a, ∃ b, z<b ∧ b<a ∧ IsEps b ∧ muVal R b=fanCut b n ∧
      lhVal b=nuVal R b (fanCut b n)+leastRack b (n+1) := by
  intro z Z
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨Y,t,TA,ZT,T⟩ := finite_roofed_marker_between hR aA E K Z
  have D := roofed_seed_is_finite hR Y
  obtain ⟨b0,B0,D0⟩ := guarded_donor_exists_below_strict_cap hR D T AH E TA n M
  obtain ⟨b,B⟩ := (show ∃ b, IsLeast {b | Donor R n t b} b from
    ⟨_,isLeast_csInf ⟨b0,D0⟩⟩)
  obtain ⟨L,U⟩ := least_guarded_donor_exact_mu_and_wall hR D T B
  exact ⟨b,ZT.trans B.1.1,(B.2 D0).trans_lt B0,B.1.2.2.1,L,U⟩

#print axioms roofed_seed_is_finite
#print axioms finite_roofed_marker_between
#print axioms strict_fan_cap_has_cofinal_exact_guards
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketFanCofinality
