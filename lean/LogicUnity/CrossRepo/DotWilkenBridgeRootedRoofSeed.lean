import LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofGeometry

namespace LogicUnity.CrossRepo.DotWilkenBridgeRootedRoofSeed
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion
open RnSerialCalibration (rows2_rows1)
open RnDepthTwo (Ex Ex.reflect)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeGenericSeededRank DotWilkenBridgeSeedFamilyExtension
open DotWilkenBridgeCycleSeedIteration DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeFirstLimitSeed (sumLeaves)
open DotWilkenBridgeCappedSeedRank DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeStackedRoofGeometry
open DotWilkenBridgePromotedTail (PositiveTransport)
open DotWilkenBridgePromotedRank (leafAt)
open AnswerCoreFirstChainThreshold
open Wilken2021 (one_lt_of_eps)
open DotWilkenBridgeVariableRoofGeometry DotWilkenBridgeVariableRoofSyntax
noncomputable section
set_option maxHeartbeats 2600000

def RootedHeadCell (R : Rows) (P : RoofPredicate) (t : O) : Prop :=
  ∀ u e,e<FirstChartBeyondCycle R → Head P R u e →
    ∃ x y a,u<x ∧ y<e ∧ G t≤a ∧ R 2 x y ∧ Cell R x y a

theorem rooted_head_cell_dominates_from_cofinal_seed_family {R : Rows}
    (hR : presents (·≤2) false R) {P : RoofPredicate} {t : O} (TB : G t<FirstChartBeyondCycle R)
    (HC : RootedHeadCell R P t) {F : Nat→O}
    (L : ∀ n,F n<t) (Cof : ∀ b<G t,∃ n,b<G (F n))
    (S : ∀ n,CappedCycleSeed R (F n)) {u e : O} (EB : e<FirstChartBeyondCycle R)
    (H : Head P R u e) {b : O} (BT : b<G t) :
    ∃ (n : Nat) (v : Term (S n).lang.Key) (d : O),
      b≤ @val (S n).lang v ∧ @val (S n).lang v<G t ∧ d<e ∧ @Cov (S n).lang R v u d := by
  obtain ⟨n,N⟩ := Cof b BT
  obtain ⟨x,y,a,UX,YE,TA,R2,XY,Row⟩ := HC u e EB H
  let W := S n
  letI : LeafSystem := W.lang
  obtain ⟨c,C,P⟩ := W.witness
  have FGT := G_normal.strictMono (L n)
  have tH := TB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have tA := tH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR tH.le (G_eps t)
  have CA := C.trans_lt ((lhVal_lt_kappaVal_of_lt hR FGT tA).trans_eq K)
  have HP : (leafAt W.lang W.key).head R x (x+c) := by
    simpa only [add_zero] using W.transport R (x+·) 0 c
      (fun _ _ H=>(add_lt_add_iff_left _).2 H) (fun p q P PQ Q=>Row p q P PQ
        ((Q.trans_lt CA).trans_le TA)) P
  change W.lang.head R W.key x (x+c) at HP
  have CY : x+c<y := ((add_lt_add_iff_left _).2 (CA.trans_le TA)).trans_le XY
  obtain ⟨v,w,V,V',WY,Q⟩ := W.rank W.key x (x+c) (CY.trans (YE.trans EB)) HP b
    (N.trans_eq W.level.symm)
  obtain ⟨d,D,J⟩ := (Cov.ex (rows:=R) (L:=W.lang) v).reflect hR (rows2_rows1 hR R2) UX
    ⟨w,WY.trans CY,Cov.mono UX.le Q⟩
  have xY := (lt_add_of_pos_right x (G_eps t |> one_lt_of_eps).pos).trans_le
    ((add_le_add_iff_left x).2 TA |>.trans XY)
  exact ⟨n,v,d,V,(V'.trans_eq W.level).trans FGT,D.trans (xY.trans YE),J⟩

theorem capped_rooted_seed {R : Rows}
    (hR : presents (·≤2) false R) {P : RoofPredicate} {t : O} (TB : G t<FirstChartBeyondCycle R)
    (HC : RootedHeadCell R P t) (X : ∀ R,Ex R (P R))
    (Pr : ∀ R x e,P R x e→x<e) (Tr : Transports P) {F : Nat→O}
    (L : ∀ n,F n<t) (Cof : ∀ b<G t,∃ n,b<G (F n))
    (S : ∀ n,CappedCycleSeed R (F n))
    (H : ∃ e≤lhVal (G t),Head P R 0 e) : Nonempty (CappedCycleSeed R t) := by
  let base := sumLeaves (fun n=>(S n).lang)
  let A := rootedLeaf P (G t) (one_lt_of_eps (G_eps t)).pos X Pr
  let M := adjoin base A
  have Dom : @LeafDomBelow M (FirstChartBeyondCycle R) R := by
    intro i u e E T b B
    have embed (n : Nat) (v : Term (S n).lang.Key) (d : O) (C : @Cov (S n).lang R v u d) :
        let v' : Term M.Key := OldInNew (fun k=>some ⟨n,k⟩) v
        @val M v'=@val (S n).lang v ∧ @Cov M R v' u d :=
      ⟨tm_embed_val (L:=(S n).lang) (M:=M) (f:=fun k=>some ⟨n,k⟩) (fun _=>rfl) v,
        tm_embed_cov (L:=(S n).lang) (M:=M) (f:=fun k=>some ⟨n,k⟩)
          (fun _ _ _ H=>H) v u d C⟩
    cases i with
    | none =>
      obtain ⟨n,v,d,V,W,K,C⟩ := rooted_head_cell_dominates_from_cofinal_seed_family hR TB HC L Cof S E T B
      obtain ⟨Q,X⟩ := embed n v d C
      exact ⟨_,d,V.trans_eq Q.symm,Q.trans_lt W,K,X⟩
    | some i =>
      obtain ⟨n,k⟩ := i
      obtain ⟨v,d,V,W,K,C⟩ := (S n).rank k u e E T b B
      obtain ⟨Q,X⟩ := embed n v d C
      exact ⟨_,d,V.trans_eq Q.symm,Q.trans_lt W,K,X⟩
  exact ⟨⟨M,none,rfl,Dom,rooted_leaf_positive_transport _ X Pr Tr,H⟩⟩

#print axioms rooted_head_cell_dominates_from_cofinal_seed_family
#print axioms capped_rooted_seed
end
end LogicUnity.CrossRepo.DotWilkenBridgeRootedRoofSeed
