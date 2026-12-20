import LogicUnity.CrossRepo.DotWilkenBridgeCappedSeedRank
import LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofCalibrate

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstLimitSeed
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion
open RnSerialCalibration (rows2_rows1)
open RnDepthTwo (Ex.reflect)
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeGenericSeededRank DotWilkenBridgeSeedFamilyExtension
open DotWilkenBridgeCycleSeedIteration DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeLimitRoofHead DotWilkenBridgeLimitRoofCalibrate
open DotWilkenBridgeCappedSeedRank
open DotWilkenBridgePromotedTail (PositiveTransport)
open DotWilkenBridgePromotedRank (leafAt)
open DotWilkenBridgeFirstOrdinaryLimitFull (ordinary_full_nu_and_actual_wall_formula)
noncomputable section
set_option maxHeartbeats 2600000

@[reducible] def sumLeaves (F : Nat→LeafSystem) : LeafSystem where
  Key := Σ n : Nat,(F n).Key
  level := fun i=>(F i.1).level i.2
  positive := fun i=>(F i.1).positive i.2
  head := fun R i=>(F i.1).head R i.2
  existsHead := fun R i=>(F i.1).existsHead R i.2
  headLt := by rintro R ⟨n,i⟩ u e T; exact (F n).headLt T
  headMono := by rintro R ⟨n,i⟩ u v e U T; exact (F n).headMono U T

theorem finite_languages_are_cofinal {β : O} (B : β<G ω) :
    ∃ n : Nat, β<G (n:O) := by
  rw [G_normal.apply_of_isSuccLimit isSuccLimit_omega0] at B
  obtain ⟨j,L⟩ := Ordinal.lt_iSup_iff.mp B
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 j.2
  exact ⟨n,L.trans_eq (congrArg G N)⟩

theorem bounded_limit_head_dominates_by_a_finite_seed {R : Rows}
    (hR : presents (·≤2) false R) {β u e : O} (B : β<G ω)
    (E : e<FirstChartBeyondCycle R) (T : LimitHead R u e) :
    ∃ (n : Nat), ∀ S : CycleSeed R (n:O),
      ∃ (t : Term S.lang.Key) (d : O), β≤ @val S.lang t ∧ @val S.lang t<G ω ∧
        d<e ∧ @Cov S.lang R t u d := by
  obtain ⟨x,y,z,s,UX,F⟩ := T
  obtain ⟨n,N⟩ := finite_languages_are_cofinal B
  refine ⟨n,?_⟩
  intro S
  letI : LeafSystem := S.lang
  obtain ⟨c,C,Head⟩ := S.witness
  have NG := G_normal.strictMono (natCast_lt_omega0 n)
  have aA := (first_limit_ordinary_before_restart hR).trans (firstChartBeyondCycle_spec hR).1.1
  have K := (ordinary_full_nu_and_actual_wall_formula hR (i:=ω) le_rfl).1
  have CA := C.trans_lt ((lhVal_lt_kappaVal_of_lt hR NG aA).trans_eq K)
  obtain ⟨XY,Row⟩ := roof_tail_transfers_first_cell hR E F
  have H : (leafAt S.lang S.key).head R x (x+c) := by
    simpa only [add_zero] using S.transport R (x+·) 0 c
      (fun _ _ L=>(add_lt_add_iff_left _).2 L)
      (fun p q P PQ Q=>Row p q P PQ (Q.trans_lt CA)) Head
  change S.lang.head R S.key x (x+c) at H
  have LL : β<S.lang.level S.key := N.trans_eq S.level.symm
  obtain ⟨t,w,W,Z,Q,V⟩ := S.rank S.key x (x+c) H β LL
  have wy := Q.trans (((add_lt_add_iff_left _).2 CA).trans_le XY)
  obtain ⟨d,D,Result⟩ := (Cov.ex (rows:=R) (L:=S.lang) t).reflect hR
    (rows2_rows1 hR F.1.2.2.2.1) UX ⟨w,wy,Cov.mono UX.le V⟩
  exact ⟨t,d,W,(Z.trans_eq S.level).trans NG,
    D.trans (F.1.1.trans (F.1.2.1.trans (F.1.2.2.1.trans F.2.1))),Result⟩

@[reducible] def limitLanguage {R : Rows} (F : ∀ n : Nat,CycleSeed R (n:O)) : LeafSystem :=
  adjoin (sumLeaves (fun n=>(F n).lang)) limitRoofLeaf

theorem limit_language_dominates_below_restart {R : Rows}
    (hR : presents (·≤2) false R) (F : ∀ n : Nat,CycleSeed R (n:O)) :
    @LeafDomBelow (limitLanguage F) (FirstChartBeyondCycle R) R := by
  intro i u e E T β B
  have embed (n : Nat) (t : Term (F n).lang.Key) (d : O) (C : @Cov (F n).lang R t u d) :
      let t' : Term (limitLanguage F).Key := OldInNew (fun k=>some ⟨n,k⟩) t
      @val (limitLanguage F) t'=@val (F n).lang t ∧ @Cov (limitLanguage F) R t' u d :=
    ⟨tm_embed_val (L:=(F n).lang) (M:=limitLanguage F) (f:=fun k=>some ⟨n,k⟩)
      (fun _=>rfl) t,
      tm_embed_cov (L:=(F n).lang) (M:=limitLanguage F) (f:=fun k=>some ⟨n,k⟩)
        (fun _ _ _ H=>H) t u d C⟩
  cases i with
  | none =>
    obtain ⟨n,J⟩ := bounded_limit_head_dominates_by_a_finite_seed hR B E T
    obtain ⟨t,d,V,W,H,C⟩ := J (F n)
    obtain ⟨Q,T'⟩ := embed n t d C
    exact ⟨_,d,V.trans_eq Q.symm,Q.trans_lt W,H,T'⟩
  | some j =>
    obtain ⟨n,k⟩ := j
    obtain ⟨t,d,V,W,H,C⟩ := (F n).rank k u e T β B
    obtain ⟨Q,T'⟩ := embed n t d C
    exact ⟨_,d,V.trans_eq Q.symm,Q.trans_lt W,H,T'⟩

#print axioms finite_languages_are_cofinal
#print axioms bounded_limit_head_dominates_by_a_finite_seed
#print axioms limit_language_dominates_below_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstLimitSeed
