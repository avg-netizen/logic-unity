import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapAll
import LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
import LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize
import LogicUnity.CrossRepo.WilkenBridgeGeneralRoomClimbing
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteBranchWallsArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteWeakExactSet
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomOvershootSolved
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteStrictArithmetic

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapComparison
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open RnTernaryVeblen
open DotWilkenBridgeSecondTowerTheta (Ω point point_eps arg arg_poly point_exact_theta point_lt_smallVeblen)
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomCore
open DotWilkenBridgeSecondStrictArithmetic
open DotWilkenBridgeFirstRestartUpper
open DotWilkenHeight Wilken2021W22Witness
open private omega_lt_epsilon from LogicUnity.CrossRepo.DotWilkenBridgeSecondTowerTheta
open private d arg_step arg_closed iota_omega_shift chi_mark_mul_omega from
  LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeFiniteBranchWallsArithmetic
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartComparison (branch_fixed_by_earlier)
open DotWilkenBridgeTransfiniteWeakExactSet
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeNextCycleArithmetic
open DotWilkenBridgeWeakCycleOrder
open private d_expr from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapRealize
open DotWilkenBridgeFiniteBranchWallsCap
open WilkenBridgeGeneralRoomClimbing (veblen_G_eta_second_tower)
open AnswerCoreFirstChainThreshold RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapAll DotWilkenBridgeMixedCapExact
open WilkenBridgeSecondTowerMuExact (second_tower_wilken_mu second_tower_eps second_tower_exact_theta)
open private restrPrefix from LogicUnity.CrossRepo.Wilken2021MuNormal
open private lowPower from LogicUnity.CrossRepo.Wilken2021MuProbe
open private starLim_zero_thetaLim_one_le_starLim from LogicUnity.CrossRepo.WilkenBridgeRelativeSvoAndLvo
open private mod_add_of_omega_dvd limPart_add_of_omega_dvd omega_dvd_Omega from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 2500000

def mixedPointTheta (δ : O) : O := veblenWith G δ 0
def mixedArg (δ : O) : O := Ω*(Ω*ω+δ)

theorem mixed_point_repaired_mu {δ : O} (D : δ<mixedPointTheta δ)
    (B : mixedPointTheta δ<smallVeblenOrdinal) :
    muBase 1 (mixedPointTheta δ)=mixedIndex (mixedPointTheta δ) δ := by
  have E : IsEps (mixedPointTheta δ) := second_tower_eps δ
  have J := second_tower_wilken_mu D B
  change muBase 1 (mixedPointTheta δ)=(mixedPointTheta δ)^ω*(ω:O)^δ at J
  rw [J,mixedIndex,cutExp,opow_add,opow_mul,E]

theorem mixed_argument_domain {δ : O} (B : δ<Ω) : mixedArg δ<thetaSup stdΩ 2 1 := by
  have Co : ∀ c∈([ω,δ] : List O),c<Ω := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega0_lt_Ω₁
    · exact B
  have Eq : mixedArg δ=poly [ω,δ] 0 := by
    simp [mixedArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc]
  rw [Eq]
  have T := (poly_lt_opow_omega Co Ω₁_pos).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact T.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem mixed_arg_theta {δ : O} (D : δ<mixedPointTheta δ)
    (B : mixedPointTheta δ<smallVeblenOrdinal) :
    thetaLim stdΩ 0 (mixedArg δ)=mixedPointTheta δ := by
  have X := mixed_argument_domain (D.trans (B.trans svo_lt_Ω₁))
  rw [thetaLim_eq stdLadder (by decide) X]
  have Eq : mixedArg δ=poly [ω,δ] 0 := by
    simp [mixedArg,poly_cons,poly_allzero,opow_one,mul_add,mul_assoc]
  have S := second_tower_exact_theta D B
  rw [←WilkenBridgeSecondTowerMuExact.poly_two_zero] at S
  exact Eq.symm ▸ S

theorem below_mixed_point_repaired_strictly_under_mixed_cap {δ b : O}
    (P : ω≤δ) (E : IsEps b) (Eb : δ < b) (S : b < mixedPointTheta δ)
    (D : δ < mixedPointTheta δ) (B : mixedPointTheta δ < smallVeblenOrdinal) :
    muBase 1 b < mixedIndex b δ := by
  let w := mixedPointTheta δ
  let L := stdLadder
  let M := baseLadder (.inr E)
  have wI : w < infOp 1 := by rw [infOp_one]; exact B.trans svo_lt_oneInf
  have bI := S.trans wI
  have bT : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) (one_lt_of_eps E).le bI
  obtain ⟨bd,_,bv⟩ := bT.spec L
  have wA := mixed_arg_theta D B
  have wd := (mixed_argument_domain (D.trans (B.trans svo_lt_Ω₁))).trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have Tail := WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim
    (.inl rfl : IsE1 (1:O)) (Eb.trans bI)
  rw [baseΩ_one] at Tail
  have THigh := Tail.2.1
  have starHi := Tail.2.2.2.2
  have DC : UpperClosed stdΩ 0 d := by
    rw [←d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m:=0) (k:=1) (by decide)) (.small le_rfl))
  have TLow : TLim stdΩ 1 d := TLim_mono L (DC.tlimZero L) 1 (by decide)
  have starLo : starLim stdΩ 0 d≤1 :=
    UpperClosed.star_le L DC TLow
  have ws : starLim stdΩ 0 (mixedArg δ)<b := by
    rw [mixedArg,mul_add,←show d=Ω*(Ω*ω) from rfl ]
    exact (starLim_add_le L TLow THigh).trans_lt
      (max_lt (starLo.trans_lt (one_lt_of_eps E)) (starHi.trans_lt Eb))
  have LT := (thetaLim_lt_thetaLim_iff L bd wd).1 (bv.trans_lt (S.trans_eq wA.symm))
  have bA : argD stdΩ b < mixedArg δ := (le_self_add.trans
    (argD_add_argE b).le).trans_lt (LT.resolve_right (fun Q=>ws.not_ge (bv.symm.trans_le Q))).1
  have b0 : baseΩ b 0 < oneInf stdΩ := by
    rw [baseΩ_zero,←infOp_one]
    exact bI
  have lo : stdΩ 0 ≤ baseΩ b 0 := by rw [stdΩ_zero,baseΩ_zero]; exact (one_lt_of_eps E).le
  obtain ⟨_,_,IT0⟩ := IT.total L M b0 lo (argD_mem_TRestr L bT)
  obtain ⟨_,q,r,ITq,QQ,_⟩ := IT.divideOmega L M b0 lo E IT0 (lvl_dvd 0 _)
  rw [baseΩ_zero] at QQ
  have qD : argD stdΩ b/Ω=q := by rw [QQ,Ordinal.mul_div_cancel _ Ω₁_pos.ne']
  have QU : q < Ω*ω+δ := (mul_lt_mul_iff_right₀ Ω₁_pos).1 (by rw [←QQ]; exact bA)
  have lim_le : limPart δ≤δ := le_self_add.trans_eq (limPart_add_mod δ)
  have lim_lt := lim_le.trans_lt Eb
  have lim_pos : 0<limPart δ := by
    by_contra! Z
    have Mod := limPart_add_mod δ
    rw [nonpos_iff_eq_zero.1 Z,zero_add] at Mod
    exact P.not_gt (Mod.symm.trans_lt (Ordinal.mod_lt δ omega0_ne_zero))
  have limLim : IsSuccLimit (limPart δ) := Ordinal.isSuccLimit_mul_left
    isSuccLimit_omega0 (pos_of_ne_zero fun H=>lim_pos.ne' (by simp [limPart,H]))
  have Lim : IsSuccLimit (b*ω+limPart δ) := isSuccLimit_add _ limLim
  have dv : (ω:O)∣Ω*ω := dvd_mul_of_dvd_left omega_dvd_Omega _
  have LP : limPart (Ω*ω+δ)=Ω*ω+limPart δ := limPart_add_of_omega_dvd dv
  have MD : (Ω*ω+δ)%ω=δ%ω := mod_add_of_omega_dvd dv
  have PB : IT stdΩ (baseΩ b) 0 (limPart δ) (limPart δ) :=
    IT.par (by simpa only [baseΩ_zero] using lim_lt)
  obtain ⟨n,J⟩ := iota_omega_shift E
  obtain ⟨k,K⟩ := IT.add_dom L M b0 (limPart δ) J PB
  have ITtop := iotaT_eq L M b0 K
  obtain ⟨m,G⟩ := exists_lim_nat q
  have Lq := ITq.tsub L M b0
  rw [G] at Lq
  have Hq := restrPrefix L Lq
  have add_fin_lt {x e : O} (E : IsSuccLimit e) (H : x<e) :
      ∀ m : ℕ,x+(m:O)<e := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using H
    | succ n IH => rw [Nat.cast_succ,←add_assoc]; exact E.add_one_lt IH
  have LPle : limPart q≤Ω*ω+limPart δ := by
    by_contra! Bad
    have LPq : 0<limPart q := zero_le.trans_lt Bad
    have Limq : IsSuccLimit (limPart q) := Ordinal.isSuccLimit_mul_left
      isSuccLimit_omega0 (pos_of_ne_zero fun H=>LPq.ne' (by simp [limPart,H]))
    obtain ⟨n,N⟩ := exists_lim_nat (Ω*ω+δ)
    have U := add_fin_lt Limq Bad n
    rw [LP] at N
    rw [←N] at U
    exact (U.trans_le ((le_self_add : limPart q≤limPart q+q%ω).trans_eq (limPart_add_mod q))).not_ge QU.le
  have Target : iotaT stdΩ (baseΩ b) (limPart q) +
      ↑(chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q))) + q%ω < b*ω+δ := by
    rcases LPle.lt_or_eq with Z|Z
    · have I := (iotaT_lt_iff L M b0 lo Hq (K.tsub L M b0)).2 Z
      rw [ITtop] at I
      have U := add_fin_lt Lim I (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)))
      obtain ⟨v,V⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q omega0_ne_zero)
      rw [V]
      exact (add_fin_lt Lim U v).trans_le ((add_le_add_iff_left _).2 lim_le)
    · have Mod : q%ω<δ%ω := by
        have U : limPart q+q%ω<limPart (Ω*ω+δ)+(Ω*ω+δ)%ω :=
          (limPart_add_mod q).trans_lt (QU.trans_eq (limPart_add_mod _).symm)
        rw [Z,LP,MD] at U
        exact (add_lt_add_iff_left _).1 U
      have C : chi (baseΩ b) (b*ω+limPart δ)=0 := by
        rw [chi_add M _ lim_pos.ne']
        exact chi_of_lt (by simpa only [baseΩ_zero] using lim_lt)
      rw [Z,ITtop,C,Nat.cast_zero,add_zero,add_assoc]
      exact (add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 Mod).trans_eq (limPart_add_mod δ))
  rw [muBase,baseΩ_one,muOp,qD,mixedIndex,cutExp]
  exact (isNormal_opow one_lt_omega0).strictMono Target

theorem exact_mixed_first_host_compared_with_wilken {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<mixedPointTheta δ) (B : mixedPointTheta δ<smallVeblenOrdinal) :
    ∃ a,IsLeast {b : O | MixedHost R δ b} a ∧
      a≤mixedPointTheta δ ∧ muVal R a=mixedIndex a δ ∧ lhVal a=mixedWall R a δ ∧
      (a=mixedPointTheta δ → muVal R a=muBase 1 a) ∧
      (a<mixedPointTheta δ → muBase 1 a<muVal R a) := by
  let w := mixedPointTheta δ
  have wH : w<nativeChainIndex 1 := by
    rw [HeightChainUpper.host,towerID_eq_thetaSup]
    exact B.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  have E : IsEps w := second_tower_eps δ
  have X := veblen_G_eta_second_tower hR δ 0 D wH.le
  have Q : mixedIndex w δ≤muVal R w := by
    change w^ω*(ω:O)^δ≤muVal R w at X
    rw [mixedIndex,cutExp,opow_add,opow_mul,E]
    exact X
  have S : MixedHost R δ w := ⟨D,wH.le,E,Q⟩
  have dh := D.trans wH
  obtain ⟨a,L,_,M,V⟩ := exact_first_native_host_for_every_mixed_coefficient hR W dh
    (z:=0) (omega0_pos.trans (W.trans_lt dh))
  have L' : IsLeast {b : O | MixedHost R δ b} a :=
    ⟨L.1.2,fun b P=>L.2 ⟨zero_le.trans_lt P.1,P⟩⟩
  refine ⟨a,L',L'.2 S,M,V,?_,?_⟩
  · intro Eq
    rw [Eq] at M ⊢
    exact M.trans (mixed_point_repaired_mu D B).symm
  · intro Z
    rw [M]
    exact below_mixed_point_repaired_strictly_under_mixed_cap W L'.1.2.2.1 L'.1.1 Z D B

#print axioms below_mixed_point_repaired_strictly_under_mixed_cap
#print axioms exact_mixed_first_host_compared_with_wilken
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapComparison
