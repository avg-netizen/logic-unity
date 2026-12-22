import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRank
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeLocation

/-! Exact caps at all proper first-quaternary positions, and the entire next threshold family. -/
namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open AnswerCoreFirstChainThreshold
open DotWilkenAckermannFirstLocation (HighHost)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak)
open DotWilkenQuaternaryCubeGeometry DotWilkenQuaternaryCubeLocation
open DotWilkenQuaternaryCubeArithmetic DotWilkenQuaternaryCubeRank
open FiniteArityVeblen (V V_cons Sec base_fixes V_normal)
open RnTernaryVeblen (F F_normal F_pos)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 4200000

theorem cube_native_upper {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i≤nativeChainIndex 1) (I : i<cubeFamily i) :
    let a := cubeFamily i
    muVal R a=ackQ a ∧ lhVal a≤ackPeak R a+lhVal (logend i) :=
  cube_upper_of_earlier_readback hR H I
    (fun b B=> (high_iff_cube_family hR (B.le.trans H)).1)

theorem cube_exact_at_zero_residue {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i≤nativeChainIndex 1) (I : i<cubeFamily i)
    (Z : logend i=0) :
    muVal R (cubeFamily i)=ackQ (cubeFamily i) ∧ lhVal (cubeFamily i)=ackPeak R (cubeFamily i) := by
  obtain ⟨M,U⟩ := cube_native_upper hR H I
  have B := (cube_baseline hR (cube_family_admitted hR H)).2
  rw [Z,lhVal_zero,add_zero] at U
  rw [add_zero] at B
  exact ⟨M,U.antisymm B⟩

theorem cube_next_eq (i : O) : V F [1,0,1] i=deriv cubeFamily i := by
  change veblenWith (Sec 1 (Sec 2 F 1) 0) 1 i=_
  have E : Sec 1 (Sec 2 F 1) 0=cubeFamily := by
    calc
      _ = veblenWith (Sec 1 (Sec 2 F 1) 0) 0 := by rw [veblenWith_zero]
      _ = _ := rfl
  rw [E,veblenWith_one cube_family_normal]

theorem cube_next_admitted {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : deriv cubeFamily i≤nativeChainIndex 1) :
    let a := deriv cubeFamily i
    (ω:O)^(ackExp a+2)≤muVal R a := by
  let a := deriv cubeFamily i
  have Eq := cube_next_eq i
  have E : IsEps a := by
    change IsEps (deriv cubeFamily i)
    rw [←Eq]
    exact base_fixes F_normal F_pos one_pos [0,1] i
  have C : ∀ c∈([1,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
  have D : (1:O)<a := one_lt_of_eps E
  have L := native_finite_arity_veblen_lower hR ([1,0]:List O) 1 i (c:=1) (by simp [lastNonzero])
    (fun c J=>Eq.symm ▸ C c J) (Eq.symm ▸ D) (Eq.symm ▸ H)
  change (ω:O)^(polyAt (V F [1,0,1] i) [1,0] (limPart 1)+
      (if (1:O)<ω ∧ ¬IsSuccLimit (1:O) then 1 else 0)+1%ω)≤muVal R (V F [1,0,1] i) at L
  have NL : ¬IsSuccLimit (1:O) := fun T=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit T)
  have P : polyAt a [1,0] 0=ackExp a := by
    simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  rw [Eq,if_pos ⟨one_lt_omega0,NL⟩,limPart_eq_zero_of_lt_omega one_lt_omega0,P,
    Ordinal.mod_eq_of_lt one_lt_omega0,add_assoc,show (1:O)+1=2 by norm_num] at L
  exact L

theorem cube_overshoot_iff_next_family {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) :
    (CubeHost R a ∧ ackQ a<muVal R a) ↔ a∈Set.range (deriv cubeFamily) := by
  constructor
  · rintro ⟨H,U⟩
    obtain ⟨i,I⟩ := (high_iff_cube_family hR AH).1 (cubeHost_high H)
    have J : i=a := ((cube_family_normal.strictMono.id_le i).trans_eq I).antisymm
      (le_of_not_gt fun L=>by
        have M := (cube_native_upper hR (I.trans_le AH) (L.trans_eq I.symm)).1
        exact U.ne (I ▸ M.symm))
    exact (mem_range_deriv cube_family_normal).2 (J ▸ I)
  · rintro ⟨i,rfl⟩
    have H := cube_next_admitted hR AH
    have P : ackQ (deriv cubeFamily i)<muVal R (deriv cubeFamily i) :=
      ((isNormal_opow one_lt_omega0).strictMono (by rw [show (2:O)=1+1 by norm_num,←add_assoc]; exact lt_add_one _)).trans_le H
    exact ⟨⟨AH,by rw [←cube_next_eq]; exact base_fixes F_normal F_pos one_pos [0,1] i,P.le⟩,P⟩

#print axioms cube_native_upper
#print axioms cube_exact_at_zero_residue
#print axioms cube_overshoot_iff_next_family
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeComplete

