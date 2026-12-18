import LogicUnity.CrossRepo.DotWilkenBridgeFiniteVeblenUpper

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitVeblenUpper
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeNativeCellFold DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open DotWilkenBridgeFiniteVeblenUpper
open RnVeblenOmega (veblen_omega_zero_eq_iSup)
open RnSharpWilkenLandmarks (p3_sharp_source_le)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)

noncomputable def limitForkBase : O := veblen ω 0

theorem native_mu_lt_omega_omega_below_limitForkBase {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (ep : (ω:O)^α=α) (l : α<limitForkBase) :
    muVal R α<(ω:O)^ω := by
  change α<veblen ω 0 at l
  rw [veblen_omega_zero_eq_iSup] at l
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 l
  have N' : α<forkBase n := by simpa only [forkBase,Nat.cast_succ] using N
  exact (native_mu_lt_power_below_forkBase hR ep n N').trans
    ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 _))

theorem native_mu_le_omega_omega_at_limitForkBase {R : Rows} (hR : presents (·≤2) false R) :
    muVal R limitForkBase≤(ω:O)^ω := by
  let α := limitForkBase
  let ξ : O := (ω:O)^ω
  let k := kappaVal R α
  let c := nuVal R α ξ
  let b := address R α ξ ω 0
  let d := address R α ξ ω 1
  have aΓ : α<Γ₀ := veblen_lt_gamma0_of_lt omega0_lt_gamma0_local (zero_le.trans_lt omega0_lt_gamma0_local)
  have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have ep : (ω:O)^α=α := by
    exact (veblen_zero_apply _).symm.trans
      (veblen_veblen_of_lt omega0_pos (0:O))
  have aw : (ω:O)<α := (omega0_lt_epsilon 0).trans_le
    (veblen_zero_le_veblen_zero.2 one_lt_omega0.le)
  have kap := (native_epsilon_fixed_through_gamma0 hR aΓ.le ep).1
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have k1 := native_kappa_gt_one hR aA ep
  have kp := zero_lt_one.trans k1
  by_contra! big
  have W := powerCap_below_base hR aA ep aw big
  have I : powerWidthIdx R α ω=ω+1 := mul_left_cancel₀ ap.ne' W
  have vS := nuVal_mem_nuSet hR a1 aA ai big.le
  have endp := nuWidth_endpoint hR aA ep big
  rw [←powerWidthIdx_mul hR aA ep big,I,mul_add_one,←add_assoc] at endp
  have db : d<nuVal R α (ξ+1) := by
    rw [←endp]
    exact (add_lt_add_iff_left _).2 k1
  have cb : c<b := by
    simpa only [b,address,add_zero] using
      (lt_add_of_pos_right c (mul_pos kp omega0_pos))
  have bd : b<d := by
    unfold b d address
    rw [add_zero]
    exact lt_add_of_pos_right _ zero_lt_one
  have bBar : b∈blockJBar R α ξ := by
    rw [blockJBar,if_pos big]
    exact ⟨cb.le,bd.trans db⟩
  have dBar : d∈blockJBar R α ξ := by
    rw [blockJBar,if_pos big]
    exact ⟨cb.le.trans bd.le,db⟩
  have v2 : R 2 c b := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai big.le).2
    ⟨bBar,by simpa only [b,address,add_zero] using address_grid_dvd hR aA ep big.le ω⟩
  have tailRow : rel1 α (α*ω) (α*ω+kIndex 1) := by
    have one : kIndex (1:O)=1 := by simpa using kIndex_nat 1
    rw [one]
    have C : CellRow ω 0 ω 1 :=
      Or.inr ⟨rfl,rfl,omega0_pos,1,0,by rw [zero_add,mul_one,opow_one],le_rfl⟩
    simpa only [add_zero] using (relative_row1_cell_iff ep aw ap aw a1).2 C
  have drow : R 1 b d := (grid_row1_same_cell hR aA ep big.le omega0_pos aw k1 dBar).2 tailRow
  have dL : d<lhVal α := db.trans_le
    (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt big)).1.2
  let Z : Finset O := {c,b,d}
  have cc : c∈Z := by simp [Z]
  have mm : b∈Z := by simp [Z]
  have dd : d∈Z := by simp [Z]
  have bounds (z : O) (zZ : z∈Z) : z<lhVal α := by
    rcases (by simpa [Z] using zZ : z=c ∨ z=b ∨ z=d) with rfl|rfl|rfl
    · exact cb.trans (bd.trans dL)
    · exact bd.trans dL
    · exact dL
  obtain ⟨f,F,Fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bounds
  have sharp := p3_sharp_source_le hR (F.1 _ cc _ mm cb) (F.1 _ mm _ dd bd)
    (F.2.2 _ cc _ mm v2) (F.2.1 _ mm _ dd drow)
  have low : α≤f c := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans sharp
  exact (kap ▸ Fb c cc).not_ge low

set_option pp.fullNames true in
#print axioms native_mu_lt_omega_omega_below_limitForkBase
set_option pp.fullNames true in
#print axioms native_mu_le_omega_omega_at_limitForkBase
end LogicUnity.CrossRepo.DotWilkenBridgeLimitVeblenUpper
