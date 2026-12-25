import LogicUnity.CrossRepo.DotWalls3TransfiniteLimit
import LogicUnity.CrossRepo.R3CoreAgreement

/-! All nonzero exponents below the full pure order-two canonical
answer, not only the finite exponents and their first limit. The
lower-order wall enumeration supplies the exact limit reaches. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

private theorem mul_omega_eq_iSup {A:O} (hp:0 < A):
    A*ω=⨆ n:ℕ,A*(n:O) := by
  rw [←Ordinal.iSup_natCast]
  exact (Ordinal.isNormal_mul_right hp).map_iSup ⟨ω,by rintro _ ⟨n,rfl⟩;exact (Ordinal.natCast_lt_omega0 n).le⟩

private theorem two_mul_omega:(2:O)*ω=ω:=by
  apply le_antisymm
  · rw [mul_omega_eq_iSup (by norm_num:(0:O) < 2)]
    apply Ordinal.iSup_le
    intro m
    rw [show (2:O)*(m:O)=((2*m:ℕ):O) by norm_cast]
    exact (Ordinal.natCast_lt_omega0 _).le
  · simpa using mul_le_mul_left (by norm_num:(1:O)≤2) ω

theorem mul_omega_add_of_le {M r:O} (hr:r≤M):
    (M+r)*ω=M*ω:=by
  apply le_antisymm
  · calc (M+r)*ω ≤ (M+M)*ω := mul_le_mul_left (add_le_add_right hr M) ω
      _ = M*2*ω := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      _ = M*ω := by rw [mul_assoc,two_mul_omega]
  · exact mul_le_mul_left le_self_add ω

noncomputable def towerM (H a:O):O:=H*ω^a
noncomputable def towerR (H a:O):O:=H+lhValN 2 a

theorem towerM_mono {H:O} (hp:0 < H):StrictMono (towerM H):=
  (Ordinal.isNormal_mul_right hp).strictMono.comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono

theorem towerR_mono {H a b:O} (ab:a < b) (bl:b < canonicalAnswer 2):
    towerR H a < towerR H b :=
  (Ordinal.isNormal_add_right H).strictMono (lhValN_strictMono ab bl)

theorem lhValN_two_lt {a:O} (ha:a < canonicalAnswer 2):lhValN 2 a < coreBound:=by
  rw [←coreBoundN_two_eq_coreBound]
  exact lhValN_lt_coreBoundN ha

theorem towerR_lt_M {H a:O} (hp:0 < H) (big:coreBound < H) (ha:0 < a)
    (al:a < canonicalAnswer 2):towerR H a < towerM H a:=by
  have hr:lhValN 2 a < H:=(lhValN_two_lt al).trans big
  calc towerR H a < H+H := (add_lt_add_iff_left H).2 hr
    _ = H*2 := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
    _ < H*ω := (Ordinal.isNormal_mul_right hp).strictMono (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    _ ≤ towerM H a := by
      unfold towerM
      apply mul_le_mul_right _ H
      simpa only [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.one_le_iff_pos.2 ha)

theorem towerM_succ {H a:O} (hp:0 < H) (big:coreBound < H) (ha:0 < a)
    (al:a < canonicalAnswer 2):
    (towerM H a+towerR H a)*ω=towerM H (a+1):=by
  rw [mul_omega_add_of_le (towerR_lt_M hp big ha al).le]
  unfold towerM
  rw [mul_assoc,←Ordinal.opow_succ,Order.succ_eq_add_one]

theorem towerW_lt_next {H a:O} (hp:0 < H) (big:coreBound < H) (ha:0 < a)
    (al:a < canonicalAnswer 2):
    towerM H a+towerR H a < towerM H (a+1):=by
  rw [←towerM_succ hp big ha al]
  have p:0 < towerM H a+towerR H a:= (mul_pos hp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le le_self_add
  simpa only [mul_one] using (Ordinal.isNormal_mul_right p).strictMono Ordinal.one_lt_omega0

theorem towerR_positive {R:Rows} (hR:presents (· ≤ 3) false R) {H a:O}
    (hH:H∈PosMinSet R 3) (al:a < canonicalAnswer 2):
    towerR H a∈PosMinSet R 3 := by
  apply posMinSet_add_of_mem hR (by decide) hH
  rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR]
  exact canonicalRange_subset_of_le (by decide:1≤2) (by decide:2≤3) (lhValN_mem al)

theorem towerM_limit {H a:O} (hp:0 < H) (ha:Order.IsSuccLimit a):
    (⨆ i:Set.Iio a,towerM H i.1)=towerM H a := by
  haveI:Small.{0} (Set.Iio a):=small_Iio _
  haveI:Nonempty (Set.Iio a):=⟨⟨0,ha.bot_lt⟩⟩
  have norm:Order.IsNormal (towerM H):=
    (Ordinal.isNormal_mul_right hp).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  calc (⨆ i:Set.Iio a,towerM H i.1)=towerM H (⨆ i:Set.Iio a,i.1) :=
        (norm.map_iSup Ordinal.bddAbove_of_small).symm
    _=towerM H a:=by rw [ha.iSup_Iio]

theorem towerR_limit {H a:O} (ha:Order.IsSuccLimit a) (al:a < canonicalAnswer 2):
    (⨆ i:Set.Iio a,towerR H i.1)=H+kappaValN 2 S2 a := by
  haveI:Small.{0} (Set.Iio a):=small_Iio _
  haveI:Nonempty (Set.Iio a):=⟨⟨0,ha.bot_lt⟩⟩
  unfold towerR
  rw [←(Ordinal.isNormal_add_right H).map_iSup Ordinal.bddAbove_of_small,
      iSup_lhValN_eq_kappaValN_limit (by decide) S2_presents hardWallConverseN_two ha al]

theorem towerR_limit_bridge {R:Rows} (hR:presents (· ≤ 3) false R) {H a:O}
    (hH:HardWall R H) (al:a < canonicalAnswer 2):
    H+kappaValN 2 S2 a≤towerR H a ∧
    R 1 (H+kappaValN 2 S2 a) (towerR H a) := by
  have hle:=kappaValN_le_lhValN (by decide) S2_presents al
  have reach:S2 1 (kappaValN 2 S2 a) (lhValN 2 a):=by
    rw [kappaValN_eq_root_lhValN 2 S2 al]
    exact (canonical_root_N (by decide) S2_presents ⟨lhValN 2 a,lhValN_mem al⟩).2.1
  have reach3:R 1 (kappaValN 2 S2 a) (lhValN 2 a):=
    (agreement_through_coreBound hR _ ((lhValN_two_lt al).le.trans (Order.le_succ _)) 1 (by decide) _).2 reach
  exact ⟨(add_le_add_iff_left H).2 hle,
    (shift_iff_N hR (by decide) hH _ _ hle 1 le_rfl (by decide)).2 reach3⟩

theorem R3_wallStage_transfinite {R:Rows} (hR:presents (· ≤ 3) false R)
    {H:O} (hp:0 < H) (big:coreBound < H) (hH:HardWall R H)
    (absorb:root (R 1) H+H=H) (hP:H∈PosMinSet R 3) :
    ∀ a,0 < a → a < canonicalAnswer 2 → WallStage R 3 (towerM H a) (towerR H a) := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ap al
    by_cases suc:∃ b:O,a=b+1
    · obtain ⟨b,rfl⟩:=suc
      have bl:b < canonicalAnswer 2:=(lt_add_one b).trans al
      by_cases b0:b=0
      · subst b
        have prior:=root_absorb_omega_pow_tower hR (by decide) hp hH absorb hP 0
        have lh1:lhValN 2 1=1:=by rw [←zero_add (1:O),lhValN_succ (zero_lt_canonicalAnswerN (by decide)),lhValN_zero (by decide),zero_add]
        dsimp only at prior
        simp only [Nat.zero_add,Nat.cast_one] at prior
        rcases prior with ⟨lim,min,re,least,positive,wall,endpoint⟩
        simpa [towerM,towerR,lh1] using
          (show WallStage R 3 (H*ω^(1:O)) (H+1) from ⟨lim,min,re,least,positive,wall,endpoint⟩)
      · have bpos:0 < b:=pos_iff_ne_zero.2 b0
        have S:=ih b (lt_add_one b) bpos bl
        have E:=wallStage_succ hR (by decide) S
          (hp.trans_le le_self_add : 0 < towerR H b) (towerR_positive hR hP bl)
        rwa [towerM_succ hp big bpos bl,show towerR H b+1=towerR H (b+1) by rw [towerR,towerR,lhValN_succ bl,add_assoc]] at E
    · have lim:Order.IsSuccLimit a:=by
        refine Ordinal.isSuccLimit_iff.2 ⟨ap.ne',fun b ba=>?_⟩
        have ble: b+1≤a:=Order.add_one_le_of_lt ba.1
        exact ba.2 (lt_add_one b) (lt_of_le_of_ne ble (fun eq=>suc ⟨b,eq.symm⟩))
      obtain ⟨le,bridge⟩:=towerR_limit_bridge hR hH al
      exact wallStage_limit hR (by decide) lim (towerM H) (towerR H)
        (fun i j hij _=>towerM_mono hp hij)
        (fun i j hij hj=>towerR_mono hij (hj.trans al))
        (towerM_limit hp lim) (towerR_limit lim al)
        (fun i ip il=>ih i il ip (il.trans al))
        (fun i ip il=>(towerW_lt_next hp big ip (il.trans al)).trans
          (towerM_mono hp (by simpa [Order.succ_eq_add_one] using lim.succ_lt il)))
        (hp.trans_le le_self_add) le bridge (towerR_positive hR hP al)

#print axioms R3_wallStage_transfinite
end LogicUnity.CrossRepo.DotWalls3Transfinite
