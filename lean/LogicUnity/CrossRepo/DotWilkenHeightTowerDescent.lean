import LogicUnity.CrossRepo.DotWilkenHeightWilkenFixed

namespace LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
open Ordinal Wilken2021
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private theorem nest_sup_generic {Ω : ℕ→O} (L : Ladder Ω) {n m : ℕ} (hm:m≤n) :
    nest Ω n m<thetaLimSup Ω m := by
  rw [nest_eq L hm]
  exact (lt_thetaSup L (Nat.lt_succ_of_le hm) 1).trans_le
    (by
      unfold thetaLimSup
      have X := Ordinal.le_iSup (fun d:ℕ=>thetaSup Ω (d+m+1) m) (n-m)
      simpa only [show n-m+m+1=n+1 by omega] using X)

private theorem nest_above_level {Ω : ℕ→O} (L : Ladder Ω) (n m : ℕ) :
    Ω m≤nest Ω n m := by
  rw [nest]
  split_ifs <;> exact Omega_le_thetaLim L _ _

theorem nest_epsilon_generic {Ω : ℕ→O} (L : Ladder Ω) {n m : ℕ} (hm:m<n) :
    IsEps (nest Ω n m) ∧ Ω m<nest Ω n m := by
  rw [nest,if_pos hm]
  exact ((thetaLim_epsilon_iff L (nest_sup_generic L (Nat.succ_le_of_lt hm))).2
    (nest_above_level L n (m+1)))

private theorem nest_dvd_level {Ω : ℕ→O} (L : Ladder Ω) (n k : ℕ) :
    Ω k ∣ nest Ω n k := by
  have N : IsPrincipal (·+·) (nest Ω n k) := by
    rw [nest]
    split_ifs <;> exact thetaLim_principal L _ _
  have l := nest_above_level L n k
  exact principal_dvd_of_le (L.principal k) (L.pos k).ne' N ((L.pos k).trans_le l).ne' l

/-- The indicator runs through a pure nest to its final zero,
independently of the ordinal used as the base. -/
theorem chi_nest_zero {Ω : ℕ→O} (L : Ladder Ω) {n m : ℕ} (hn:0<n) (hm:m≤n) :
    chi Ω (nest Ω n m)=0 := by
  by_cases h:m<n
  · rw [nest,if_pos h]
    have d := nest_sup_generic L (Nat.succ_le_of_lt h)
    have v := nest_dvd_level L n (m+1)
    have hh := chi_theta L v (L.pos (m+1)) (by simpa only [add_zero] using d)
      (fun _ => by
        rw [add_zero]
        exact ((L.pos (m+1)).trans_le (nest_above_level L n (m+1))).ne')
    have z : logend (0:O)=0 := by simp [logend]
    simp only [add_zero, z, or_true, if_true] at hh
    rw [hh]
    exact chi_nest_zero L hn (Nat.succ_le_of_lt h)
  · have H : m=n := le_antisymm hm (Nat.le_of_not_lt h)
    subst n
    rw [nest,if_neg (lt_irrefl _)]
    have d : (0:O)<thetaLimSup Ω (m+1) := (L.pos (m+1)).trans (Omega_lt_thetaLimSup L m)
    have hh := chi_theta L (Δ:=0) (η:=0) (dvd_zero _) (L.pos (m+1))
      (by simpa only [zero_add] using d) (fun h => False.elim (hn.ne' h))
    have z : logend (0:O)=0 := by simp [logend]
    simpa only [zero_add,z,or_true,if_true,chi_of_lt L.zero_pos] using hh
termination_by n-m

theorem iota_nest_shift_rel {Ω B : ℕ→O} (L : Ladder Ω) (M : Ladder B) (d m : ℕ) :
    ∃ s, IT Ω B s (nest Ω (m+d+1) (m+1)) (nest B (m+d) m) := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.add_zero]
    rw [nest,if_neg (lt_irrefl _),nest,if_neg (lt_irrefl _)]
    exact ⟨1,IT.theta ((L.pos (m+2)).trans (Omega_lt_thetaLimSup L (m+1))) (.par M.zero_pos)⟩
  | succ d ih =>
    obtain ⟨s,I⟩ := ih (m+1)
    conv in (nest Ω (m+d.succ+1) (m+1)) => rw [nest,if_pos (by omega : m+1<m+d.succ+1)]
    conv in (nest B (m+d.succ) m) => rw [nest,if_pos (by omega : m<m+d.succ)]
    have E : m+1+d+1=m+d.succ+1 := by omega
    have F : m+1+d=m+d.succ := by omega
    rw [E,F] at I
    exact ⟨s+1,IT.theta (nest_sup_generic L (by omega)) I⟩

/-- Pure nests of length at least three descend one nesting level
under the Wilken μ operator, while shifting the base to the value of
the original nest. This is an arithmetic result, not a native-row match. -/
theorem mu_nest_descends {Ω B : ℕ→O} (L : Ladder Ω) (M : Ladder B)
    (n : ℕ) (hn : 2≤n) (_base : B 0=nest Ω n 0)
    (hi : B 0<oneInf Ω) :
    muOp Ω B (nest Ω n 0)=nest B (n-1) 0 := by
  let a := nest Ω n 0
  let x := nest Ω n 1
  let y := nest B (n-1) 0
  have xE := (nest_epsilon_generic L (by omega : 1<n)).1
  have xL := (nest_epsilon_generic L (by omega : 1<n)).2
  have yE : IsEps y := (nest_epsilon_generic M (by omega : 0<n-1)).1
  have Sd : nest Ω n 1<thetaLimSup Ω 1 := nest_sup_generic L (by omega)
  have A0 : arg0 Ω a=x := by
    unfold a
    rw [nest,if_pos (by omega : 0<n)]
    exact arg0_thetaLim L Sd
  have AD : argD Ω a=x := by
    unfold argD
    rw [A0]
    simpa only [add_zero] using ((lvl_split L (nest_dvd_level L n 1) (L.pos 1)).1 :
      lvl Ω 0 (x+0)=x)
  obtain ⟨s,I⟩ := iota_nest_shift_rel L M (n-1) 0
  have It : iotaT Ω B x=y := by
    simp only [Nat.zero_add,Nat.zero_add] at I
    rw [show n-1+1=n by omega] at I
    exact iotaT_eq L M hi I
  have absorb : Ω 1*x=x := by
    obtain ⟨b,Bb⟩ := RnCarlsonRecurrence.addIndecomp_iff_exists_opow.1
      ⟨L.pos 1,fun s h => (L.principal 1).add_eq_right h⟩
    have bx : b<x := (Ordinal.right_le_opow b Ordinal.one_lt_omega0).trans_lt (Bb ▸ xL)
    have P := principal_of_eps xE
    calc Ω 1*x = ((ω:O)^b)*((ω:O)^x) := by rw [Bb,xE]
         _ = (ω:O)^(b+x) := (Ordinal.opow_add _ _ _).symm
         _ = x := by rw [P.add_eq_right bx,xE]
  have xd : (ω:O)∣x := principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
    (principal_of_eps xE) ((L.pos 1).trans xL).ne' ((omega0_lt_Omega_succ L).trans xL).le
  have E : argD Ω a=Ω 1*(x+(0:ℕ)) := by rw [AD,Nat.cast_zero,add_zero,absorb]
  have C : chi B y=0 := chi_nest_zero M (by omega : 0<n-1) zero_le
  rw [muOp_eq L xd E,It,C,Nat.cast_zero,add_zero,add_zero]
  exact yE

/-- Uniform arithmetic successor-anchor seed family for replacing
finite-coefficient localizations. -/
theorem mu_std_tower_descends (n : ℕ) (hn : 0<n) :
    let a := thetaSup stdΩ (n+1) 0
    muOp stdΩ (baseΩ a) a=nest (baseΩ a) n 0 := by
  let a := thetaSup stdΩ (n+1) 0
  have E : a=nest stdΩ (n+1) 0 := thetaSup_eq_nest stdLadder (Nat.succ_pos n)
  have M := baseLadder (.inr (HeightTowerLocChains.isEps_thetaSup n) : IsE1 a)
  have R := mu_nest_descends stdLadder M (n+1) (by omega) ((baseΩ_zero a).trans E)
    (by simpa only [baseΩ_zero] using HeightTowerLocChains.thetaSup_lt_oneInf n)
  rw [←E,Nat.add_sub_cancel] at R
  exact R

#print axioms chi_nest_zero
#print axioms mu_nest_descends
#print axioms mu_std_tower_descends
end LogicUnity.CrossRepo.DotWilkenHeightTowerDescent
