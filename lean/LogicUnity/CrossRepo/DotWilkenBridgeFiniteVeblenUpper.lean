import LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal
import LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
import LogicUnity.CrossRepo.RnSharpWilkenLandmarks
import LogicUnity.CrossRepo.HeightThetaGammaZero

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteVeblenUpper
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgePowerTerminal (terminal_cap_floor)
open DotWilkenBridgeSquareThreshold
open RnVeblenOmega (ForkPos)
open RnSharpWilkenLandmarks (forkPos_of_vec fork_sharp_source_le)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local)

private theorem nat_succ_lt_eps {α : O} (ep : (ω:O)^α=α) (n : ℕ) :
    ((n+1:ℕ):O)<α :=
  (natCast_lt_omega0 _).trans_le ((opow_one (ω:O)).symm.le.trans
    ((opow_le_opow_right omega0_pos (admissible_epsilon ep).1.le).trans_eq ep))

noncomputable def forkBase (n : ℕ) : O := veblen ((n+1:ℕ):O) 0

private theorem forkBase_lt_gamma (n : ℕ) : forkBase n<Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    (zero_le.trans_lt omega0_lt_gamma0_local)

private theorem forkBase_epsilon (n : ℕ) : (ω:O)^(forkBase n)=forkBase n := by
  unfold forkBase
  rw [←veblen_zero_apply]
  have p : (0:O)<((n+1:ℕ):O) := by exact_mod_cast (Nat.succ_pos n)
  exact veblen_veblen_of_lt p 0

/-- A native μ reaching ω^(n+1) produces the actual n+1-target
fork at the ν-block of that index. With strict inequality all
points of the fork are strictly below the component wall. -/
theorem fork_at_power_block {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (n : ℕ)
    (ge : (ω:O)^((n+1:ℕ):O)≤muVal R α) :
    ∃ c : O, ∃ y : Fin (n+1)→O,
     c<y ⟨0,Nat.succ_pos _⟩ ∧
       (∀ i : Fin n, y ⟨i.val,by omega⟩<y ⟨i.val+1,by omega⟩) ∧
       (∀ i, R 2 c (y i)) ∧
       (∀ i, y i≤lhVal α) ∧
       ((ω:O)^((n+1:ℕ):O)<muVal R α → ∀ i,y i<lhVal α) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal R α
  let m : O := (n+1:ℕ)
  let ξ : O := (ω:O)^m
  let c := nuVal R α ξ
  let y (i : Fin (n+1)) : O := c+k*((i.val+1:ℕ):O)
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have hN := nuVal_mem_nuSet hR a1 aA ai ge
  have ym (i : Fin (n+1)) : y i≤c+k*m := by
    apply add_le_add_right
    apply mul_le_mul_right
    change ((i.val+1:ℕ):O)≤((n+1:ℕ):O)
    exact_mod_cast (show i.val+1≤n+1 by omega)
  have BL : ∀ i,y i∈blockJBar R α ξ := by
    intro i
    rcases ge.lt_or_eq with nt|e
    · have W := powerCap_below_base hR aA ep (nat_succ_lt_eps ep n) nt
      have I : powerWidthIdx R α m=m+1 := mul_left_cancel₀ (zero_lt_one.trans a1).ne' W
      have endp := nuWidth_endpoint hR aA ep nt
      rw [←powerWidthIdx_mul hR aA ep nt,I] at endp
      unfold blockJBar
      rw [if_pos nt,←endp]
      exact ⟨le_self_add,(ym i).trans_lt ((add_lt_add_iff_left _).2
        ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one m)))⟩
    · have H := terminal_cap_floor hR aA ep (nat_succ_lt_eps ep n) e
      unfold terminalCap at H
      have e' : muVal R α = ξ := e.symm
      rw [e,e'] at H
      have L := (chart_adjunction hR aA ep hN.1.2).2 H
      have V : c+k*m≤lhVal α := by
        change liftChart R α c (α*m) ≤ lhVal α at L
        rw [←add_zero (α*m),lift_mul_add (zero_lt_one.trans a1),kappaVal_zero hR,add_zero] at L
        exact L
      unfold blockJBar
      rw [if_neg (not_lt_of_ge e.ge)]
      exact ⟨le_self_add,(ym i).trans V⟩
  have tight (nt : ξ<muVal R α) (i : Fin (n+1)) : y i<lhVal α := by
    have H := BL i
    rw [blockJBar,if_pos nt] at H
    exact H.2.trans_le (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt nt)).1.2
  refine ⟨c,y,?_,?_,?_,?_,tight⟩
  · simpa only [y,Fin.val_mk,zero_add,Nat.cast_one,mul_one] using lt_add_of_pos_right c kp
  · intro i
    apply (add_lt_add_iff_left c).2
    apply (Ordinal.isNormal_mul_right kp).strictMono
    exact_mod_cast (show i.val+1 < (i.val+1)+1 by omega)
  · intro i
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ge).2
      ⟨BL i,dvd_add hN.2.1 (dvd_mul_right _ _)⟩
  · intro i
    exact ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,ge,BL i⟩).2

theorem native_mu_lt_power_below_forkBase {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (ep : (ω:O)^α=α) (n : ℕ) (ha : α<forkBase n) :
    muVal R α < (ω:O)^((n+1:ℕ):O) := by
  have aΓ := ha.trans (forkBase_lt_gamma n)
  have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have κ := (native_epsilon_fixed_through_gamma0 hR aΓ.le ep).1
  have small := no_self_exceeding_below_gamma0 hR α aΓ ep
  have wall := lhVal_lt_kappa_mul_base_of_mu_le hR aA ep small
  rw [κ] at wall
  have e := forkBase_epsilon n
  have mulInd : IsPrincipal (·*·) (forkBase n) :=
    ((congrArg (fun z : O=>ω^z) e).trans e) ▸ isPrincipal_mul_omega0_opow_opow _
  by_contra! big
  obtain ⟨c,y,h0,inc,rows,up,_⟩ := fork_at_power_block hR aA ep n big
  have F := forkPos_of_vec y h0 inc rows
  have low := fork_sharp_source_le hR F
  have H : forkBase n ≤ c :=
    (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans
      (by simpa only [forkBase,Nat.cast_succ] using low)
  exact ((h0.trans_le (up _)).trans (wall.trans (mulInd ha ha))).not_ge H

theorem native_mu_le_power_at_forkBase {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    muVal R (forkBase n) ≤ (ω:O)^((n+1:ℕ):O) := by
  let α := forkBase n
  have aΓ := forkBase_lt_gamma n
  have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have ep := forkBase_epsilon n
  have κ := (native_epsilon_fixed_through_gamma0 hR aΓ.le ep).1
  by_contra! big
  obtain ⟨c,y,h0,inc,rows,up,tight⟩ := fork_at_power_block hR aA ep n big.le
  let Z : Finset O := insert c (Finset.univ.image y)
  have bound (z : O) (hz : z∈Z) : z<lhVal α := by
    rcases Finset.mem_insert.1 hz with h|h
    · exact h ▸ h0.trans (tight big _)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 h
      exact tight big i
  obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 bound
  have M (i : Fin (n+1)) : y i∈Z :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have C : c∈Z := Finset.mem_insert_self _ _
  have Fk := forkPos_of_vec (fun i=>f (y i)) (F.1 _ C _ (M _) h0)
    (fun i=>F.1 _ (M _) _ (M _) (inc i))
    (fun i=>F.2.2 _ C _ (M _) (rows i))
  have low := fork_sharp_source_le hR Fk
  have H : α≤f c := (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans
      (by simpa only [α,forkBase,Nat.cast_succ] using low)
  exact (κ ▸ fb c C).not_ge H

set_option pp.fullNames true in
#print axioms fork_at_power_block
set_option pp.fullNames true in
#print axioms native_mu_lt_power_below_forkBase
set_option pp.fullNames true in
#print axioms native_mu_le_power_at_forkBase
end LogicUnity.CrossRepo.DotWilkenBridgeFiniteVeblenUpper
