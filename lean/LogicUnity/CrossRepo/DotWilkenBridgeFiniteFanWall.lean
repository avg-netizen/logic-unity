import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanWall
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenHeight RnKappaIndex
open DotWilkenBridgeLeastPureTail DotWilkenBridgeFiniteCarrySupply
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeNativeCellFold
open DotWilkenBridgeFiniteFanMin DotWilkenBridgeMarkedNativeCut

private theorem cycle_coefficient (a : O) (H : 1+a=a) (n : ℕ) :
    (a+1)*(n:O)+a=a*((n+1:ℕ):O) := by
  induction n with
  | zero => simp
  | succ n IH =>
    rw [Nat.cast_succ,mul_add_one,add_assoc,
      (show (a+1)+a=a+a by rw [add_assoc,H]),
      ←add_assoc,IH,←mul_add_one,←Nat.cast_succ]

theorem terminal_fan_roof_admitted {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) {n : ℕ} (hn : 0<n)
    (cases : muVal R a=(ω:O)^(a*(n:O)) ∨ muVal R a=(ω:O)^(a*(n:O)+1)) :
    cutGrid R a (muVal R a) (a*(n:O)+1)≤lhVal a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  let η : O := a*(n:O)
  let k := kappaVal R a
  have ηB : η<a*ω := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
  have ηL : Order.IsSuccLimit η := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change Order.IsSuccLimit (a*((m+1:ℕ):O))
    rw [Nat.cast_succ,mul_add_one]
    exact Ordinal.isSuccLimit_add _ (ep ▸ isSuccLimit_omega0_opow ap)
  rcases cases with l|u
  · let ξ : O := ω^η
    have t : ξ=muVal R a := l.symm
    rw [←t]
    let f := fun j : Set.Iio η => powerWidthIdx R a j.val
    have FF (j : Set.Iio η) : f j=j.val+1 :=
      mul_left_cancel₀ ap.ne' (powerCap_first_cycles hR aA ep (j.2.trans ηB)
        (((opow_lt_opow_iff_right one_lt_omega0).2 j.2).trans_eq t))
    have eq : limitPowerCut R a η=a*η := by
      unfold limitPowerCut
      congr 1
      change (⨆ j,f j)=η
      refine le_antisymm (Ordinal.iSup_le fun j => (FF j).trans_le (ηL.add_one_lt j.2).le) ?_
      apply le_of_forall_lt
      intro j jl
      exact ((lt_add_one j).trans_eq (FF ⟨j,jl⟩).symm).trans_le (Ordinal.le_iSup f ⟨j,jl⟩)
    obtain ⟨e,L,_,C,_⟩ := terminal_finite_tail_cut_bounds hR aA ep ηL 0
      (by simpa only [Nat.cast_zero,add_zero] using t)
    rw [eq] at L
    have E : e=a*(η+1) := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have D := (relative_cycle_wall_mul_nat ep m)
      obtain ⟨_,K,_⟩ := relative_first_crossing_cell
        (show Order.IsSuccLimit a from ep ▸ isSuccLimit_omega0_opow ap)
      rw [ep] at K
      have F := relative_grid_restart_lh ap (dvd_mul_of_dvd_left (dvd_mul_right a _) _) D K
      have A : (a*(a+1))*(m:O)+a*a=a*η := by
        rw [mul_assoc,←mul_add,cycle_coefficient a (ai.2 1 a1) m]
        change a*(a*((m+1:ℕ):O))=a*(a*(n:O))
        rw [hm]
      rw [←add_assoc,A,←mul_add_one] at F
      exact (F.2 L.1).antisymm (L.2 F.1)
    rw [E] at C
    have Z : liftChart R a (nuVal R a ξ) (a*(η+1))=cutGrid R a ξ (η+1) := by
      rw [←add_zero (a*(η+1)),lift_mul_add ap,kappaVal_zero hR,add_zero]; rfl
    have V := (nuVal_mem_nuSet hR a1 aA ai t.le).1.2
    have Q : liftChart R a (nuVal R a ξ) (a*(η+1))≤lhVal a :=
      (chart_adjunction hR aA ep V).2 (by simpa only [terminalCap,Nat.cast_zero,add_zero] using C)
    exact Z ▸ Q
  · have nt : (ω:O)^η<muVal R a :=
      ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one η)).trans_eq u.symm
    have C := powerCap_first_cycles hR aA ep ηB nt
    have I : powerWidthIdx R a η=η+1 := mul_left_cancel₀ ap.ne' C
    have W : nuWidth R a (ω^η)=k*(η+1) := by rw [←powerWidthIdx_mul hR aA ep nt,I]
    obtain ⟨r,_,H⟩ := successor_power_terminal_residue hR aA ep u.symm
    rw [W,←u] at H
    exact H.symm ▸ le_self_add

private theorem reflect_fan_at_wall {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) {n : ℕ} {B : O} (L : B≤lhVal a) (F : CarryFan R n B) :
    CarryFan R n (kappaVal R a) := by
  obtain ⟨v,x,y,vB,F,gap⟩ := F
  let Z : Finset O := insert v ((Finset.univ.image x)∪(Finset.univ.image y))
  have vZ : v∈Z := Finset.mem_insert_self _ _
  have xZ (i) : x i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have yZ (i) : y i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have zL (w : O) (hw : w∈Z) : w<lhVal a := by
    rcases Finset.mem_insert.1 hw with rfl|hj
    · exact vB.trans_le L
    rcases Finset.mem_union.1 hj with hx|hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
      exact ((F i).2.1.trans (F i).2.2.1).trans_le L
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hy
      exact (F i).2.2.1.trans_le L
  obtain ⟨f,K,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 zL
  refine ⟨f v,f ∘ x,f ∘ y,fb _ vZ,?_,?_⟩
  · intro i
    obtain ⟨l,m,_,U,V,W⟩ := F i
    exact ⟨K.1 _ vZ _ (xZ i) l,K.1 _ (xZ i) _ (yZ i) m,fb _ (yZ i),
      K.2.2 _ vZ _ (xZ i) U,K.2.2 _ vZ _ (yZ i) V,K.2.1 _ (xZ i) _ (yZ i) W⟩
  · intro i j ij
    exact K.1 _ (yZ i) _ (xZ j) (gap i j ij)

private theorem fan_at_terminal_roof {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) {n : ℕ} (_hn : 0<n)
    (roofL : cutGrid R a (muVal R a) (a*(n:O)+1)≤lhVal a) :
    CarryFan R n (cutGrid R a (muVal R a) (a*(n:O)+1)+1) ∧
    R 2 (nuVal R a (muVal R a)) (cutGrid R a (muVal R a) (a*(n:O)+1)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let q := a*(n:O)
  let ξ := muVal R a
  let k := kappaVal R a
  let v := nuVal R a ξ
  let lo (i : Fin n) : O := a*((i.val+1:ℕ):O)
  let x (i : Fin n) : O := cutGrid R a ξ (lo i)
  let y (i : Fin n) : O := cutGrid R a ξ (lo i+1)
  let roof := cutGrid R a ξ (q+1)
  have H := nuVal_mem_nuSet hR a1 aA ai (ξ:=ξ) le_rfl
  have tip : roof∈blockJBar R a ξ := by
    rw [blockJBar,if_neg (lt_irrefl ξ)]
    exact ⟨le_self_add,roofL⟩
  have facts (i : Fin n) :
      v<x i ∧ x i<y i ∧ y i≤roof ∧ R 2 v (x i) ∧ R 2 v (y i) ∧ R 1 (x i) (y i) := by
    have P : 0<lo i := mul_pos ap (by exact_mod_cast (Nat.succ_pos i.val))
    have L : lo i≤q := (Ordinal.isNormal_mul_right ap).monotone
      (by exact_mod_cast (Nat.succ_le_of_lt i.isLt))
    have Lt : lo i+1≤q+1 := add_le_add_left L 1
    have Y : y i≤roof := (add_le_add_iff_left _).2 ((mul_le_mul_iff_right₀ kp).2 Lt)
    have A : v<x i := lt_add_of_pos_right _ (mul_pos kp P)
    have B : x i<y i := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
    have ybar := bar_bounds tip (A.trans B).le Y
    have xbar := bar_bounds ybar A.le B.le
    have vx : R 2 v (x i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).2
      ⟨xbar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have vy : R 2 v (y i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai le_rfl).2
      ⟨ybar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have R := (native_marked_carry_at_restart hR aA ep le_rfl i.val ybar).1
    exact ⟨A,B,Y,vx,vy,R⟩
  have gap (i j : Fin n) (ij : i<j) : y i<x j := by
    have one : (i.val+1:ℕ)≤j.val := Nat.succ_le_of_lt ij
    have l : lo i≤a*(j.val:O) := (Ordinal.isNormal_mul_right ap).monotone (by exact_mod_cast one)
    have s : lo i+1<lo j := by
      change lo i+1<a*((j.val+1:ℕ):O)
      rw [Nat.cast_succ,mul_add_one]
      exact (add_le_add_left l 1).trans_lt ((add_lt_add_iff_left _).2 a1)
    exact (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono s)
  refine ⟨⟨v,x,y,le_self_add.trans_lt (lt_add_one _),?_,gap⟩,?_⟩
  · intro i
    obtain ⟨L,M,N,P,Q,S⟩ := facts i
    exact ⟨L,M,N.trans_lt (lt_add_one _),P,Q,S⟩
  · exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai (ξ:=ξ) le_rfl).2
      ⟨tip,dvd_add H.2.1 (dvd_mul_right _ _)⟩

theorem fanHost_wall_and_least_bound {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) {a : O} (F : FanHost R n a) :
    let top := cutGrid R a (muVal R a) (a*(n:O)+1)
    top=lhVal a ∧ top=lh2 R (nuVal R a (muVal R a)) ∧
      IsLeast {B | CarryFan R n B} (top+1) := by
  let top := cutGrid R a (muVal R a) (a*(n:O)+1)
  have K := fanHost_mu_cases hR F
  obtain ⟨B,M,aA,ep,aB,BL,lo,hi⟩ := F
  have L : top≤lhVal a := terminal_fan_roof_admitted hR aA ep hn K
  obtain ⟨T,Row⟩ := fan_at_terminal_roof hR aA ep hn L
  have N : lhVal a≤top := by
    by_contra! strict
    exact aB.not_ge (M.2 (reflect_fan_at_wall hR aA (Order.add_one_le_of_lt strict) T))
  have B' : B=top+1 := (M.2 T).antisymm (by
    by_contra! h
    have j : B≤lhVal a := (Order.lt_add_one_iff.1 h).trans L
    exact aB.not_ge (M.2 (reflect_fan_at_wall hR aA j M.1)))
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have v := (nuVal_mem_nuSet hR a1 aA ai (ξ:=muVal R a) le_rfl).1
  exact ⟨L.antisymm N,((isLhK_two_lh2_of_mem_compI hR aA v).2 _ Row).antisymm
    ((nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ:=muVal R a) le_rfl).2.1.trans N),B' ▸ M⟩

set_option pp.fullNames true in
#print axioms terminal_fan_roof_admitted
set_option pp.fullNames true in
#print axioms fanHost_wall_and_least_bound


/-- This closed form uses the native cap, whichever of the two
adjacent powers it is. No matching of later named anchors is assumed. -/
theorem fanHost_explicit_native_wall {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) {a : O} (F : FanHost R n a) :
    let top := a*muVal R a+a*(a*(n:O)+1)
    lhVal a=top ∧ IsLeast {B | CarryFan R n B} (top+1) := by
  obtain ⟨f,b,H,ba,B⟩ := fanHost_exists hR hn
  obtain ⟨t,J,tc,_,_⟩ := least_tail_absolute_value_at_first_host hR
  have eq : f=t := (H.2 J.1).antisymm (J.2 H.1)
  have e : b=a := fanHost_unique hR B F
  have ac : a<nativeChainIndex 1 := e ▸ (eq ▸ ba).trans tc
  have aA := F.choose_spec.2.1
  have ep := F.choose_spec.2.2.1
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR ac.le ep
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have P : 0<a*(n:O) := mul_pos ap (by exact_mod_cast hn)
  have L : a*(n:O)<a*ω := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
  have limit : Order.IsSuccLimit (a*ω) := by
    rw [show a*ω=(ω:O)^(a+1) by rw [opow_add_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one a))
  have N : nuVal R a (muVal R a)=a*muVal R a := by
    rcases fanHost_mu_cases hR F with lower|upper
    · rw [lower]
      have M := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA ep L.le P lower.ge
      rwa [K] at M
    · rw [upper]
      have M := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA ep
        (limit.add_one_lt L).le (P.trans (lt_add_one _)) upper.ge
      rwa [K] at M
  obtain ⟨W,_,S⟩ := fanHost_wall_and_least_bound hR hn F
  dsimp only [cutGrid] at W S
  rw [N,K] at W S
  exact ⟨W.symm,S⟩

set_option pp.fullNames true in
#print axioms fanHost_explicit_native_wall

end LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanWall
