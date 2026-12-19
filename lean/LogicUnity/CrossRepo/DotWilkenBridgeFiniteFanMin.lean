import LogicUnity.CrossRepo.DotWilkenBridgeFiniteCarrySupply
import LogicUnity.CrossRepo.DotWilkenBridgeCarryNormalForm

namespace LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenHeight
open RnKappaIndex (laws)
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
open DotWilkenBridgeLeastPureTail DotWilkenBridgeFiniteCarrySupply
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeNativeCellFold
open DotWilkenBridgeMarkedNativeCut
open RnSerialCalibration (rows2_rows1)
open Alexander313.Carlson (coreBound)

def FanAt (R : Rows) (n : ℕ) (B c : O) : Prop :=
  ∃ x y : Fin n → O,
    c<B ∧ (∀ i, c<x i ∧ x i<y i ∧ y i<B ∧ R 2 c (x i) ∧ R 2 c (y i) ∧ R 1 (x i) (y i)) ∧
      ∀ i j, i<j → y i<x j

private theorem fan_shift {R : Rows} {n : ℕ} {B c d b : O} (D : d≤c)
    (F : FanAt R n B c) (cb : c-d<b)
    (yb : ∀ x y : O, c<x → x<y → y<B → R 2 c x → R 2 c y → R 1 x y → y-d<b)
    (shift : ∀ u v : O, c≤u → u≤v → v-d<b →
      (R 1 u v → R 1 (u-d) (v-d)) ∧ (R 2 u v → R 2 (u-d) (v-d))) :
    CarryFan R n b := by
  obtain ⟨x,y,_,F,G⟩ := F
  have order {u v : O} (cu : c≤u) (uv : u<v) : u-d<v-d :=
    (add_lt_add_iff_left d).1 (by
      rw [Ordinal.add_sub_cancel_of_le (D.trans cu),
          Ordinal.add_sub_cancel_of_le (D.trans (cu.trans uv.le))]
      exact uv)
  refine ⟨c-d,fun i => x i-d,fun i => y i-d,cb,?_,?_⟩
  · intro i
    obtain ⟨l,m,bb,P,Q,S⟩ := F i
    have H := yb (x i) (y i) l m bb P Q S
    exact ⟨order le_rfl l,order l.le m,H,
      (shift c (x i) le_rfl l.le ((order l.le m).trans H)).2 P,
      (shift c (y i) le_rfl (l.trans m).le H).2 Q,
      (shift (x i) (y i) l.le m.le H).1 S⟩
  · intro i j ij
    exact order ((F i).1.trans (F i).2.1).le (G i j ij)

/-- Global least fan bound cannot live in a non-epsilon component. -/
theorem least_fan_component_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) {a B c : O} (aA : a<A) (cC : c∈CompI R a)
    (F : FanAt R n B c) (M : IsLeast {B | CarryFan R n B} B) : (ω:O)^a=a := by
  obtain ⟨x,y,cB,H,G⟩ := F
  let i : Fin n := ⟨0,hn⟩
  have ca : kappaVal R a<c := cC.1.lt_of_ne (fun e =>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (e ▸ (kappaVal_spec hR aA).1) (H i).1 (H i).2.2.2.1)
  have ap : 0<a := by
    by_contra! e
    have a0 := nonpos_iff_eq_zero.1 e
    have C := cC.2
    rw [a0,lhVal_zero] at C
    exact (zero_le.trans_lt ca).not_ge C
  obtain ⟨g,b,E,pow⟩ := exists_add_opow_last a ap
  by_contra! he
  have ba : b<a := by
    have w := (Ordinal.right_le_opow b Ordinal.one_lt_omega0).trans pow
    refine w.lt_of_ne (fun e => he ?_)
    rw [←e]
    exact (pow.trans_eq e.symm).antisymm (Ordinal.right_le_opow b Ordinal.one_lt_omega0)
  let d := kappaVal R a
  have wall : lhVal a=d+lhVal b := by
    change lhVal a=kappaVal R a+lhVal b; rw [E]; exact lhVal_add_opow hR (E ▸ aA)
  have bB : lhVal b<d := lhVal_lt_kappaVal_of_lt hR ba aA
  have cmp (v : O) (dv : d≤v) (vL : v≤lhVal a) : v-d<d :=
    ((add_le_add_iff_left d).1 ((Ordinal.add_sub_cancel_of_le dv).trans_le
      (vL.trans_eq wall))).trans_lt bB
  have Root := (kappaVal_spec hR aA).2.1
  have rc := (laws hR).between Root.1 cC.1 cC.2
  have T := fan_shift (R:=R) ca.le ⟨x,y,cB,H,G⟩ (cmp c ca.le cC.2)
    (fun u v cu uv _ _ V _ => cmp v (ca.le.trans (cu.trans uv).le)
      (Root.2 ((laws hR).trans rc (rows2_rows1 hR V)))) (by
        intro u v cu uv _
        have du : d≤u := ca.le.trans cu
        have dv : d≤v := du.trans uv
        have p : 0<u-d := pos_iff_ne_zero.2 (fun z =>
          (ca.trans_le cu).ne (by simpa only [z,add_zero] using (Ordinal.add_sub_cancel_of_le du)))
        have q : u-d≤v-d := (add_le_add_iff_left d).1 (by
          rw [Ordinal.add_sub_cancel_of_le du,Ordinal.add_sub_cancel_of_le dv]; exact uv)
        have S := min1_shift_iff hR (kappaVal_spec hR aA).1 p q
        rw [Ordinal.add_sub_cancel_of_le du,Ordinal.add_sub_cancel_of_le dv] at S
        exact ⟨S.1.1,S.2.1⟩)
  exact (ca.trans cB).not_ge (M.2 T)

theorem least_fan_source_grid {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {a B c : O} (aA : a<A) (ep : (ω:O)^a=a) (cC : c∈CompI R a)
    (F : FanAt R n B c) (M : IsLeast {B | CarryFan R n B} B) : kappaVal R a∣c := by
  by_contra N
  let k := kappaVal R a
  let q := c/k
  let d := k*q
  let r := c%k
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have rp : 0<r := pos_iff_ne_zero.2 (fun z => N (Ordinal.dvd_iff_mod_eq_zero.2 z))
  have C : d+r=c := Ordinal.div_add_mod c k
  have dc : d≤c := le_self_add.trans C.le
  have E : c-d=r := by rw [←C,Ordinal.add_sub_cancel]
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have T := fan_shift (R:=R) dc F (E.symm ▸ rk)
    (fun u v cu uv _ _ V _ => (add_lt_add_iff_left d).1
      ((Ordinal.add_sub_cancel_of_le (dc.trans (cu.trans uv).le)).trans_lt
        (positive_residual_cannot_leave_cell hR aA ep rp rk (C.symm ▸ rows2_rows1 hR V)))) (by
      intro u v cu uv vb
      have du : d≤u := dc.trans cu
      have dv : d≤v := du.trans uv
      have U := Ordinal.add_sub_cancel_of_le du
      have V := Ordinal.add_sub_cancel_of_le dv
      have p : 0<u-d := rp.trans_le ((add_le_add_iff_left d).1 (C.trans_le (cu.trans_eq U.symm)))
      have q' : u-d≤v-d := (add_le_add_iff_left d).1 (U.trans_le (uv.trans_eq V.symm))
      have S := smallInterval_recurrence hR a1 aA ai q (u-d) (v-d) p q' vb.le
      change (R 1 (d+(u-d)) (d+(v-d)) ↔ _) ∧ (R 2 (d+(u-d)) (d+(v-d)) ↔ _) at S
      rw [U,V] at S
      exact ⟨S.1.1,S.2.1⟩)
  obtain ⟨x,y,cB,H,G⟩ := F
  exact (cC.1.trans_lt cB).not_ge (M.2 T)

set_option pp.fullNames true in
#print axioms least_fan_component_epsilon
set_option pp.fullNames true in
#print axioms least_fan_source_grid


private theorem fan_at_grid_forces_power {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) {a B c : O} (aA : a<A) (ep : (ω:O)^a=a)
    (cC : c∈CompI R a) (D : kappaVal R a∣c)
    (low : muVal R a<(ω:O)^(a*ω)) (F : FanAt R n B c) :
    (ω:O)^(a*(n:O))≤muVal R a := by
  obtain ⟨x,y,_,F,G⟩ := F
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  obtain ⟨ξ,hξ,xb⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 cC
  let i : Fin n := ⟨0,hn⟩
  have E := low_mu_strict_grid_source_is_nu hR aA ep hξ low xb D (F i).1 (F i).2.2.2.1
  let k := kappaVal R a
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have Cd := (nuVal_mem_nuSet hR a1 aA ai hξ).2.1
  have addr (w : O) (cw : c≤w) (W : R 2 c w) : ∃ j, c+k*j=w := by
    rw [E] at W cw ⊢
    have D := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 W).2
    obtain ⟨j,J⟩ := (Ordinal.dvd_iff_mod_eq_zero).2 ((rem_eq_zero_iff kp Cd cw).2 D)
    exact ⟨j,(congrArg (nuVal R a ξ+·) J.symm).trans (Ordinal.add_sub_cancel_of_le cw)⟩
  let f (i : Fin n) : O := Classical.choose (addr (x i) (F i).1.le (F i).2.2.2.1)
  let g (i : Fin n) : O := Classical.choose (addr (y i) ((F i).1.trans (F i).2.1).le (F i).2.2.2.2.1)
  have X (i : Fin n) : cutGrid R a ξ (f i)=x i := by
    simpa only [cutGrid,←E] using Classical.choose_spec (addr (x i) (F i).1.le (F i).2.2.2.1)
  have Y (i : Fin n) : cutGrid R a ξ (g i)=y i := by
    simpa only [cutGrid,←E] using Classical.choose_spec
      (addr (y i) ((F i).1.trans (F i).2.1).le (F i).2.2.2.2.1)
  have order (p q : O) (L : cutGrid R a ξ p<cutGrid R a ξ q) : p<q :=
    (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left (nuVal R a ξ)).1 L)
  apply (native_finite_disjoint_carry_gate hR aA ep hn).2
  refine ⟨ξ,hξ,f,g,?_,?_⟩
  · intro j
    obtain ⟨L,M,_,P,Q,U⟩ := F j
    have K : cutGrid R a ξ 0 = c := by simp [cutGrid,E]
    exact ⟨order _ _ (by rw [K,X]; exact L),order _ _ (by rw [X,Y]; exact M),
      by rwa [X,←E],by rwa [Y,←E],by rwa [X,Y]⟩
  · intro i j ij
    exact order _ _ (by rw [Y,X]; exact G i j ij)

theorem least_fan_host_lower {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) :
    ∃ a b B : O, IsLeast {B | CarryFan R n B} B ∧ IsLeast {a | TailHost R a} a ∧
      b<a ∧ b<A ∧ (ω:O)^b=b ∧ kappaVal R b<B ∧ B≤lhVal b+1 ∧
      (ω:O)^(b*(n:O))≤muVal R b ∧ muVal R b<(ω:O)^(b*ω) := by
  obtain ⟨a,H,Fa⟩ := carry_fans_below_first_tail_host hR
  obtain ⟨p,Hp,pB,_,_⟩ := least_tail_absolute_value_at_first_host hR
  have ap : a=p := (H.2 Hp.1).antisymm (Hp.2 H.1)
  have aB := ap.symm ▸ pB
  have κa := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aB.le H.1.2.1
  let B : O := sInf {B | CarryFan R n B}
  have M : IsLeast {B | CarryFan R n B} B := isLeast_csInf ⟨a,Fa n⟩
  obtain ⟨c,F⟩ : ∃ c, FanAt R n B c := M.1
  have cB : c<B := by obtain ⟨_,_,L,_,_⟩ := F; exact L
  have ca := cB.trans_le (M.2 (Fa n))
  have cc : c<coreBound := ca.trans (κa ▸ kappaVal_lt_coreBound hR H.1.1)
  let b := kIndex c
  have bA : b<A := (kIndex_spec_of_lt_coreBound cc).1
  have cC : c∈CompI R b := (kIndex_eq_iff_mem_compI hR bA).1 rfl
  have ba : b<a := by
    by_contra! L
    have K : kappaVal R a≤kappaVal R b := by
      rcases L.lt_or_eq with l|e
      · exact (kappaVal_strictMono hR l bA).le
      · rw [e]
    exact ca.not_ge (κa ▸ K.trans cC.1)
  have ep := least_fan_component_epsilon hR hn bA cC F M
  have G := least_fan_source_grid hR bA ep cC F M
  have low : muVal R b<(ω:O)^(b*ω) := by
    by_contra! L
    obtain ⟨ξ,hξ,y,z,u,l,m,n,U,V,W,ub⟩ := (unmarked_tail_limit_gate hR bA ep).1 L
    obtain ⟨b1,bi⟩ := admissible_epsilon ep
    have vC := (nuVal_mem_nuSet hR b1 bA bi hξ).1
    have D := (nuVal_mem_nuSet hR b1 bA bi hξ).2.1
    exact ba.not_ge (H.2 ⟨bA,ep,nuVal R b ξ,vC,D,y,z,u,l,m,n,U,V,W⟩)
  have Hwall : B≤lhVal b+1 := by
    obtain ⟨x,y,_,F,J⟩ := F
    have root := (kappaVal_spec hR bA).2.1
    have rc := (laws hR).between root.1 cC.1 cC.2
    apply M.2
    refine ⟨c,x,y,cC.2.trans_lt (lt_add_one _),?_,J⟩
    intro i
    obtain ⟨L,P,_,U,V,W⟩ := F i
    have T := root.2 ((laws hR).trans rc (rows2_rows1 hR V))
    exact ⟨L,P,T.trans_lt (lt_add_one _),U,V,W⟩
  exact ⟨a,b,B,M,H,ba,bA,ep,cC.1.trans_lt cB,Hwall,fan_at_grid_forces_power hR hn bA ep cC G low F,low⟩

set_option pp.fullNames true in
#print axioms least_fan_host_lower

/-- Once the native cap exceeds even the successor power, the full
marked finite fan fits strictly below the wall and reflects below the component. -/
theorem strict_finite_overshoot_reflects_fan {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ep : (ω:O)^a=a) (n : ℕ)
    (strict : (ω:O)^(a*(n:O)+1)<muVal R a) :
    CarryFan R n (kappaVal R a) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let q := a*(n:O)
  let ξ : O := ω^(q+1)
  let k := kappaVal R a
  let v := nuVal R a ξ
  let lo (i : Fin n) : O := a*((i.val+1:ℕ):O)
  let x (i : Fin n) : O := cutGrid R a ξ (lo i)
  let y (i : Fin n) : O := cutGrid R a ξ (lo i+1)
  let roof := cutGrid R a ξ (q+1)
  have H := nuVal_mem_nuSet hR a1 aA ai strict.le
  have nt : (ω:O)^q<muVal R a :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one q)).trans strict
  have qB : q<a*ω := (Ordinal.isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
  have C := powerCap_first_cycles hR aA ep qB nt
  have I : powerWidthIdx R a q=q+1 := mul_left_cancel₀ ap.ne' C
  have W : nuWidth R a (ω^q)=k*(q+1) := by rw [←powerWidthIdx_mul hR aA ep nt,I]
  have N := successor_power_exact_width_nonterminal hR aA ep strict
  have Y := nuWidth_endpoint hR aA ep strict
  change nuWidth R a ξ=_ at N
  rw [N,W,←add_assoc] at Y
  have rN : roof<nuVal R a (ξ+1) := (lt_add_of_pos_right _ kp).trans_eq Y
  have tip : roof∈blockJBar R a ξ := by rw [blockJBar,if_pos strict]; exact ⟨le_self_add,rN⟩
  have roofL : roof<lhVal a := rN.trans_le
    (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt strict)).1.2
  have vL : v<lhVal a := le_self_add.trans_lt roofL
  have facts (i : Fin n) :
      v<x i ∧ x i<y i ∧ y i<lhVal a ∧ R 2 v (x i) ∧ R 2 v (y i) ∧ R 1 (x i) (y i) := by
    have P : 0<lo i := mul_pos ap (by exact_mod_cast (Nat.succ_pos i.val))
    have L : lo i≤q := (Ordinal.isNormal_mul_right ap).monotone
      (by exact_mod_cast (Nat.succ_le_of_lt i.isLt))
    have Lt : lo i+1≤q+1 := add_le_add_left L 1
    have Y : y i≤roof := (add_le_add_iff_left _).2 ((mul_le_mul_iff_right₀ kp).2 Lt)
    have A : v<x i := lt_add_of_pos_right _ (mul_pos kp P)
    have B : x i<y i := (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono (lt_add_one _))
    have ybar := bar_bounds tip (A.trans B).le Y
    have xbar := bar_bounds ybar A.le B.le
    have vx : R 2 v (x i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai strict.le).2
      ⟨xbar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have vy : R 2 v (y i) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai strict.le).2
      ⟨ybar,dvd_add H.2.1 (dvd_mul_right _ _)⟩
    have R := (native_marked_carry_at_restart hR aA ep strict.le i.val ybar).1
    exact ⟨A,B,Y.trans_lt roofL,vx,vy,R⟩
  have gap (i j : Fin n) (ij : i<j) : y i<x j := by
    have one : (i.val+1:ℕ)≤j.val := Nat.succ_le_of_lt ij
    have l : lo i≤a*(j.val:O) := (Ordinal.isNormal_mul_right ap).monotone (by exact_mod_cast one)
    have s : lo i+1<lo j := by
      change lo i+1<a*((j.val+1:ℕ):O)
      rw [Nat.cast_succ,mul_add_one]
      exact (add_le_add_left l 1).trans_lt ((add_lt_add_iff_left _).2 a1)
    exact (add_lt_add_iff_left _).2 ((Ordinal.isNormal_mul_right kp).strictMono s)
  let Z : Finset O := insert v ((Finset.univ.image x)∪(Finset.univ.image y))
  have vZ : v∈Z := Finset.mem_insert_self _ _
  have xZ (i) : x i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have yZ (i) : y i∈Z := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have zL (w : O) (hw : w∈Z) : w<lhVal a := by
    rcases Finset.mem_insert.1 hw with rfl|hj
    · exact vL
    rcases Finset.mem_union.1 hj with hx|hy
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
      exact (facts i).2.1.trans (facts i).2.2.1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hy
      exact (facts i).2.2.1
  obtain ⟨f,F,fb,_⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 zL
  refine ⟨f v,f ∘ x,f ∘ y,fb _ vZ,?_,?_⟩
  · intro i
    obtain ⟨l,m,_,U,V,W⟩ := facts i
    exact ⟨F.1 _ vZ _ (xZ i) l,F.1 _ (xZ i) _ (yZ i) m,fb _ (yZ i),
      F.2.2 _ vZ _ (xZ i) U,F.2.2 _ vZ _ (yZ i) V,F.2.1 _ (xZ i) _ (yZ i) W⟩
  · intro i j ij
    exact F.1 _ (yZ i) _ (xZ j) (gap i j ij)

set_option pp.fullNames true in
#print axioms strict_finite_overshoot_reflects_fan

def FanHost (R : Rows) (n : ℕ) (b : O) : Prop :=
  ∃ B, IsLeast {B | CarryFan R n B} B ∧ b<A ∧ (ω:O)^b=b ∧
    kappaVal R b<B ∧ B≤lhVal b+1 ∧
    (ω:O)^(b*(n:O))≤muVal R b ∧ muVal R b≤(ω:O)^(b*(n:O)+1)

theorem fanHost_exists {R : Rows} (hR : presents (·≤2) false R) {n : ℕ} (hn : 0<n) :
    ∃ a b, IsLeast {a | TailHost R a} a ∧ b<a ∧ FanHost R n b := by
  obtain ⟨a,b,B,M,H,ba,bA,ep,K,L,lo,_⟩ := least_fan_host_lower hR hn
  refine ⟨a,b,H,ba,B,M,bA,ep,K,L,lo,?_⟩
  by_contra! hi
  exact K.not_ge (M.2 (strict_finite_overshoot_reflects_fan hR bA ep n hi))

private theorem carryFan_trunc {R : Rows} {m n : ℕ} (mn : m≤n) {B : O} :
    CarryFan R n B → CarryFan R m B := by
  rintro ⟨c,x,y,cB,F,G⟩
  exact ⟨c,x ∘ Fin.castLE mn,y ∘ Fin.castLE mn,cB,fun i => F _,
    fun i j ij => G _ _ ij⟩

/-- Increasing the number of disjoint carries strictly raises the
component of the globally least fan. This is an actual native
finite staircase, not just arithmetic targets. -/
theorem fanHost_strict {R : Rows} (hR : presents (·≤2) false R)
    {m n : ℕ} (mn : m<n) {b d : O} (H : FanHost R m b) (J : FanHost R n d) :
    b<d := by
  obtain ⟨B,MB,bA,ep,bB,BL,bLo,bHi⟩ := H
  obtain ⟨D,MD,dA,eq,dD,DL,dLo,dHi⟩ := J
  have BD := MB.2 (carryFan_trunc mn.le MD.1)
  have hb := (admissible_epsilon ep).1
  by_contra! db
  rcases db.lt_or_eq with l|rfl
  · exact bB.not_ge (BD.trans (DL.trans (Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR l bA))))
  · have i : (d*(m:O))+1 < d*(n:O) := by
      have a : (m+1:ℕ)≤n := Nat.succ_le_of_lt mn
      have u : d*((m+1:ℕ):O)≤d*(n:O) :=
        (Ordinal.isNormal_mul_right (zero_lt_one.trans hb)).monotone (by exact_mod_cast a)
      have z : d*(m:O)+1<d*((m+1:ℕ):O) := by
        rw [Nat.cast_succ,mul_add_one]
        exact (add_lt_add_iff_left _).2 hb
      exact z.trans_le u
    have C := (opow_lt_opow_iff_right one_lt_omega0).2 i
    exact C.not_ge (dLo.trans bHi)

set_option pp.fullNames true in
#print axioms fanHost_exists
set_option pp.fullNames true in
#print axioms fanHost_strict


theorem fanHost_unique {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {b d : O} (H : FanHost R n b) (J : FanHost R n d) : b=d := by
  obtain ⟨B,MB,bA,ep,bB,BL,_,_⟩ := H
  obtain ⟨D,MD,dA,eq,dD,DL,_,_⟩ := J
  have BD := (MB.2 MD.1).antisymm (MD.2 MB.1)
  apply le_antisymm
  · by_contra! H
    exact bB.not_ge (BD.le.trans (DL.trans (Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR H bA))))
  · by_contra! H
    exact dD.not_ge (BD.ge.trans (BL.trans (Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR H dA))))

/-- The finite arithmetic μ hypotheses already have a native
two-point alternative at the intrinsically selected hosts.
This theorem does not identify either choice with the Wilken value. -/
theorem fanHost_mu_cases {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {b : O} (F : FanHost R n b) :
    muVal R b=(ω:O)^(b*(n:O)) ∨ muVal R b=(ω:O)^(b*(n:O)+1) := by
  obtain ⟨_,_,bA,ep,_,_,lo,hi⟩ := F
  obtain ⟨e,_,E⟩ := muVal_exists_opow hR bA ep
  rw [E] at lo hi ⊢
  have L := (opow_le_opow_iff_right one_lt_omega0).1 lo
  have H := (opow_le_opow_iff_right one_lt_omega0).1 hi
  rcases L.lt_or_eq with u|u
  · exact Or.inr (congrArg (fun x : O => (ω:O)^x) (H.antisymm (Order.add_one_le_of_lt u)))
  · exact Or.inl (congrArg (fun x : O => (ω:O)^x) u.symm)

theorem native_fan_staircase {R : Rows} (hR : presents (·≤2) false R) :
    ∃ a f, IsLeast {a | TailHost R a} a ∧ StrictMono (f : ℕ → O) ∧
      ∀ n, f n<a ∧ FanHost R (n+1) (f n) := by
  obtain ⟨a,A,_⟩ := carry_fans_below_first_tail_host hR
  have E (n : ℕ) : ∃ b, b<a ∧ FanHost R (n+1) b := by
    obtain ⟨p,b,P,L,F⟩ := fanHost_exists hR (Nat.succ_pos n)
    have eq := (P.2 A.1).antisymm (A.2 P.1)
    exact ⟨b,eq ▸ L,F⟩
  let f (n : ℕ) := (E n).choose
  refine ⟨a,f,A,?_,fun n => (E n).choose_spec⟩
  intro i j ij
  exact fanHost_strict hR (Nat.succ_lt_succ ij) (E i).choose_spec.2 (E j).choose_spec.2

set_option pp.fullNames true in
#print axioms fanHost_unique
set_option pp.fullNames true in
#print axioms fanHost_mu_cases
set_option pp.fullNames true in
#print axioms native_fan_staircase


/-- The intrinsic least-fan component is also the first epsilon
host at which the required native power is admitted. -/
theorem fanHost_first_admitted_power {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 0<n) {b : O} (F : FanHost R n b) :
    IsLeast {a | a<A ∧ (ω:O)^a=a ∧ (ω:O)^(a*(n:O))≤muVal R a} b := by
  obtain ⟨B,M,bA,ep,K,_,lo,_⟩ := F
  refine ⟨⟨bA,ep,lo⟩,?_⟩
  intro a ha
  obtain ⟨aA,ep,U⟩ := ha
  by_contra! ab
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  obtain ⟨ξ,hξ,x,y,P,Q⟩ := (native_finite_disjoint_carry_gate hR aA ep hn).1 U
  let v := nuVal R a ξ
  let X i := cutGrid R a ξ (x i)
  let Y i := cutGrid R a ξ (y i)
  have V := (nuVal_mem_nuSet hR a1 aA ai hξ).1
  have T (i : Fin n) : Y i≤lhVal a :=
    ((isLhK_two_lh2_of_mem_compI hR aA V).2 _ (P i).2.2.2.1).trans
      (nuVal_le_lh2_le_lhVal hR a1 aA ai hξ).2.1
  have C : CarryFan R n (lhVal a+1) := by
    refine ⟨v,X,Y,V.2.trans_lt (lt_add_one _),?_,?_⟩
    · intro i
      obtain ⟨ip,ij,U,W,Z⟩ := P i
      exact ⟨lt_add_of_pos_right _ (mul_pos kp ip),
        (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ kp).2 ij),
        (T i).trans_lt (lt_add_one _),U,W,Z⟩
    · intro i j ij
      exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ kp).2 (Q i j ij))
  exact K.not_ge ((M.2 C).trans (Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR ab bA)))

set_option pp.fullNames true in
#print axioms fanHost_first_admitted_power



theorem first_fan_host_le_gamma0 {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (F : FanHost R 1 b) : b≤Γ₀ := by
  have H := fanHost_first_admitted_power hR (by decide) F
  have gA := RnGammaZero.gamma0_lt_canonicalAnswer
  have ep := RnGammaZero.omega0_opow_gamma0
  have G := DotWilkenBridgeGammaTracking.gamma_mu_exact hR
  change muVal R (Γ₀:O)=(Γ₀:O)*ω at G
  exact H.2 ⟨gA,ep,by
    rw [Nat.cast_one,mul_one,ep,G]
    simpa only [mul_one] using
      (mul_le_mul_iff_right₀ (zero_lt_one.trans (admissible_epsilon ep).1)).2 one_lt_omega0.le⟩

theorem gamma0_lt_every_multi_fan_host {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (hn : 2≤n) {b : O} (F : FanHost R n b) : Γ₀<b := by
  obtain ⟨B,M,bA,ep,K,L,lo,hi⟩ := F
  have b1 := (admissible_epsilon ep).1
  have bp := zero_lt_one.trans b1
  have two : (2:O)≤(n:O) := by exact_mod_cast hn
  have t : b+1<b*(n:O) := by
    have S : b+1<b*(2:O) := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left b).2 b1
    exact S.trans_le ((mul_le_mul_iff_right₀ bp).2 two)
  have lt : b*ω<(ω:O)^(b*(n:O)) := by
    rw [←show (ω:O)^(b+1)=b*ω from by rw [opow_add_one,ep]]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 t
  by_contra! E
  rcases E.lt_or_eq with E|E
  · have no := no_self_exceeding_below_gamma0 hR b E ep
    have B : b≤b*ω := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ bp).2 one_lt_omega0.le
    exact (B.trans_lt lt).not_ge (lo.trans no)
  · have G := DotWilkenBridgeGammaTracking.gamma_mu_exact hR
    change muVal R (Γ₀:O)=(Γ₀:O)*ω at G
    exact (lt.trans_le lo).not_ge (E.symm ▸ G.le)

set_option pp.fullNames true in
#print axioms first_fan_host_le_gamma0
set_option pp.fullNames true in
#print axioms gamma0_lt_every_multi_fan_host

end LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
