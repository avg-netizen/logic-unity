import LogicUnity.CrossRepo.DotWilkenHeightTerminalRhoBridge
import LogicUnity.CrossRepo.DotWilkenHeightGammaNativeMu

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open RnCanonicalValueLimit RnGammaZero RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open RnKappaIndex (laws root Min1)
open RnSerialCalibration (rows2_rows1 rows_le)
open Alexander313.Carlson (coreBound)

def Fork02 (R : Rows) (c b d : O) : Prop :=
  c<b ∧ b<d ∧ R 2 c b ∧ R 1 b d ∧ R 2 c d

def FirstFork02 (R : Rows) (d : O) : Prop :=
  ∃ c b, Fork02 R c b d ∧ ∀ x y z, Fork02 R x y z → d≤z

theorem firstFork_component {R : Rows} (hR : presents (·≤2) false R)
    {c b d α : O} (f : Fork02 R c b d)
    (H : ∀ x y z, Fork02 R x y z → d≤z)
    (aa : α<A) (K : kappaVal R α≤c) (L : d≤lhVal α) :
    (ω:O)^α=α := by
  have kc : kappaVal R α<c := K.lt_of_ne (fun e =>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (e ▸ (kappaVal_spec hR aa).1) f.1 f.2.2.1)
  have ap : 0<α := by
    by_contra! e
    have z := nonpos_iff_eq_zero.1 e
    simp only [z,lhVal_zero] at L
    exact (f.1.trans f.2.1).not_ge (L.trans zero_le)
  obtain ⟨γ,β,E,pow⟩ := exists_add_opow_last α ap
  by_contra! he
  have B : β<α := by
    have w := (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans pow
    refine w.lt_of_ne (fun n => he ?_)
    rw [←n]
    exact (pow.trans_eq n.symm).antisymm (Ordinal.right_le_opow β Ordinal.one_lt_omega0)
  have wall : lhVal α=kappaVal R α+lhVal β := by
    rw [E]; exact lhVal_add_opow hR (E ▸ aa)
  let k := kappaVal R α
  let x := c-k
  let y := b-k
  let z := d-k
  have ex : k+x=c := Ordinal.add_sub_cancel_of_le kc.le
  have ey : k+y=b := Ordinal.add_sub_cancel_of_le (kc.trans f.1).le
  have ez : k+z=d := Ordinal.add_sub_cancel_of_le (kc.trans (f.1.trans f.2.1)).le
  have xp : 0<x := by
    apply pos_iff_ne_zero.2
    intro h; exact kc.ne (by simpa only [h,add_zero] using ex)
  have xy : x<y := (add_lt_add_iff_left k).1 (ex.trans_lt (f.1.trans_eq ey.symm))
  have yz : y<z := (add_lt_add_iff_left k).1 (ey.trans_lt (f.2.1.trans_eq ez.symm))
  have zB : z≤lhVal β := (add_le_add_iff_left k).1 (ez.trans_le (L.trans_eq wall))
  have cmp (u v : O) (up : 0<u) (uv : u≤v) :=
    min1_shift_iff hR (kappaVal_spec hR aa).1 up uv
  have Rxy := (cmp x y xp xy.le).2
  have Ryz := (cmp y z (xp.trans xy) yz.le).1
  have Rxz := (cmp x z xp (xy.trans yz).le).2
  rw [ex,ey] at Rxy
  rw [ey,ez] at Ryz
  rw [ex,ez] at Rxz
  exact (kc.trans (f.1.trans f.2.1)).not_ge
    ((H x y z ⟨xy,yz,Rxy.1 f.2.2.1,Ryz.1 f.2.2.2.1,Rxz.1 f.2.2.2.2⟩).trans
      (zB.trans (lhVal_lt_kappaVal_of_lt hR B aa).le))

private theorem eps_fork_grid {R : Rows} (hR : presents (·≤2) false R)
    {c b d α : O} (f : Fork02 R c b d)
    (H : ∀ x y z, Fork02 R x y z → d≤z)
    (aa : α<A) (ep : (ω:O)^α=α) (K : kappaVal R α≤c) :
    kappaVal R α ∣ c ∧ kappaVal R α ∣ b ∧ kappaVal R α ∣ d := by
  let k := kappaVal R α
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  suffices cd : k∣c from ⟨cd,dvd_of_rowTwo_dvd hR a1 aa ai cd f.2.2.1,
    dvd_of_rowTwo_dvd hR a1 aa ai cd f.2.2.2.2⟩
  by_contra nc
  let u := k*(c/k)
  have uv : u<c := (Ordinal.mul_div_le c k).lt_of_ne (fun e=>nc ⟨c/k,e.symm⟩)
  have upper : d<u+k := by
    by_contra! le
    have mid : c≤u+k := by
      rw [←Ordinal.div_add_mod c k]
      exact (add_le_add_iff_left _).2 (Ordinal.mod_lt c kp.ne').le
    have r := (laws hR).between (rows2_rows1 hR f.2.2.2.2) mid le
    have kd : k∣u+k := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    exact nc (dvd_of_rowOne_dvd hR a1 aa ai kd r)
  let x := c-u
  let y := b-u
  let z := d-u
  have ex : u+x=c := Ordinal.add_sub_cancel_of_le uv.le
  have ey : u+y=b := Ordinal.add_sub_cancel_of_le (uv.trans f.1).le
  have ez : u+z=d := Ordinal.add_sub_cancel_of_le (uv.trans (f.1.trans f.2.1)).le
  have xp : 0<x := by
    apply pos_iff_ne_zero.2
    intro h; exact uv.ne (by simpa only [h,add_zero] using ex)
  have xy : x<y := (add_lt_add_iff_left u).1 (ex.trans_lt (f.1.trans_eq ey.symm))
  have yz : y<z := (add_lt_add_iff_left u).1 (ey.trans_lt (f.2.1.trans_eq ez.symm))
  have zk : z<k := (add_lt_add_iff_left u).1 (ez.trans_lt upper)
  have cmp := smallInterval_recurrence hR a1 aa ai (c/k)
  have Rxy := (cmp x y xp xy.le (yz.trans zk).le).2
  have Ryz := (cmp y z (xp.trans xy) yz.le zk.le).1
  have Rxz := (cmp x z xp (xy.trans yz).le zk.le).2
  change (R 2 (u+x) (u+y) ↔ R 2 x y) at Rxy
  change (R 1 (u+y) (u+z) ↔ R 1 y z) at Ryz
  change (R 2 (u+x) (u+z) ↔ R 2 x z) at Rxz
  rw [ex,ey] at Rxy
  rw [ey,ez] at Ryz
  rw [ex,ez] at Rxz
  exact (zk.trans_le (K.trans (f.1.trans f.2.1).le)).not_ge
    (H x y z ⟨xy,yz,Rxy.1 f.2.2.1,Ryz.1 f.2.2.2.1,Rxz.1 f.2.2.2.2⟩)


theorem native_grid_fork_trailing_exp_gt_base {R : Rows} (hR : presents (·≤2) false R)
    {c b d α ξ : O} (f : Fork02 R c b d)
    (aa : α<A) (ep : (ω:O)^α=α) (dom : ξ≤muVal R α)
    (M : d∈blockJBar R α ξ) (bD : kappaVal R α ∣ b) (dD : kappaVal R α ∣ d) :
    α<Wilken2021.logend ξ ∧ nuVal R α ξ+kappaVal R α*(α+1)≤d := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  let v := nuVal R α ξ
  let k := kappaVal R α
  have C : v≤c := le_of_not_gt (fun h=>native_no_external_second_bar hR aa ep dom h M f.2.2.2.2)
  have V := (nuVal_mem_nuSet hR a1 aa ai dom).2.1
  have bB : b∈blockJBar R α ξ := bar_down M (C.trans f.1.le) f.2.1.le
  have v2 := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai dom).1
    ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai dom).2 ⟨M,dD⟩)
  obtain ⟨i,ei⟩ := on_grid kp V bD (C.trans f.1.le)
  obtain ⟨j,ej⟩ := on_grid kp V dD (bar_left M)
  change b=v+k*i at ei
  change d=v+k*j at ej
  have ip : 0 < i := by
    by_contra! h
    have iz := nonpos_iff_eq_zero.1 h
    rw [iz,mul_zero,add_zero] at ei
    exact (C.trans_lt f.1).ne ei.symm
  have ij : i < j := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (ei.symm.trans_lt (f.2.1.trans_eq ej)))
  have lift (l : O) : liftChart R α v (α*l)=v+k*l := by
    rw [←add_zero (α*l),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have Li : liftChart R α v (α*i)=b := (lift i).trans ei.symm
  have Lj : liftChart R α v (α*j)=d := (lift j).trans ej.symm
  have DL : liftChart R α (nuVal R α ξ) (α*j)∈blockJBar R α ξ := Lj.symm ▸ M
  have eq := (chart_order_reduction_bar hR aa ep dom (mul_pos ap ip) DL
    (bar_inside_core hR aa ep dom DL)).1
  have r : rel1 α (α*i) (α*j) :=
    eq.2 (by change R 1 (liftChart R α v (α*i)) (liftChart R α v (α*j)); rw [Li,Lj]; exact f.2.2.2.1)
  have ja : α < j := by
    by_contra! h
    exact low_grid_is_minimum ep h _ ((mul_lt_mul_iff_right₀ ap).2 ij) r
  have D : v+k*(α+1)≤d := by
    rw [ej]
    exact (add_le_add_iff_left v).2 ((mul_le_mul_iff_right₀ kp).2 (Order.add_one_le_of_lt ja))
  refine ⟨?_,D⟩
  by_contra! low
  have last : lh2 R v=v+k*Wilken2021.logend ξ := by
    rcases dom.lt_or_eq with nt|eq
    · exact native_lh2_at_low_trailing_exponent hR aa ep nt low
    · obtain ⟨η,_,E⟩ := muVal_exists_opow hR aa ep
      have F : ξ=(ω:O)^η := eq.trans E
      have X : Wilken2021.logend ξ=η := by
        rw [F]
        have p := Ordinal.opow_pos η Ordinal.omega0_pos
        apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective
        change (ω:O)^Wilken2021.logend ((ω:O)^η)=(ω:O)^η
        rw [Wilken2021.opow_logend p.ne']
        exact Wilken2021.tEnd_of_principal (isPrincipal_add_omega0_opow η) p.ne'
      have eα : η<α := by
        refine (X ▸ low).lt_of_ne fun h=>epsilon_mu_ne_base hR aa ep (E.trans ?_)
        rw [h,ep]
      change lh2 R (nuVal R α ξ)=nuVal R α ξ+k*Wilken2021.logend ξ
      rw [X,F]
      exact native_lh2_terminal_low hR aa ep eα E.symm
  have jle : j ≤ Wilken2021.logend ξ := (mul_le_mul_iff_right₀ kp).1
    ((add_le_add_iff_left v).1 (ej.symm.trans_le (v2.1.2.trans_eq last)))
  exact ja.not_ge (jle.trans low)


theorem g0Value_le_of_fork {R : Rows} (hR : presents (·≤2) false R)
    {c b d : O} (f : Fork02 R c b d) : RnGammaZero.g0Value≤d := by
  classical
 
  have T : valueIs R 2 g0Code g0Value := g0Value_spec hR
 
  let F : Fin (size g0Code) → O := fun i => if i.val=0 then c else if i.val=1 then b else d
 
  have strict : StrictMono F := by
    intro i j ij
    have I : i.val<3 := i.isLt.trans_le g0Code_size.le
    have J : j.val<3 := j.isLt.trans_le g0Code_size.le
    have ij : i.val<j.val := ij
    dsimp only [F]
    split_ifs <;> first | exact f.1 | exact f.2.1 | exact f.1.trans f.2.1 | omega
 
  have cv : covers R 2 g0Code F := by
    refine ⟨strict,?_⟩
    intro k hk i j e
    have I : i.val<3 := i.isLt.trans_le g0Code_size.le
    have J : j.val<3 := j.isLt.trans_le g0Code_size.le
    have C := rows2_rows1 hR f.2.2.1
    have D := rows2_rows1 hR f.2.2.2.2
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact (hR.1 _ _).2 (strict.monotone (show i.val≤j.val from e))
    · have ij := (g0Code_first I J).1 e
      rcases ij.lt_or_eq with lt|eq
      · dsimp only [F]
        split_ifs <;> first | exact C | exact D | exact f.2.2.2.1 | omega
      · have q : i=j := Fin.ext eq
        subst j
        exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    · rcases (g0Code_second I J).1 e with eq|⟨e0,e1|e2⟩
      · have q : i=j := Fin.ext eq
        subst j
        exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
      · simpa only [F,e0,e1,if_true,if_false,zero_ne_one,one_ne_zero] using f.2.2.1
      · simpa [F,e0,e2] using f.2.2.2.2
  have maxd : IsGreatest (Set.range F) d := by
    refine ⟨⟨⟨2,by rw [RnGammaZero.g0Code_size]; decide⟩,by simp [F]⟩,?_⟩
    rintro y ⟨i,rfl⟩
    dsimp only [F]
    split_ifs <;> first | exact f.1.le.trans f.2.1.le | exact f.2.1.le | exact le_rfl
  exact T.2 ⟨F,cv,maxd⟩

theorem canonical_fork_self_exceeds {R : Rows} (hR : presents (·≤2) false R) :
    let α := valueIndex RnGammaZero.g0Canon
    (ω:O)^α=α ∧ α<muVal R α ∧
      (∀ β<α, (ω:O)^β=β → muVal R β≤β) ∧
        RnGammaZero.g0Value = α*α*(ω+1)+α := by
  let α := valueIndex RnGammaZero.g0Canon
  have aa : α<A := valueIndex_lt_answer _
  have wall : lhVal α=RnGammaZero.g0Value := lhVal_valueIndex _
  obtain ⟨c,b,d,cb,bd,dle,r,s,t⟩ := RnGammaZero.exists_g0_of_g0Value hR
  have f : Fork02 R c b d := ⟨cb,bd,r,s,t⟩
  have E : d=RnGammaZero.g0Value := dle.antisymm (g0Value_le_of_fork hR f)
  have L : d≤lhVal α := (E.trans wall.symm).le
  have K : kappaVal R α≤c := by
    rw [kappaVal_eq_root_lhVal R aa,wall,←E]
    exact RnKappaIndex.root_le_of (rows2_rows1 hR t)
  have H (x y z : O) (g : Fork02 R x y z) : d≤z := E.trans_le (g0Value_le_of_fork hR g)
  have ep := firstFork_component hR f H aa K L
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  obtain ⟨ξ,dom,J⟩ := (mem_compI_iff_exists_blockJBar hR a1 aa ai).1
    ⟨K.trans (cb.trans bd).le,L⟩
  have ⟨_,B,D⟩ := eps_fork_grid hR f H aa ep K
  obtain ⟨high,nd⟩ := native_grid_fork_trailing_exp_gt_base hR f aa ep dom J B D
  have hpow : (ω:O)^(α+1)≤ξ := by
    have p : ξ≠0 := by
      intro h
      have logzero : Wilken2021.logend (0:O)=0 := by simp [Wilken2021.logend]
      rw [h,logzero] at high
      exact not_lt_zero high
    have W := Wilken2021.opow_logend p
    have le := Wilken2021.tEnd_le p
    change (Wilken2021.lastSplit ξ).2≤ξ at le
    rw [←W] at le
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
      (Order.add_one_le_of_lt high)).trans le
  have pE : (ω:O)^(α+1)=α*ω := by rw [Ordinal.opow_add_one,ep]
  rw [pE] at hpow
  have nt : α<muVal R α := by
    refine lt_of_lt_of_le ?_ (hpow.trans dom)
    have ap := zero_lt_one.trans a1
    nth_rw 1 [←mul_one α]
    exact (mul_lt_mul_iff_right₀ ap).2 one_lt_omega0
  have early (β : O) (B : β<α) (F : (ω:O)^β=β) : muVal R β≤β := by
    by_contra! excess
    have B' := B.trans aa
    have ⟨v,w,L,R1,R2⟩ := native_G0_at_self_exceeding_base hR B' F excess
    -- The construction puts the canonical fork top at a row-two target in one ν block.
    let k := kappaVal R β
    let v0 := (k*β)*ω
    let w0 := v0+k*β
    let d0 := v0+k*(β+1)
    have f0 : Fork02 R v0 w0 d0 := ⟨v,w,L,R1,R2⟩
    have top := mu_self_exceeds_to_mul_omega hR B' F excess
    obtain ⟨b1,bi⟩ := admissible_epsilon F
    have rr : R 2 (nuVal R β (β*ω)) d0 := by
      rw [nuVal_at_self_exceeding_mul_omega hR B' F excess]
      exact R2
    have cap := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 B' bi top).1 rr).1
    have d0L := ((mem_compI_iff_exists_blockJBar hR b1 B' bi).2
      ⟨β*ω,top,blockJ_subset_blockJBar hR b1 B' bi top cap⟩).2
    exact (K.trans (cb.trans bd).le).not_gt
      ((H _ _ _ f0).trans_lt (d0L.trans_lt (lhVal_lt_kappaVal_of_lt hR B aa)))
  have kap := first_self_exceeding_kappa_fixed hR aa ep early
  have nv := (nuVal_le_nuVal_iff hR a1 aa ai (hpow.trans dom) dom).2 hpow
  rw [nuVal_at_self_exceeding_mul_omega hR aa ep nt,kap] at nv
  have lower : α*α*(ω+1)+α≤d := by
    rw [kap] at nd
    simpa only [mul_add_one,add_assoc] using (add_le_add_left nv (α*(α+1))).trans nd
  obtain ⟨ab,bd',r',s',t'⟩ := first_self_exceeding_G0_diagram hR aa ep nt early
  exact ⟨ep,nt,early, E.symm.trans (lower.antisymm' (H _ _ _ ⟨ab,bd',r',s',t'⟩))⟩

#print axioms firstFork_component
#print axioms native_grid_fork_trailing_exp_gt_base
#print axioms g0Value_le_of_fork
#print axioms canonical_fork_self_exceeds
end LogicUnity.CrossRepo.DotWilkenHeight
