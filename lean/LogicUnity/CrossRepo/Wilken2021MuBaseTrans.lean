import LogicUnity.CrossRepo.Wilken2021MuBaseComm
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A B G : ℕ → Ordinal.{0}} {x y z w : Ordinal.{0}} {n m : ℕ}

private theorem tailTest {t : Ordinal.{0}} (l : t < x) :
    EpsTail x y ↔ EpsTail t y ∧ x + ω ≤ y := by
  constructor
  · rintro ⟨δ,k,e,h,rfl⟩
    have r : ω < δ := by
      have a := omega0_le_of_opow_self e
      exact a.lt_of_ne (fun q => by
        have b := (opow_lt_opow_iff_right one_lt_omega0).mpr (one_lt_of_eps e)
        rw [opow_one,e] at b
        exact b.ne q)
    exact ⟨⟨δ,k,e,l.trans h,rfl⟩,((principal_of_eps e) h r).le.trans le_self_add⟩
  · rintro ⟨⟨δ,k,e,_,rfl⟩,u⟩
    refine ⟨δ,k,e,lt_of_not_ge (fun v => ?_),rfl⟩
    exact (not_lt_of_ge u) ((add_le_add_left v _).trans_lt (add_lt_add_right (natCast_lt_omega0 k) _))

private theorem omegaBelow (e : ω ^ x = x) : ω < x := by
  simpa only [opow_one,e] using (opow_lt_opow_iff_right one_lt_omega0).mpr (one_lt_of_eps e)

private theorem expo (L : Ladder Ω) (K : Ladder G) (a : ω ^ Ω 0 = Ω 0) (b : ω ^ G 0 = G 0)
    (h : BT Ω G n x y) (l : Ω 0 < x) (ex : ω ^ x = x) (ey : ω ^ y = y)
    (c : BT Ω G m z w) (u : z < Ω 1) : ∃ k, BT Ω G k (expoT x z) (expoT y w) := by
  obtain ⟨_,p⟩ := BT.add_dom L K _ h (.par (omegaBelow a) (omegaBelow b))
  have r := (BT.lt_iff L K (BT.Omega0 L K) h).mp l
  have q : EpsTail x z ↔ EpsTail y w := by
    rw [tailTest l, tailTest r,BT.epsTail_iff L K (one_lt_of_eps a) (one_lt_of_eps b) c u,BT.le_iff L K p c]
  unfold expoT
  rw [ex,ey,q]
  split
  · exact BT.add_dom L K _ c (.one (one_lt_of_eps a) (one_lt_of_eps b))
  exact BT.add_dom L K _ h c

private theorem small (L : Ladder Ω) (t : IsTheta0 Ω x) : x < oneInf Ω :=
  (TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1

private structure Frame (Ω A : ℕ → Ordinal.{0}) : Prop where
  L : Ladder Ω
  M : Ladder A
  s : ∀ i, A (i+1) = Ω (i+1)
  a : ω ^ Ω 0 = Ω 0
  t : IsTheta0 Ω (A 0)
  d : argD Ω (A 0) ≠ 0

private theorem Frame.eps (F : Frame Ω A) : ω ^ A 0 = A 0 ∧ Ω 0 < A 0 :=
  eps_of_argD_ne_zero F.L F.t F.d

private theorem Frame.dom (F : Frame Ω A) {i : ℕ} (u : x < thetaLimSup A (i+1))
    (h : TLim A 0 x) (v : starLim A 0 x < alphaPlus Ω (A 0)) : x < thetaLimSup Ω (i+1) := by
  have g := (TRestr_trans F.L F.M F.s F.t F.d x).mpr ⟨h,v⟩
  exact (lt_thetaLimSup_iff_TLim F.L).mpr ⟨TLim_mono F.L g.1 _ (Nat.zero_le _),
    (u.trans (thetaLimSup_lt F.M _)).trans_eq (F.s _)⟩

private theorem Frame.offset (F : Frame Ω A) (u : x < thetaLimSup A 1)
    (v : thetaLim A 0 x < alphaPlus Ω (A 0)) (l : A 1 ≤ x) :
    ∃ c, (c = 0 ∨ c = A 0) ∧ (c = A 0 ↔ thetaLim Ω 0 (lvl A 0 x) < A 0) ∧
      arg0 Ω (thetaLim A 0 x) = lvl A 0 x + (c + x % A 1) := by
  have lo := ((thetaLim_epsilon_iff F.M u).mpr l).2
  have p := thetaLim_principal F.M 0 x
  obtain ⟨b,g⟩ := theta_trans F.L F.M F.s F.t F.d lo v p
  have e := argD_trans F.L F.M F.s b g (F.eps.2.trans lo) lo
  have f : argD A (thetaLim A 0 x) = lvl A 0 x := by unfold argD; rw [arg0_thetaLim F.M u]
  have dn : argD Ω (thetaLim A 0 x) ≠ 0 := by
    rw [e,f]
    intro q
    have h := lvl_add_mod (Ω := A) 0 x
    rw [q,zero_add] at h
    exact l.not_gt (h ▸ mod_lt x (F.M.pos 1).ne')
  obtain ⟨c,r,s,h,k⟩ := tail_trans F.L F.M F.s F.t F.d lo v p dn
  refine ⟨c,r,?_,?_⟩
  · rw [← f,← e]
    constructor
    · intro q
      simpa using s 0 (q.symm ▸ F.M.pos 0)
    · intro low
      rcases r with r|r
      · have j := k 0 bot_le
        rw [r,zero_add,add_zero,add_zero] at j
        exact (low.not_ge (j.symm ▸ Omega_le_thetaLim F.M 0 _)).elim
      exact r
  rw [← argD_add_argE,h,e,f]
  unfold argE
  rw [arg0_thetaLim F.M u]

private theorem node (F : Frame Ω A) (H : Frame G B) (h : BT Ω G n (A 0) (B 0))
    {i : ℕ} (u : x < thetaLimSup A (i+1)) (r : y < thetaLimSup B (i+1))
    (v : starLim A 0 (thetaLim A i x) < alphaPlus Ω (A 0))
    (w : starLim B 0 (thetaLim B i y) < alphaPlus G (B 0)) (c : BT Ω G m x y)
    (p : TLim A 0 x) : ∃ k, BT Ω G k (thetaLim A i x) (thetaLim B i y) := by
  have U := F.dom u p ((IT.starApp F.M u p).trans_lt v)
  cases i with
  | succ j =>
    rw [mu_upper_theta F.L F.M F.s (Nat.succ_pos j),mu_upper_theta H.L H.M H.s (Nat.succ_pos j)]
    exact ⟨_,.theta U c⟩
  | zero =>
    rw [starLim_thetaLim F.M u] at v
    rw [starLim_thetaLim H.M r] at w
    have e : x < A 1 ↔ y < B 1 := by rw [F.s 0,H.s 0]; exact (BT.facts F.L H.L c).2.2.1 1
    rcases lt_or_ge x (A 1) with l|l
    · have a := (thetaLim_lt F.M u).trans_eq (F.s 0)
      rw [thetaLim_zero_eq_opow F.M _ l,log_Omega0_eps F.eps.1] at a ⊢
      rw [thetaLim_zero_eq_opow H.M _ (e.mp l),log_Omega0_eps H.eps.1]
      obtain ⟨_,j⟩ := expo F.L H.L F.a H.a h F.eps.2 F.eps.1 H.eps.1 c (l.trans_eq (F.s 0))
      exact BT.powerAll F.L H.L F.a H.a j a
    have l' := le_of_not_gt (mt e.mpr l.not_gt)
    obtain ⟨a,ha,ia,ea⟩ := F.offset u v l
    obtain ⟨b,hb,ib,eb⟩ := H.offset r w l'
    obtain ⟨⟨_,j⟩,⟨_,k⟩⟩ := BT.split_comm F.L H.L c
    have J : ∃ m, BT Ω G m (lvl A 0 x) (lvl B 0 y) := by
      unfold lvl at *
      rw [F.s,H.s]; exact ⟨_,j⟩
    obtain ⟨_,J⟩ := J
    have d : lvl A 0 x < thetaLimSup Ω 1 := (mul_div_le _ _).trans_lt U
    have test := BT.lt_iff F.L H.L (.theta d J) h
    have ab : ∃ k, BT Ω G k a b := by
      have eq := ia.trans (test.trans ib.symm)
      rcases ha with ha|ha
      · have f : b = 0 := hb.resolve_right (fun g => (F.M.pos 0).ne' ((eq.mpr g).symm.trans ha))
        rw [ha,f]; exact ⟨_,BT.zero F.L H.L⟩
      rw [eq.mp ha,ha]; exact ⟨_,h⟩
    obtain ⟨_,ab⟩ := ab
    rw [F.s 0] at ea
    rw [H.s 0] at eb
    obtain ⟨_,s⟩ := BT.add_dom F.L H.L _ ab k
    obtain ⟨_,q⟩ := BT.add_dom F.L H.L _ J s
    have tx := (theta_trans F.L F.M F.s F.t F.d ((thetaLim_epsilon_iff F.M u).mpr l).2 v (thetaLim_principal F.M _ _)).1
    have ty := (theta_trans H.L H.M H.s H.t H.d ((thetaLim_epsilon_iff H.M r).mpr l').2 w (thetaLim_principal H.M _ _)).1
    rw [← ea,← eb] at q
    have t := BT.theta (IsTheta0.spec F.L tx).1 q
    rw [(IsTheta0.spec F.L tx).2.2,(IsTheta0.spec H.L ty).2.2] at t
    exact ⟨_,t⟩

private theorem square (F : Frame Ω A) (H : Frame G B) (h : BT Ω G n (A 0) (B 0))
    {j : ℕ} (t : IT Ω A j x z) (b : BT Ω G m x y) : ∃ k w, IT G B k y w := by
  induction t generalizing m y with
  | par l => exact ⟨_,_,.par ((BT.lt_iff F.L H.L b h).mp l)⟩
  | add _ p q d a _ _ _ ih ig =>
    obtain ⟨_,_,_,_,i,j,rfl,_⟩ := BT.inv_split F.L b ⟨rfl,p,q,d⟩ a
    obtain ⟨_,_,s⟩ := ih i
    obtain ⟨_,_,r⟩ := ig j
    obtain ⟨_,e⟩ := IT.add_dom H.L H.M (small H.L H.t) _ s r
    exact ⟨_,_,e⟩
  | theta d _ ih =>
    obtain ⟨_,_,i,rfl⟩ := BT.inv_theta F.L b d
    obtain ⟨_,_,s⟩ := ih i
    exact ⟨_,_,.theta (BT.dom F.L H.L i d) s⟩

private theorem transfer (F : Frame Ω A) (H : Frame G B) (h : BT Ω G n (A 0) (B 0))
    {j k : ℕ} (t : IT Ω A j x z) (b : BT Ω G m x y) (s : IT G B k y w)
    (v : starLim A 0 z < alphaPlus Ω (A 0)) (u : starLim B 0 w < alphaPlus G (B 0)) :
    ∃ i, BT Ω G i z w := by
  have l := small F.L F.t
  have r := small H.L H.t
  induction t generalizing m k y w with
  | par p =>
    have e := IT.unique H.L H.M r s (.par ((BT.lt_iff F.L H.L b h).mp p))
    rw [e]; exact ⟨_,b⟩
  | @add i j a p a' p' _ hp hn hd ha t1 t2 e ih ig =>
    obtain ⟨_,_,_,_,i,j,rfl,d⟩ := BT.inv_split F.L b ⟨rfl,hp,hn,hd⟩ ha
    have pp := (BT.facts F.L H.L j).2.2.2.2.2.mp hp
    have pn := (BT.facts F.L H.L j).2.2.2.2.1.not.mp hn
    obtain ⟨_,_,_,_,q,g,rfl,f⟩ := IT.inv_split H.L s ⟨rfl,pp,pn,d⟩ ((BT.facts F.L H.L i).2.2.2.2.1.not.mp ha)
    have V := TLim_mono F.M (TLim.add (IT.facts F.L F.M l t1).2.1 (IT.facts F.L F.M l t2).2.1) 1 (by decide)
    have U := TLim_mono H.M (TLim.add (IT.facts H.L H.M r q).2.1 (IT.facts H.L H.M r g).2.1) 1 (by decide)
    have P := (IT.facts F.L F.M l t2).2.2.2.2.2
    have Q := (IT.facts H.L H.M r g).2.2.2.2.2
    obtain ⟨_,c⟩ := ih i q ((starLim_le_of_summands F.M V (fun _ he => summand_add_of_dvd (P.2.mp hp) (P.1.not.mp hn) e he)).trans_lt v)
      ((starLim_le_of_summands H.M U (fun _ he => summand_add_of_dvd (Q.2.mp pp) (Q.1.not.mp pn) f he)).trans_lt u)
    obtain ⟨_,o⟩ := ig j g ((starLim_le_of_summands F.M V (fun _ he => summand_add_right he)).trans_lt v)
      ((starLim_le_of_summands H.M U (fun _ he => summand_add_right he)).trans_lt u)
    exact BT.add_dom F.L H.L _ c o
  | theta d t ih =>
    obtain ⟨_,_,i,rfl⟩ := BT.inv_theta F.L b d
    have D := BT.dom F.L H.L i d
    obtain ⟨_,_,j,rfl⟩ := IT.inv_theta H.L r s D
    have p := IT.dom F.L F.M l t d
    have q := IT.dom H.L H.M r j D
    have P := (IT.facts F.L F.M l t).2.1
    have Q := (IT.facts H.L H.M r j).2.1
    obtain ⟨_,c⟩ := ih i j ((IT.starApp F.M p P).trans_lt v) ((IT.starApp H.M q Q).trans_lt u)
    exact node F H h p q v u c P

private theorem Frame.arg (F : Frame Ω A) :
    starLim A 0 (iotaT Ω A (argD Ω (A 0))) < alphaPlus Ω (A 0) := by
  have l := (iotaT_argD_bounds F.L F.M rfl F.t F.eps.2 F.d).2
  exact (starLim_le_self F.M (.lowΩ l) l).trans_lt (iotaT_argD_lt_alphaPlus F.L F.M rfl F.t F.d)

private theorem mkFrames (L : Ladder Ω) (K : Ladder G) (a : ω ^ Ω 0 = Ω 0) (b : ω ^ G 0 = G 0)
    (h : BT Ω G n x y) (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0) :
    ∃ A B, Frame Ω A ∧ Frame G B ∧ A 0 = x ∧ B 0 = y := by
  have g := BT.isTheta0 L K h t
  obtain ⟨_,j⟩ := BT.argD_comm L K h t
  have f := (BT.facts L K j).2.2.2.2.1.not.mp d
  obtain ⟨A,M,rfl,s⟩ := IsTheta0.aligned L t
  obtain ⟨B,N,rfl,r⟩ := IsTheta0.aligned K g
  exact ⟨A,B,⟨L,M,s,a,t,d⟩,⟨K,N,r,b,g,f⟩,rfl,rfl⟩

theorem BT.iotaArg (L : Ladder Ω) (K : Ladder G) (a : ω ^ Ω 0 = Ω 0) (b : ω ^ G 0 = G 0)
    (h : BT Ω G n x y) (t : IsTheta0 Ω x) (d : argD Ω x ≠ 0)
    (M : Ladder A) (e : A 0 = x) (N : Ladder B) (f : B 0 = y) :
    ∃ k, BT Ω G k (iotaT Ω A (argD Ω x)) (iotaT G B (argD G y)) := by
  obtain ⟨P,Q,F,H,rfl,rfl⟩ := mkFrames L K a b h t d
  rw [← IT.moveArg L F.M M e.symm F.t F.d,← IT.moveArg K H.M N f.symm H.t H.d]
  obtain ⟨_,j⟩ := BT.argD_comm L K h t
  obtain ⟨_,i⟩ := IT.argWitness L F.M F.t
  obtain ⟨_,q⟩ := IT.argWitness K H.M H.t
  exact transfer F H h i j q F.arg H.arg

theorem lemma_2_48e (L : Ladder Ω) (K : Ladder G) (a : ω ^ Ω 0 = Ω 0) (b : ω ^ G 0 = G 0)
    (h : BT Ω G n x y) (t : IsTheta0 Ω x)
    (M : Ladder A) (e : A 0 = x) (N : Ladder B) (f : B 0 = y) :
    ∃ k, BT Ω G k (lambdaOp Ω A x) (lambdaOp G B y) := by
  by_cases d : argD Ω x = 0
  · exact (lambdaOp_base_comm L K a b h t d).2.2
  obtain ⟨_,j⟩ := BT.argD_comm L K h t
  have r := (BT.facts L K j).2.2.2.2.1.not.mp d
  rw [lambdaOp_of_eps d,lambdaOp_of_eps r]
  obtain ⟨_,i⟩ := BT.iotaArg L K a b h t d M e N f
  obtain ⟨_,z⟩ := BT.zetaDeg_comm L K a b h t
  exact BT.add_dom L K _ i z

theorem lambdaOp_base_comm_full (L : Ladder Ω) (K : Ladder G) (a : ω ^ Ω 0 = Ω 0) (b : ω ^ G 0 = G 0)
    (h : TSub Ω (G 0) x) (t : IsTheta0 Ω x)
    (M : Ladder A) (e : A 0 = x) (N : Ladder B) (f : B 0 = baseT Ω G x) :
    TSub Ω (G 0) (lambdaOp Ω A x) ∧ baseT Ω G (lambdaOp Ω A x) = lambdaOp G B (baseT Ω G x) := by
  obtain ⟨_,_,j⟩ := BT.total L K h
  rw [baseT_eq L K j] at f ⊢
  obtain ⟨_,q⟩ := lemma_2_48e L K a b j t M e N f
  exact ⟨BT.tsub L q,baseT_eq L K q⟩

#print axioms BT.iotaArg
#print axioms lemma_2_48e
#print axioms lambdaOp_base_comm_full

end LogicUnity.CrossRepo.Wilken2021
