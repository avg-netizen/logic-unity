import LogicUnity.CrossRepo.Wilken2021BaseFine
import LogicUnity.CrossRepo.Wilken2021Chi

noncomputable section
open Ordinal Order
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
  {n : ℕ} {x x' : Ordinal.{0}}
include L L'

theorem BT.tEnd_comm (h : BT Ω Ω' n x x') : ∃ m, BT Ω Ω' m (tEnd x) (tEnd x') :=
  (BT.lastSplit_comm L L' h).2

theorem BT.thArg_comm (h : BT Ω Ω' n x x') (hp : IsPrincipal (· + ·) x) (hx : Ω 0 ≤ x) :
    (thArg Ω x).1 = (thArg Ω' x').1 ∧
    (thArg Ω x).2 < thetaLimSup Ω ((thArg Ω x).1 + 1) ∧
    ∃ m, BT Ω Ω' m (thArg Ω x).2 (thArg Ω' x').2 := by
  obtain ⟨i, a, hi, ha, ht, rfl⟩ := (TLim_principal (BT.facts L L' h).1 hp).resolve_left hx.not_gt
  have d := TLim_dom L ht hi ha
  obtain ⟨m, b, hab, rfl⟩ := BT.inv_theta L h d
  rw [thArg_thetaLim L d, thArg_thetaLim L' (BT.dom L L' hab d)]
  exact ⟨rfl, d, m, hab⟩

private theorem parts (i : ℕ) (h : BT Ω Ω' n x x') :
    ∃ a b a' b' j k, x = a + b ∧ x' = a' + b' ∧ Ω (i+1) ∣ a ∧ Ω' (i+1) ∣ a' ∧
    b < Ω (i+1) ∧ b' < Ω' (i+1) ∧ BT Ω Ω' j a a' ∧ BT Ω Ω' k b b' := by
  induction h with
  | par u v =>
    exact ⟨0, _, 0, _, 0, 0, (zero_add _).symm, (zero_add _).symm, dvd_zero _, dvd_zero _,
      u.trans (L.strictMono (Nat.zero_lt_succ i)), v.trans (L'.strictMono (Nat.zero_lt_succ i)),
      BT.zero L L', .par u v⟩
  | @theta m k a b d t ih =>
    have r := BT.theta d t
    have f := BT.facts L L' r
    by_cases e : thetaLim Ω k a < Ω (i+1)
    · exact ⟨0, _, 0, _, 0, _, (zero_add _).symm, (zero_add _).symm, dvd_zero _, dvd_zero _,
        e, (f.2.2.1 _).mp e, BT.zero L L', r⟩
    · have e' := mt (f.2.2.1 _).mpr e
      exact ⟨_, 0, _, 0, _, 0, (add_zero _).symm, (add_zero _).symm,
        principal_dvd_of_le (L.principal _) (L.pos _).ne' (thetaLim_principal L _ _)
          ((L.pos _).trans_le (le_of_not_gt e)).ne' (le_of_not_gt e),
        principal_dvd_of_le (L'.principal _) (L'.pos _).ne' (thetaLim_principal L' _ _)
          ((L'.pos _).trans_le (le_of_not_gt e')).ne' (le_of_not_gt e'),
        L.pos _, L'.pos _, r, BT.zero L L'⟩
  | @add j k a p a' p' u hp hn hd ha t s hd' ih _ =>
    have f := BT.facts L L' s
    by_cases e : p < Ω (i+1)
    · obtain ⟨c,b,c',b',l,m,rfl,rfl,d,d',v,v',w,z⟩ := ih
      obtain ⟨q,hq⟩ := BT.add_dom L L' p z s
      exact ⟨_, _, _, _, l,q, add_assoc .., add_assoc ..,d,d',L.principal _ v e,
        L'.principal _ v' ((f.2.2.1 _).mp e),w,hq⟩
    · have e' := mt (f.2.2.1 _).mpr e
      have d := principal_dvd_of_le (L.principal _) (L.pos _).ne' hp hn (le_of_not_gt e)
      have d' := principal_dvd_of_le (L'.principal _) (L'.pos _).ne' (f.2.2.2.2.2.mp hp)
        (mt f.2.2.2.2.1.mpr hn) (le_of_not_gt e')
      exact ⟨_,0,_,0,_,0,(add_zero _).symm,(add_zero _).symm,(Ordinal.dvd_add_iff (d.trans hd)).mpr d,
        (Ordinal.dvd_add_iff (d'.trans hd')).mpr d',L.pos _,L'.pos _,.add u hp hn hd ha t s hd',BT.zero L L'⟩

theorem BT.splitAt_comm (i : ℕ) (h : BT Ω Ω' n x x') :
    (∃ j, BT Ω Ω' j (lvl Ω i x) (lvl Ω' i x')) ∧
    ∃ k, BT Ω Ω' k (x % Ω (i+1)) (x' % Ω' (i+1)) := by
  obtain ⟨a,b,a',b',j,k,rfl,rfl,d,d',v,v',w,z⟩ := parts L L' i h
  rw [(lvl_split L d v).1,(lvl_split L' d' v').1,(lvl_split L d v).2,(lvl_split L' d' v').2]
  exact ⟨⟨j,w⟩,k,z⟩

omit L' in
private theorem supCrit {i : ℕ} {D y : Ordinal.{0}} (dd : Ω (i+1) ∣ D)
    (dt : TLim Ω 0 D) (yt : TLim Ω 0 y) (yl : y < Ω (i+1))
    (domy : D+y < thetaLimSup Ω (i+1)) (one : 1 < Ω i) (yz : y ≠ 0) :
    IsSupPtAt Ω i D y ↔ thetaLim Ω i D ≤ y ∧
      ∃ a, a < thetaLimSup Ω (i+1) ∧ y = thetaLim Ω i a ∧ D+y ≤ a := by
  have d := lt_of_le_of_lt (le_self_add : D ≤ D+y) domy
  have aux : ∀ s < y, s < thetaLim Ω i (D+s) := by
    intro s hs
    have e := mod_lt_thetaLim L ((add_lt_add_right hs D).trans domy : D+s < thetaLimSup Ω (i+1))
    rwa [(lvl_split L dd (hs.trans yl)).2] at e
  constructor
  · intro h
    have dy := h 0 (pos_iff_ne_zero.mpr yz)
    rw [add_zero] at dy
    have iy := (Omega_le_thetaLim L i D).trans dy
    have py : IsPrincipal (· + ·) y := by
      intro a b ha hb
      have u := max_lt ha hb
      have w := aux _ u
      exact lt_of_lt_of_le (thetaLim_principal L i _ ((le_max_left ..).trans_lt w)
        ((le_max_right ..).trans_lt w)) (h _ u)
    have lim : IsSuccLimit y := by
      apply Ordinal.isSuccLimit_iff.mpr
      refine ⟨yz, isSuccPrelimit_of_succ_lt ?_⟩
      intro a ha
      exact py ha (one.trans_le iy)
    obtain ⟨k,a,hk,ha,ht,eq⟩ := (TLim_principal yt py).resolve_left
      ((L.strictMono.monotone (Nat.zero_le i)).trans iy).not_gt
    have da := TLim_dom L ht hk ha
    have ki := level_eq L (Omega_le_thetaLim L k a) (thetaLim_lt L da) (eq ▸ iy) (eq ▸ yl)
    subst k
    refine ⟨dy,a,da,eq,le_of_not_gt fun bad => ?_⟩
    obtain ⟨s,hs,lt⟩ := (Ordinal.lt_add_iff_of_isSuccLimit lim).mp bad
    have st := starLim_lt_thetaLim L da
    rw [← eq] at st
    have v := max_lt hs st
    have w := thetaLim_lt_of_lt L da ((add_lt_add_right v D).trans domy)
      (lt.trans_le (add_le_add_right (le_max_left ..) D)) ((le_max_right ..).trans_lt (aux _ v))
    rw [← eq] at w
    exact (h _ v).not_gt w
  · rintro ⟨dy,a,da,eq,le⟩ s hs
    have ds := (add_lt_add_right hs D).trans domy
    have ts : TLim Ω (i+1) s := .lowΩ (hs.trans yl)
    have w := (starLim_add_le L (m := i) (TLim_mono L dt _ (Nat.zero_le _)) ts).trans_lt
      (max_lt ((starLim_lt_thetaLim L d).trans_le dy) ((starLim_le_self L ts (hs.trans yl)).trans_lt hs))
    rw [eq] at w ⊢
    exact (thetaLim_lt_of_lt L ds da ((add_lt_add_right hs D).trans_le le) w).le
private theorem supFwd {i j : ℕ} {D D' : Ordinal.{0}} (h1 : 1 < Ω i) (h1' : 1 < Ω' i)
    (hd : BT Ω Ω' j D D') (h : BT Ω Ω' n x x') (d : Ω (i+1) ∣ D) (d' : Ω' (i+1) ∣ D')
    (l : x < Ω (i+1)) (u : D+x < thetaLimSup Ω (i+1)) (hs : IsSupPtAt Ω i D x) :
    IsSupPtAt Ω' i D' x' := by
  have f := BT.facts L L' h
  have g := BT.facts L L' hd
  by_cases z : x = 0
  · rw [f.2.2.2.2.1.mp z]
    exact fun _ e => False.elim (not_lt_of_ge zero_le e)
  obtain ⟨m,t⟩ := BT.add_dom L L' x hd h
  obtain ⟨le,a,da,e,la⟩ := (supCrit L d g.1 f.1 l u h1 z).mp hs
  subst x
  obtain ⟨k,b,w,rfl⟩ := BT.inv_theta L h da
  apply (supCrit L' d' g.2.1 f.2.1 ((f.2.2.1 _).mp l) (BT.dom L L' t u) h1'
    (mt f.2.2.2.2.1.mpr z)).mpr
  exact ⟨(BT.le_iff L L' (.theta (le_self_add.trans_lt u) hd) h).mp le,b,BT.dom L L' w da,
    rfl,(BT.le_iff L L' t w).mp la⟩

theorem BT.isSupPtAt_comm {i j : ℕ} {D D' : Ordinal.{0}} (h1 : 1 < Ω i) (h1' : 1 < Ω' i)
    (hd : BT Ω Ω' j D D') (h : BT Ω Ω' n x x') (d : Ω (i+1) ∣ D) (d' : Ω' (i+1) ∣ D')
    (l : x < Ω (i+1)) (u : D+x < thetaLimSup Ω (i+1)) :
    IsSupPtAt Ω i D x ↔ IsSupPtAt Ω' i D' x' := by
  obtain ⟨m,t⟩ := BT.add_dom L L' x hd h
  exact ⟨supFwd L L' h1 h1' hd h d d' l u, supFwd L' L h1' h1 (BT.flip L L' hd)
    (BT.flip L L' h) d' d (((BT.facts L L' h).2.2.1 _).mp l) (BT.dom L L' t u)⟩

variable (hE : ω ^ Ω 0 = Ω 0) (hE' : ω ^ Ω' 0 = Ω' 0)
include hE hE'

private theorem logzero (h : BT Ω Ω' n x x') : logend x = 0 ↔ logend x' = 0 := by
  have f := (BT.facts L L' h).2.2.2.2.1
  by_cases z : x = 0
  · rw [z, f.mp z]
  have zz := mt f.mpr z
  obtain ⟨m,t⟩ := BT.lastSplit_comm L L' h |>.2
  have one := BT.one (one_lt_of_opow_self hE) (one_lt_of_opow_self hE')
  have aux : ∀ a : Ordinal.{0}, a = 0 ↔ ω ^ a = 1 := fun a => by
    rw [opow_eq_one_iff, or_iff_right (ne_of_gt one_lt_omega0)]
  rw [aux,aux (logend x'),opow_logend z,opow_logend zz,le_antisymm_iff,
    BT.le_iff L L' t one,BT.le_iff L L' one t,← le_antisymm_iff]

theorem BT.chiDown_comm {i : ℕ} (h : BT Ω Ω' n x x') (u : x < thetaLimSup Ω (i+1)) :
    ChiDown Ω i x ↔ ChiDown Ω' i x' := by
  obtain ⟨⟨j,d⟩,k,t⟩ := BT.splitAt_comm L L' i h
  exact or_congr (BT.isSupPtAt_comm L L'
    ((one_lt_of_opow_self hE).trans_le (L.strictMono.monotone (Nat.zero_le i)))
    ((one_lt_of_opow_self hE').trans_le (L'.strictMono.monotone (Nat.zero_le i))) d t
    (lvl_dvd ..) (lvl_dvd ..) (Ordinal.mod_lt _ (L.pos _).ne') (by rwa [lvl_add_mod]))
    (logzero L L' hE hE' t)

theorem BT.chiStep_comm (h : BT Ω Ω' n x x') : ∃ m, BT Ω Ω' m (chiStep Ω x) (chiStep Ω' x') := by
  classical
  unfold chiStep
  simp only [← BT.le_iff L L' h (BT.Omega0 L L'), ← (BT.facts L L' h).2.2.2.2.2]
  by_cases e : x ≤ Ω 0
  · simpa only [if_pos e] using (show ∃ m, BT Ω Ω' m x x' from ⟨n,h⟩)
  rw [if_neg e,if_neg e]
  by_cases p : IsPrincipal (· + ·) x
  · obtain ⟨eq,u,m,t⟩ := BT.thArg_comm L L' h p (lt_of_not_ge e).le
    simp only [if_pos p,← eq,← BT.chiDown_comm L L' hE hE' t u]
    split
    · exact (BT.splitAt_comm L L' _ t).1
    · exact ⟨m,t⟩
  rw [if_neg p,if_neg p]
  exact BT.tEnd_comm L L' h

theorem BT.chi_eq (h : BT Ω Ω' n x x') : chi Ω' x' = chi Ω x := by
  have walk : ∀ k : ℕ, ∃ j, BT Ω Ω' j ((chiStep Ω)^[k] x) ((chiStep Ω')^[k] x') := by
    intro k
    induction k with
    | zero => exact ⟨n,h⟩
    | succ k ih =>
      obtain ⟨j,t⟩ := ih
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact BT.chiStep_comm L L' hE hE' t
  have hit : ChiHits Ω' x' ↔ ChiHits Ω x := by
    apply exists_congr
    intro k
    obtain ⟨j,t⟩ := walk k
    rw [le_antisymm_iff,← BT.le_iff L L' t (BT.Omega0 L L'),
      ← BT.le_iff L L' (BT.Omega0 L L') t,← le_antisymm_iff]
  unfold chi
  by_cases e : ChiHits Ω x
  · rw [if_pos (hit.mpr e),if_pos e]
  rw [if_neg (mt hit.mp e),if_neg e]

theorem lemma_3_4 (h : TSub Ω (Ω' 0) x) : chi Ω' (baseT Ω Ω' x) = chi Ω x := by
  obtain ⟨_,_,t⟩ := BT.total L L' h
  rw [baseT_eq L L' t, BT.chi_eq L L' hE hE' t]

theorem lemma_3_4_dual (h : TSub Ω (Ω' 0) x) : chiDual Ω' (baseT Ω Ω' x) = chiDual Ω x := by
  unfold chiDual
  rw [lemma_3_4 L L' hE hE' h]

private theorem finSplit (h : BT Ω Ω' n x x') :
    ∃ a b, ∃ (k : ℕ) (j : ℕ), x = a + k ∧ x' = b + k ∧ ω ∣ a ∧ ω ∣ b ∧ BT Ω Ω' j a b := by
  have big : ∀ {p p' : Ordinal.{0}} {m}, BT Ω Ω' m p p' → IsPrincipal (· + ·) p →
      ω ≤ p → ω ∣ p ∧ ω ∣ p' := by
    intro p p' m t hp w
    have f := BT.facts L L' t
    have w' : ω ≤ p' := by
      by_cases e : p < Ω 0
      · rwa [f.2.2.2.1 e]
      exact (omega0_le_of_opow_self hE').trans (le_of_not_gt (mt (f.2.2.1 _).mpr e))
    exact ⟨principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' hp (omega0_pos.trans_le w).ne' w,
      principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (f.2.2.2.2.2.mp hp)
        (omega0_pos.trans_le w').ne' w'⟩
  induction h with
  | @par p u v =>
    obtain ⟨k,hk⟩ := exists_lim_nat p
    have e : limPart p ≤ p := le_self_add.trans_eq hk.symm
    exact ⟨_,_,k,0,hk,hk,omega0_dvd_limPart _,omega0_dvd_limPart _,.par (e.trans_lt u) (e.trans_lt v)⟩
  | @theta m i a b d t _ =>
    have r := BT.theta d t
    have w := big r (thetaLim_principal L _ _) ((omega0_le_of_opow_self hE).trans
      ((L.strictMono.monotone (Nat.zero_le i)).trans (Omega_le_thetaLim L i a)))
    exact ⟨_,_,0,_,by simp,by simp,w.1,w.2,r⟩
  | @add j k a p a' p' u hp hn hd ha t s hd' ih _ =>
    by_cases e : p < ω
    · have eq := (BT.facts L L' s).2.2.2.1 (e.trans_le (omega0_le_of_opow_self hE))
      obtain ⟨l,rfl⟩ := Ordinal.lt_omega0.mp e
      obtain ⟨c,b,q,m,rfl,rfl,d,d',z⟩ := ih
      exact ⟨c,b,q+l,m,by rw [Nat.cast_add,add_assoc],by rw [eq,Nat.cast_add,add_assoc],d,d',z⟩
    have w := big s hp (le_of_not_gt e)
    exact ⟨a+p,a'+p',0,_,by simp,by simp,(Ordinal.dvd_add_iff (w.1.trans hd)).mpr w.1,
      (Ordinal.dvd_add_iff (w.2.trans hd')).mpr w.2,.add u hp hn hd ha t s hd'⟩

private theorem mulAtom (h : BT Ω Ω' n x x') (hp : IsPrincipal (· + ·) x) (hz : x ≠ 0)
    (l : x < Ω 1) : ∃ m, BT Ω Ω' m (Ω 0 * x) (Ω' 0 * x') := by
  have f := BT.facts L L' h
  have eq := opow_logend_of_principal hp hz
  have eq' := opow_logend_of_principal (f.2.2.2.2.2.mp hp) (mt f.2.2.2.2.1.mpr hz)
  obtain ⟨j,t⟩ := BT.logend_comm L L' hE hE' h l
  have aux : ∀ {a b : Ordinal.{0}}, ω ^ a = a → ω ^ logend b = b → a * b = ω ^ (a + logend b) := by
    intro a b e g
    rw [opow_add,e,g]
  rw [aux hE eq,aux hE' eq']
  obtain ⟨k,r⟩ := BT.add_dom L L' _ (BT.Omega0 L L') t
  have lt : Ω 0 + logend x < Ω 1 := L.principal 1 (L.lt_succ 0)
    ((right_le_opow _ one_lt_omega0).trans_eq eq |>.trans_lt l)
  have u := (opow_le_thetaLim L (m := 0) lt).trans_lt (thetaLim_lt L (lt.trans (Omega_lt_thetaLimSup L 0)))
  by_cases z : logend x = 0
  · rw [z,(BT.facts L L' t).2.2.2.2.1.mp z,add_zero,add_zero,hE,hE']
    exact ⟨_,BT.Omega0 L L'⟩
  have w : Ω 0 < ω ^ (Ω 0 + logend x) := by
    exact hE.symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr
      (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr z)))
  rcases (right_le_opow (Ω 0 + logend x) one_lt_omega0).eq_or_lt with e|e
  · have p := isPrincipal_add_omega0_opow (Ω 0 + logend x)
    rw [← e] at p w
    obtain ⟨m,v⟩ := BT.log_comm L L' hE hE' r p lt
    have lq := (log_opow one_lt_omega0 (Ω 0 + logend x))
    rw [← e] at lq
    rw [lq] at v
    have p' := (BT.facts L L' r).2.2.2.2.2.mp p
    have nz := mt (BT.facts L L' r).2.2.2.2.1.mpr ((L.zero_pos.trans w).ne')
    obtain ⟨a,ha⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p').resolve_left nz
    change ω ^ a = _ at ha
    have eqp := BT.unique L L' v r
    rw [← ha, log_opow one_lt_omega0] at eqp
    rw [← e,← ha,← eqp,ha]
    exact ⟨_,r⟩
  exact (lemma_2_51_comm L L' hE hE' r e w u).1

private theorem mulBase (h : BT Ω Ω' n x x') (l : x < Ω 1) :
    ∃ m, BT Ω Ω' m (Ω 0 * x) (Ω' 0 * x') := by
  induction x using WellFoundedLT.induction generalizing n x' with
  | _ x ih =>
    by_cases z : x = 0
    · rw [(BT.facts L L' h).2.2.2.2.1.mp z,z,mul_zero,mul_zero]
      exact ⟨_,BT.zero L L'⟩
    have s := lastSplit_spec z
    have s' := lastSplit_spec (mt (BT.facts L L' h).2.2.2.2.1.mpr z)
    obtain ⟨⟨j,t⟩,k,v⟩ := BT.lastSplit_comm L L' h
    obtain ⟨a,u⟩ := ih _ s.lt t (s.lt.trans l)
    obtain ⟨b,w⟩ := mulAtom L L' hE hE' v s.2.1 s.2.2.1 ((lastSplit_snd_le_self x).trans_lt l)
    rw [s.1,s'.1,mul_add,mul_add]
    exact BT.add_dom L L' _ u w

theorem BT.rhoOp_comm (h : BT Ω Ω' n x x') (l : x < Ω 1) :
    ∃ m, BT Ω Ω' m (rhoOp Ω x) (rhoOp Ω' x') := by
  obtain ⟨j,t⟩ := BT.logend_comm L L' hE hE' h l
  obtain ⟨a,b,k,m,e,e',d,d',r⟩ := finSplit L L' hE hE' t
  have v : logend x < Ω 1 := by
    unfold logend
    split
    · exact L.pos _
    exact (log_le_self ..).trans_lt ((lastSplit_snd_le_self x).trans_lt l)
  obtain ⟨p,q⟩ := split_lim_nat k d
  obtain ⟨p',q'⟩ := split_lim_nat k d'
  unfold rhoOp
  rw [e,e',p,q,p',q',BT.chi_eq L L' hE hE' r]
  have w := (Ordinal.sub_le_self (k : Ordinal.{0}) (chi Ω a)).trans_lt (natCast_lt_omega0 k)
  obtain ⟨i,y⟩ := BT.add_dom L L' _ r (.par (w.trans_le (omega0_le_of_opow_self hE))
    (w.trans_le (omega0_le_of_opow_self hE')))
  exact mulBase L L' hE hE' y ((add_le_add_right (Ordinal.sub_le_self ..) a).trans_lt (e ▸ v))

theorem lemma_3_13_mem (h : TSub Ω (Ω' 0) x) (l : x < oneInf Ω) :
    TSub Ω (Ω' 0) (rhoOp Ω x) := by
  obtain ⟨_,_,t⟩ := BT.total L L' h
  obtain ⟨_,r⟩ := BT.rhoOp_comm L L' hE hE' t (l.trans (oneInf_lt L))
  exact BT.tsub L r

theorem lemma_3_13_eq (h : TSub Ω (Ω' 0) x) (l : x < oneInf Ω) :
    baseT Ω Ω' (rhoOp Ω x) = rhoOp Ω' (baseT Ω Ω' x) := by
  obtain ⟨_,_,t⟩ := BT.total L L' h
  obtain ⟨_,r⟩ := BT.rhoOp_comm L L' hE hE' t (l.trans (oneInf_lt L))
  rw [baseT_eq L L' t,baseT_eq L L' r]

#print axioms BT.tEnd_comm
#print axioms BT.thArg_comm
#print axioms BT.splitAt_comm
#print axioms BT.isSupPtAt_comm
#print axioms BT.chiDown_comm
#print axioms BT.chiStep_comm
#print axioms BT.chi_eq
#print axioms lemma_3_4
#print axioms lemma_3_4_dual
#print axioms BT.rhoOp_comm
#print axioms lemma_3_13_mem
#print axioms lemma_3_13_eq
end LogicUnity.CrossRepo.Wilken2021
