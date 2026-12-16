import LogicUnity.CrossRepo.Wilken2021Trans
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A G : ℕ → Ordinal.{0}} (L : Ladder Ω) (M : Ladder A)

noncomputable def cofRank (Ω : ℕ → Ordinal.{0}) (x : Ordinal.{0}) := argD Ω x + zetaDeg Ω x

private theorem logEndPow {x : Ordinal.{0}} (hx : x ≠ 0) : ω ^ logend x = (lastSplit x).2 := by
  have s := lastSplit_spec hx
  obtain ⟨e, he⟩ := principal_eq_opow s.2.1 s.2.2.1
  rw [logend, if_neg hx, ← he, log_opow one_lt_omega0]

private theorem logDvd {x p : Ordinal.{0}} (hx : x ≠ 0) (hp : IsPrincipal (· + ·) p)
    (hn : p ≠ 0) (dv : p ∣ x) : p ≤ ω ^ logend x := by
  rw [logEndPow hx]
  by_contra! lt
  obtain ⟨e, _, ne, _⟩ := lastSplit_spec hx
  have r := hp (mod_lt (lastSplit x).1 hn) lt
  have eq := div_add_mod (lastSplit x).1 p
  rw [dvd_iff_mod_eq_zero, e, ← eq, add_assoc, mul_add_mod_self, mod_eq_of_lt r] at dv
  exact ne (le_antisymm (le_add_self.trans_eq dv) zero_le)

private theorem block_lt {d e x p : Ordinal.{0}} (dv : p ∣ d) (ev : p ∣ e)
    (lt : d < e) (hx : x < p) : d + x < e := by
  have en : e-d ≠ 0 := by
    intro z
    have t := Ordinal.add_sub_cancel_of_le lt.le
    rw [z, add_zero] at t
    exact lt.ne t
  have he := Ordinal.add_sub_cancel_of_le lt.le
  have dd := (Ordinal.dvd_add_iff dv).mp (he.symm ▸ ev : p ∣ d + (e-d))
  have le : p ≤ e-d := by
    by_contra! h
    exact en ((mod_eq_of_lt h).symm.trans (dvd_iff_mod_eq_zero.mp dd))
  exact (add_lt_add_right (hx.trans_le le) d).trans_eq he

include L
private theorem infBound {x} (h : IsTheta0 Ω x) : x < oneInf Ω :=
  (TLim_zero_iff_lt_oneInf L h.2.2.2).1 h.1

private theorem tailInfo {x r} (h : IsTheta0 Ω x) (hr : r ≤ argE Ω x) :
    argD Ω x + r < thetaLimSup Ω 1 ∧ TLim Ω 0 (argD Ω x + r) := by
  have hd := (h.spec L).1
  rw [← argD_add_argE] at hd
  have hl := argE_lt_self L h
  have h1 := hl.trans h.2.2.2
  exact ⟨dom0_le L (lvl_dvd 0 _) h1 hd hr, .add (argD_mem_TRestr L h).1
    ((TLim_zero_iff_lt_oneInf L (hr.trans_lt h1)).2 ((hr.trans_lt hl).trans (infBound L h)))⟩

private theorem earlier {x r} (h : IsTheta0 Ω x) (hr : r < argE Ω x) :
    thetaLim Ω 0 (argD Ω x+r) < x := by
  have he := (h.spec L).2.2
  rw [← argD_add_argE] at he
  exact (thetaLim_add_lt L (lvl_dvd 0 _) hr ((argE_lt_self L h).trans h.2.2.2)
    (tailInfo L h le_rfl).1).trans_eq he

private theorem rankBlock {x y} (h : IsTheta0 Ω x) (lt : argD Ω x < argD Ω y) :
    cofRank Ω x < argD Ω y :=
  block_lt (lvl_dvd 0 _) (lvl_dvd 0 _) lt
    ((zetaDeg_le_argE x).trans_lt ((argE_lt_self L h).trans h.2.2.2))

/-- The predecessor has at least the current uncollapsed cofinality rank. -/
theorem bar_rank_ge {x} (h : IsTheta0 Ω x) (lo : Ω 0 < bar Ω x) :
    cofRank Ω x ≤ cofRank Ω (bar Ω x) := by
  have hx : Ω 0 < x := lt_of_le_of_ne h.2.2.1 fun e => by rw [← e, bar_Omega0 L] at lo; exact lo.false
  by_cases f : BarFirst Ω x
  · have s : IsLastSplit (preE Ω x) (endE Ω x) (argE Ω x) := lastSplit_spec f.1
    have a := (tailInfo L h s.lt.le).1
    have b : arg0 Ω (bar Ω x) = argD Ω x + preE Ω x := by
      rw [bar_of_first f, arg0_thetaLim L a]
    have ⟨d,e⟩ := lvl_split0 L (lvl_dvd (Ω := Ω) 0 (arg0 Ω x))
      (s.lt.trans ((argE_lt_self L h).trans h.2.2.2))
    have db : argD Ω (bar Ω x) = argD Ω x := by unfold argD; rw [b]; exact d
    have eb : argE Ω (bar Ω x) = preE Ω x := by unfold argE; rw [b]; exact e
    unfold cofRank zetaDeg
    rw [db, eb]
    apply add_le_add_right
    split
    · exact zero_le
    rcases f.2 with u | u
    · have eq := logEndPow f.1
      change ω ^ logend (argE Ω x) = endE Ω x at eq
      rw [u, ← opow_zero ω] at eq
      exact ((opow_le_opow_iff_right one_lt_omega0).mp eq.le).trans zero_le
    · rw [if_neg u]
      apply (opow_le_opow_iff_right one_lt_omega0).mp
      rw [logEndPow f.1]
      exact logDvd (fun z => u (z.symm ▸ isSupPt_zero _)) s.2.1 s.2.2.1 s.2.2.2
  · rw [bar_of_not_first f] at lo ⊢
    have n := one_le_locLen L h hx
    have i : 1 ≤ locLen Ω x - 1 := by
      by_contra! lt
      rw [show locLen Ω x - 1 = 0 by omega, loc_zero] at lo
      exact lo.false
    have d := lvl_loc_lt' L h i (show locLen Ω x - 1 < locLen Ω x by omega) le_rfl
    rw [loc_locLen L h] at d
    exact (rankBlock L h (y := loc Ω x (locLen Ω x - 1)) d).le.trans le_self_add

private theorem gapD {x y} (h : IsTheta0 Ω x) (g : IsTheta0 Ω y)
    (lo : bar Ω x < y) (hi : y < x) : argD Ω y ≤ argD Ω x := by
  have lt := (bar_isTheta0 L h).2.2.1.trans_lt (lo.trans hi)
  have p := (lemma_2_37 L h lt).elim (fun e => e.ge) (fun a => a.1.le)
  have n := one_le_locLen L h lt
  obtain ⟨d, _, e⟩ := g.spec L
  have k := loc_gap_lvl L h (show locLen Ω x - 1 < locLen Ω x by omega) d
    ((p.trans_lt lo).trans_eq e.symm) (by rw [e, Nat.sub_add_cancel n, loc_locLen L h]; exact hi)
  rw [Nat.sub_add_cancel n, loc_locLen L h] at k
  exact k

private theorem supBound {x y p} (h : IsTheta0 Ω x) (g : IsTheta0 Ω y)
    (lo : bar Ω x < y) (hp : p ≤ argE Ω x) (sup : IsSupPt Ω (argD Ω x) p) : p < y := by
  by_contra! le
  have one := (Order.one_le_iff_pos.mpr (L.pos 0)).trans_lt ((Omega_le_bar L h).trans_lt lo)
  obtain ⟨d,t⟩ := tailInfo L h hp
  have u := hp.trans_lt ((argE_lt_self L h).trans h.2.2.2)
  obtain ⟨D,r,dv,hr,hd,ht,e,lt,_⟩ := (lemma_2_30 L (lvl_dvd 0 _) u d t (one.trans_le le)).mp sup
  have a : IsTheta0 Ω p := ⟨by rw [e]; exact .high le_rfl ((dom0_iff L).1 hd).2 ht,
    sup.principal L (lvl_dvd 0 _) u d, g.2.2.1.trans le, u⟩
  have b := gapD L h a (lo.trans_le le) (hp.trans_lt (argE_lt_self L h))
  unfold argD at b
  rw [e, arg0_thetaLim L hd, (lvl_split0 L dv hr).1] at b
  exact lt.not_ge b

/-- The open final gap is strictly lower in uncollapsed rank. -/
theorem bar_rank_lt {x y} (h : IsTheta0 Ω x) (g : IsTheta0 Ω y)
    (lo : bar Ω x < y) (hi : y < x) : cofRank Ω y < cofRank Ω x := by
  rcases (gapD L h g lo hi).lt_or_eq with lt | eq
  · exact (rankBlock L g lt).trans_le le_self_add
  have yg := (g.spec L).2.2
  rw [← argD_add_argE, eq] at yg
  have r : argE Ω y < argE Ω x := by
    by_contra! le
    rcases le.eq_or_lt with e | l
    · rw [← e, argD_add_argE, (h.spec L).2.2] at yg
      exact hi.ne yg.symm
    · have b := earlier L g l
      rw [eq, argD_add_argE, (h.spec L).2.2] at b
      exact hi.not_ge b.le
  have ns : ¬IsSupPt Ω (argD Ω x) (argE Ω x) := fun s =>
    (supBound L h g lo le_rfl s).not_ge (yg ▸ s _ r)
  have nz := (zero_le.trans_lt r).ne'
  have sp : IsLastSplit (preE Ω x) (endE Ω x) (argE Ω x) := lastSplit_spec nz
  have e : endE Ω x = ω ^ logend (argE Ω x) := (logEndPow nz).symm
  unfold cofRank zetaDeg
  rw [eq, if_neg ns, add_lt_add_iff_left]
  rcases lt_or_ge (preE Ω x) (argE Ω y) with l | l
  · have a := Ordinal.add_sub_cancel_of_le l.le
    have n : argE Ω y - preE Ω x ≠ 0 := fun z => l.ne (by simpa [z] using a)
    have b : argE Ω y - preE Ω x < endE Ω x := by
      apply (add_lt_add_iff_left (preE Ω x)).mp
      rw [a, ← sp.1]; exact r
    have k : logend (argE Ω y) < logend (argE Ω x) := by
      apply (opow_lt_opow_iff_right one_lt_omega0).mp
      rw [← e, ← a, logend_add n, logEndPow n]
      exact (lastSplit_snd_le_self _).trans_lt b
    split
    · exact zero_le.trans_lt k
    · exact k
  · have f : ¬BarFirst Ω x := by
      intro f
      have c := thetaLim_add_le L (lvl_dvd (Ω := Ω) 0 (arg0 Ω x)) l
        (sp.lt.trans ((argE_lt_self L h).trans h.2.2.2)) (tailInfo L h sp.lt.le).1
      rw [bar_of_first f, ← yg] at lo
      exact lo.not_ge c
    have u : IsSupPt Ω (argD Ω x) (preE Ω x) := by_contra fun b => f ⟨nz,.inr b⟩
    have a := l.eq_or_lt.resolve_right fun b => (supBound L h g lo sp.lt.le u).not_ge (yg ▸ u _ b)
    rw [a, if_pos u]
    exact lt_of_le_of_ne zero_le fun z => f ⟨nz,.inl (by rw [e, ← z, opow_zero])⟩

private theorem epsD {x} (h : IsTheta0 Ω x) (lo : Ω 0 < x) (e : ω ^ x = x) : argD Ω x ≠ 0 := by
  have k := thetaLim_epsilon_iff_Delta (m := 0) L (lvl_dvd (Ω := Ω) 0 (arg0 Ω x))
    ((argE_lt_self L h).trans h.2.2.2) (tailInfo L h le_rfl).1
  change ω ^ thetaLim Ω 0 (argD Ω x + argE Ω x) = thetaLim Ω 0 (argD Ω x + argE Ω x) ∧
    Ω 0 < thetaLim Ω 0 (argD Ω x + argE Ω x) ↔ 0 < argD Ω x at k
  rw [argD_add_argE, (h.spec L).2.2] at k
  exact (k.mp ⟨e,lo⟩).ne'

private theorem collapse {x} (e : A 0 = x) (h : IsTheta0 Ω x) (N : Ladder A) :
    ∃ n, IT Ω A n (cofRank Ω x) (lambdaOp Ω A x) := by
  subst x
  have b := infBound L h
  have z := (zetaDeg_le_argE _).trans_lt (argE_lt_self L h)
  unfold lambdaOp cofRank
  split
  · obtain ⟨_,_,t⟩ := IT.total L N b h.2.2.1 (argD_mem_TRestr L h)
    rw [iotaT_eq L N b t]
    exact IT.add_dom L N b _ t (.par z)
  · rename_i d
    rw [not_ne_iff.mp d, zero_add]
    exact ⟨_, .par z⟩

include M in
theorem lambdaOp_raise {x y} (e : A 0 = x) (N : Ladder G) (f : G 0 = y)
    (h : IsTheta0 Ω x) (g : IsTheta0 Ω y) (lt : y < x) :
    ∃ n, IT Ω A n (cofRank Ω y) (baseT G A (lambdaOp Ω G y)) := by
  subst x y
  obtain ⟨_,t⟩ := collapse L rfl g N
  obtain ⟨_,_,_,a,b⟩ := lemma_2_47_rel L N M (infBound L h) lt t
  rw [baseT_eq N M (b.flip M N)]
  exact ⟨_,a⟩

include M in
theorem bar_lambda_eps_ge {x} (e : A 0 = x) (N : Ladder G) (f : G 0 = bar Ω x)
    (h : IsTheta0 Ω x) (d : argD Ω x ≠ 0) (lo : Ω 0 < bar Ω x) :
    ω ^ bar Ω x = bar Ω x ∧ lambdaOp Ω A x ≤ baseT G A (lambdaOp Ω G (bar Ω x)) := by
  subst x
  have g := bar_isTheta0 L h
  have lt := bar_lt L h (eps_of_argD_ne_zero L h d).2
  have r := bar_rank_ge L h lo
  have dn : argD Ω (bar Ω (A 0)) ≠ 0 := fun z =>
    (rankBlock L g (y := A 0) (z.trans_lt (pos_iff_ne_zero.mpr d))).not_ge (le_self_add.trans r)
  obtain ⟨_,a⟩ := collapse L rfl h M
  obtain ⟨_,b⟩ := lambdaOp_raise L M rfl N f h g lt
  exact ⟨(eps_of_argD_ne_zero L g dn).1, (IT.le_iff L M (infBound L h) a b).mp r⟩

include M in
theorem bar_lambda_eps_lt {x y} (e : A 0 = x) (N : Ladder G) (f : G 0 = y)
    (h : IsTheta0 Ω x) (lo : bar Ω x < y) (hi : y < x) (p : IsPrincipal (· + ·) y) :
    baseT G A (lambdaOp Ω G y) < lambdaOp Ω A x := by
  subst x
  have g := isTheta0_of_lt_oneInf L p ((Omega_le_bar L h).trans lo.le) (hi.trans (infBound L h))
  obtain ⟨_,a⟩ := collapse L rfl h M
  obtain ⟨_,b⟩ := lambdaOp_raise L M rfl N f h g hi
  exact (IT.lt_iff L M (infBound L h) b a).mp (bar_rank_lt L h g lo hi)

omit L in
private theorem flat {x} (d : argD Ω x = 0) : lambdaOp Ω A x = cofRank Ω x := by
  simp [lambdaOp, cofRank, d]

theorem bar_lambda_ge {x} (N : Ladder G) (f : G 0 = bar Ω x)
    (h : IsTheta0 Ω x) (d : argD Ω x = 0) (lo : Ω 0 < bar Ω x)
    (bound : argD Ω (bar Ω x) = 0 ∨ zetaDeg Ω x ≤ bar Ω x) :
    lambdaOp Ω A x ≤ lambdaOp Ω G (bar Ω x) := by
  rw [flat d]
  by_cases dn : argD Ω (bar Ω x) = 0
  · rw [flat dn]; exact bar_rank_ge L h lo
  have g := bar_isTheta0 L h
  have b := (iotaT_argD_bounds L N f g lo dn).1
  unfold lambdaOp
  rw [if_pos dn]
  suffices z : zetaDeg Ω x ≤ bar Ω x by
    unfold cofRank; rw [d, zero_add]; exact z.trans (b.trans le_self_add)
  exact bound.resolve_left dn

theorem bar_lambda_lt {x y} (h : IsTheta0 Ω x) (d : argD Ω x = 0)
    (lo : bar Ω x < y) (hi : y < x) (p : IsPrincipal (· + ·) y) :
    lambdaOp Ω G y < lambdaOp Ω A x := by
  have g := isTheta0_of_lt_oneInf L p ((Omega_le_bar L h).trans lo.le) (hi.trans (infBound L h))
  have dy := le_antisymm ((gapD L h g lo hi).trans_eq d) zero_le
  rw [flat d, flat dy]
  exact bar_rank_lt L h g lo hi

private theorem belowPlus {x y} (h : IsTheta0 Ω x) (g : IsTheta0 Ω y)
    (lo : x < y) (hi : y < alphaPlus Ω x) : argD Ω y < argD Ω x := by
  have a := (argD_mem_TRestr L h)
  have b := Order.add_one_le_iff.mpr (argE_lt_self L h)
  have c := b.trans_lt h.2.2.2
  have st : starLim Ω 0 (arg0 Ω x + 1) < y := by
    rw [← argD_add_argE, add_assoc]
    exact (starLim_add_le (m := 0) L (TLim_mono L a.1 _ (by decide)) (.lowΩ c)).trans_lt
      (max_lt (a.2.trans lo) ((starLim_le_self L (.lowΩ c) c).trans_lt (b.trans_lt lo)))
  obtain ⟨d,_,e⟩ := g.spec L
  have le := Order.lt_add_one_iff.mp (((thetaLim_lt_thetaLim_iff L d (lt_alphaPlus L h).2).mp
    (e.trans_lt hi)).resolve_right (fun u => (st.trans_eq e.symm).not_ge u)).1
  rw [← argD_add_argE, ← argD_add_argE x] at le
  rcases lt_trichotomy (argD Ω y) (argD Ω x) with lt | eq | gt
  · exact lt
  · rw [eq] at le
    rw [← argD_add_argE, eq] at e
    have u := thetaLim_add_le L (lvl_dvd (Ω := Ω) 0 (arg0 Ω x)) ((add_le_add_iff_left _).mp le)
      ((argE_lt_self L h).trans h.2.2.2) (tailInfo L h le_rfl).1
    change thetaLim Ω 0 (argD Ω x + argE Ω y) ≤ thetaLim Ω 0 (argD Ω x + argE Ω x) at u
    rw [e, argD_add_argE, (h.spec L).2.2] at u
    exact (lo.not_ge u).elim
  · exact ((block_lt (lvl_dvd 0 _) (lvl_dvd 0 _) gt ((argE_lt_self L h).trans h.2.2.2)).not_ge
      (le_self_add.trans le)).elim

include M
private theorem moveRank (s : ∀ i, A (i+1) = Ω (i+1)) (t : ω ^ Ω 0 = Ω 0)
    (h : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) {y} (lo : A 0 < y)
    (hi : y < alphaPlus Ω (A 0)) (p : IsPrincipal (· + ·) y) : cofRank Ω y = cofRank A y := by
  obtain ⟨g,k⟩ := theta_trans L M s h d lo hi p
  unfold cofRank
  rw [argD_trans L M s g k (h.2.2.1.trans_lt lo) lo, zetaDeg_trans L M s t h d lo hi p]

theorem bar_trans (s : ∀ i, A (i+1) = Ω (i+1)) (t : ω ^ Ω 0 = Ω 0)
    (h : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) {y} (lo : A 0 < y)
    (hi : y < alphaPlus Ω (A 0)) (p : IsPrincipal (· + ·) y) : bar Ω y = bar A y := by
  obtain ⟨g,k⟩ := theta_trans L M s h d lo hi p
  have b := bar_lt L g (h.2.2.1.trans_lt lo)
  have c := bar_lt M k lo
  have a : A 0 ≤ bar Ω y := le_of_not_gt fun l =>
    (gapD L g h l lo).not_gt (belowPlus L h g lo hi)
  have r := moveRank L M s t h d lo hi p
  apply le_antisymm
  · apply le_of_not_gt; intro l
    have u := (Omega_le_bar M k).trans_lt l
    have q := (bar_isTheta0 L g).2.1
    have z := bar_rank_lt M k (theta_trans L M s h d u (b.trans hi) q).2 l b
    rw [← r, ← moveRank L M s t h d u (b.trans hi) q] at z
    exact z.not_ge (bar_rank_ge L g (h.2.2.1.trans_lt u))
  · apply le_of_not_gt; intro l
    have u := a.trans_lt l
    have q := (bar_isTheta0 M k).2.1
    have z := bar_rank_lt L g (theta_trans L M s h d u (c.trans hi) q).1 l c
    rw [r, moveRank L M s t h d u (c.trans hi) q] at z
    exact z.not_ge (bar_rank_ge M k u)

theorem fineLoc_trans (s : ∀ i, A (i+1) = Ω (i+1)) (t : ω ^ Ω 0 = Ω 0)
    (h : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0) {y} (lo : A 0 < y)
    (hi : y < alphaPlus Ω (A 0)) (p : IsPrincipal (· + ·) y) :
    fineLen Ω y = fineLen Ω (A 0) + fineLen A y ∧
    (∀ i ≤ fineLen Ω (A 0), fineLoc Ω y i = fineLoc Ω (A 0) i) ∧
    ∀ j ≤ fineLen A y, fineLoc Ω y (fineLen Ω (A 0) + j) = fineLoc A y j := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    obtain ⟨g,k⟩ := theta_trans L M s h d lo hi p
    have b := bar_trans L M s t h d lo hi p
    have l := h.2.2.1.trans_lt lo
    have u := bar_lt M k lo
    have a : fineLen Ω (bar A y) = fineLen Ω (A 0) + fineLen A (bar A y) ∧
        (∀ i ≤ fineLen Ω (A 0), fineLoc Ω (bar A y) i = fineLoc Ω (A 0) i) ∧
        ∀ j ≤ fineLen A (bar A y), fineLoc Ω (bar A y) (fineLen Ω (A 0) + j) = fineLoc A (bar A y) j := by
      rcases (Omega_le_bar M k).eq_or_lt with e | lt
      · rw [← e, fineLen_Omega0, Nat.add_zero]
        refine ⟨rfl, fun _ _ => rfl, ?_⟩
        intro j hj
        rw [Nat.eq_zero_of_le_zero hj, Nat.add_zero, fineLoc_top]
        simpa only [fineLen_Omega0] using (fineLoc_top (Ω := A) (A 0)).symm
      · exact ih _ u lt (u.trans hi) (bar_isTheta0 M k).2.1
    have n := fineLen_bar L g l
    rw [b, a.1] at n
    have m := fineLen_bar M k lo
    refine ⟨by omega, ?_, ?_⟩
    · intro i v
      rw [fineLoc_bar L g l (by rw [b, a.1]; omega), b]
      exact a.2.1 _ v
    · intro j v
      rcases v.eq_or_lt with e | lt
      · rw [e, show fineLen Ω (A 0) + fineLen A y = fineLen Ω y by omega, fineLoc_top, fineLoc_top]
      · rw [fineLoc_bar L g l (by rw [b, a.1]; omega), b, fineLoc_bar M k lo (by omega)]
        exact a.2.2 _ (by omega)

omit M
private theorem chooseLadder {x} (h : IsTheta0 Ω x) : ∃ B, Ladder B ∧ B 0 = x := by
  let B : ℕ → Ordinal.{0} := fun i => Nat.casesOn i x (fun j => Ω (j+1))
  refine ⟨B, ⟨(L.pos 0).trans_le h.2.2.1, h.2.1, L.card_ord, L.regular, L.aleph0_lt, ?_⟩, rfl⟩
  rintro (_ | i)
  · change x.card < (Ω 1).card
    rw [← Cardinal.lt_ord, L.card_ord 0]; exact h.2.2.2
  · exact L.card_lt _

/-- The unraised non-epsilon endpoint in 2.50(1) fails, already over the first epsilon. -/
theorem bar_lambda_counterexample : ∃ x, IsTheta0 Ω x ∧ Ω 0 < bar Ω x ∧ argD Ω x = 0 ∧
    ∃ G, Ladder G ∧ G 0 = bar Ω x ∧ ∀ B, lambdaOp Ω G (bar Ω x) < lambdaOp Ω B x := by
  let a := thetaLim Ω 0 (Ω 1)
  have da := Omega_lt_thetaLimSup L 0
  have ta : TLim Ω 0 (Ω 1) := by
    have v : TLim Ω 0 (thetaLim Ω 1 0) := .high (by decide) (L.pos _) (.lowΩ (L.pos 0))
    rwa [thetaLim_zero L] at v
  have h : IsTheta0 Ω a := ⟨.high le_rfl (L.strictMono (by decide)) ta, thetaLim_principal L _ _,
    Omega_le_thetaLim L _ _, thetaLim_lt L da⟩
  have aa : arg0 Ω a = Ω 1 := arg0_thetaLim L da
  have D : argD Ω a = Ω 1 := by
    unfold argD; rw [aa]; simpa using (lvl_split0 L (dvd_refl (Ω 1)) (L.pos 1)).1
  have dn := D.trans_ne (L.pos 1).ne'
  obtain ⟨ea,la⟩ := eps_of_argD_ne_zero L h dn
  obtain ⟨G,N,f⟩ := chooseLadder L h
  have lam : lambdaOp Ω G a = a := by
    have it := IT.theta (k := 0) ((L.pos 2).trans (Omega_lt_thetaLimSup L 1)) (IT.zero (Ω := Ω) N)
    rw [thetaLim_zero L, thetaLim_zero N, f] at it
    have ez : argE Ω a = 0 := by unfold argE; rw [aa]; exact dvd_iff_mod_eq_zero.mp (dvd_refl _)
    rw [lambdaOp, if_pos dn, D, iotaT_eq L N (f.trans_lt (infBound L h)) it,
      zetaDeg, ez, if_pos (isSupPt_zero _), add_zero]
  let b := alphaPlus Ω a
  have ab : a < b := (lt_alphaPlus L h).1
  have db := (lt_alphaPlus L h).2
  have eb : ω ^ b = b := by
    rw [aa] at db
    have one := (one_lt_of_opow_self ea).trans h.2.2.2
    unfold b alphaPlus; rw [aa]
    exact ((thetaLim_epsilon_iff_Delta (m := 0) L (dvd_refl _) one db).mpr (L.pos 1)).1
  let r := ω ^ (a+1)
  have ar : a < r := (lt_add_one a).trans_le (right_le_opow _ one_lt_omega0)
  have rb : r < b := ((opow_lt_opow_iff_right one_lt_omega0).mpr
    ((thetaLim_principal L 0 (arg0 Ω a+1)) ab ((one_lt_of_opow_self ea).trans ab))).trans_eq eb
  have r1 := rb.trans (thetaLim_lt L db)
  have rd := r1.trans da
  let x := thetaLim Ω 0 r
  have rx : r < x := by simpa [x] using lt_thetaLim_add L (dvd_zero (Ω 1)) r1 (by simpa using rd)
  have xb : x < b := (thetaLim_lt_thetaLim_iff (m := 0) L rd db).mpr (.inl
    ⟨by rw [aa]; exact r1.trans (lt_add_one _), (starLim_le_self L (.lowΩ r1) r1).trans_lt rb⟩)
  have bi : b < oneInf Ω := by
    have t1 : TLim Ω 0 1 := (TLim_zero_iff_lt_oneInf L ((one_lt_of_opow_self ea).trans h.2.2.2)).mpr
      ((one_lt_of_opow_self ea).trans (infBound L h))
    exact (TLim_zero_iff_lt_oneInf L (thetaLim_lt L db)).mp
      (.high le_rfl ((dom0_iff L).mp db).2 (.add (h.spec L).2.1 t1))
  have g := isTheta0_of_lt_oneInf L (thetaLim_principal L 0 r) (la.trans (ar.trans rx)).le (xb.trans bi)
  have dx : argD Ω x = 0 := by unfold argD x; rw [arg0_thetaLim L rd]; exact (lvl_mod_of_lt_Omega1 L r1).1
  have ex : argE Ω x = r := by unfold argE x; rw [arg0_thetaLim L rd]; exact mod_eq_of_lt r1
  have rn := (zero_le.trans_lt ar).ne'
  have ls : IsLastSplit 0 r r := ⟨(zero_add _).symm, isPrincipal_add_omega0_opow _, rn, dvd_zero _⟩
  have nf : ¬BarFirst Ω x := by
    unfold BarFirst preE endE; rw [ex, lastSplit_eq ls]
    exact fun q => q.2.elim (fun e => ((one_lt_of_opow_self ea).trans ar).ne' e) (fun s => s (isSupPt_zero _))
  have eq : bar Ω x = a := by
    apply le_antisymm
    · by_contra! l
      have u := belowPlus L h (bar_isTheta0 L g) l ((bar_lt L g (la.trans (ar.trans rx))).trans xb)
      rw [D] at u
      have z : argD Ω (bar Ω x) = 0 := by
        by_contra n
        exact n ((mod_eq_of_lt u).symm.trans (dvd_iff_mod_eq_zero.mp (lvl_dvd 0 _)))
      have p := la.trans l
      rw [bar_of_not_first nf] at p z
      have i : 1 ≤ locLen Ω x - 1 := by
        by_contra! lt; rw [show locLen Ω x - 1 = 0 by omega, loc_zero] at p; exact p.false
      have v := lvl_loc_lt' L g i (show locLen Ω x - 1 < locLen Ω x by omega) le_rfl
      exact (v.trans_eq z).not_ge zero_le
    · exact le_of_not_gt fun l => dn (le_antisymm ((gapD L g h l (ar.trans rx)).trans_eq dx) zero_le)
  have ns : ¬IsSupPt Ω (argD Ω x) r := by
    intro s
    obtain ⟨d,t⟩ := tailInfo L g le_rfl
    rw [ex] at d t
    obtain ⟨u,v,dv,hv,hd,_,e,l,_⟩ := (lemma_2_30 L (lvl_dvd 0 _) r1 d t
      ((one_lt_of_opow_self ea).trans ar)).mp s
    have er : ω ^ r = r := by
      rw [e]; exact ((thetaLim_epsilon_iff_Delta (m := 0) L dv hv hd).mpr (zero_le.trans_lt l)).1
    have lt : a+1 < r := by
      rcases (right_le_opow (a+1) one_lt_omega0).eq_or_lt with z | lt
      · have k := (isPrincipal_add_omega0_opow (a+1)) ar ((one_lt_of_opow_self ea).trans ar)
        exact (k.ne z).elim
      · exact lt
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr lt).ne er.symm
  refine ⟨x,g,la.trans_eq eq.symm,dx,G,N,f.trans eq.symm,fun B => ?_⟩
  rw [eq, lam, flat dx, cofRank, zetaDeg, ex, if_neg ns, dx, zero_add, logend, if_neg rn,
    lastSplit_eq ls]
  change a < log ω (ω ^ (a+1))
  rw [log_opow one_lt_omega0]; exact lt_add_one _

omit L in
private theorem bump {x k u : Ordinal.{0}} (hu : u < x) (hk : k < logend x) :
    ∃ r, u < r ∧ r < x ∧ ¬ IsPrincipal (· + ·) r ∧ k ≤ logend r := by
  have nx := (zero_le.trans_lt hu).ne'
  have s := lastSplit_spec nx
  have p := s.2.1
  have l : ω ^ k < (lastSplit x).2 := ((opow_lt_opow_iff_right one_lt_omega0).mpr hk).trans_eq (logEndPow nx)
  have t : u + ω ^ k + ω ^ k < x := by
    rw [add_assoc]
    rcases lt_or_ge u (lastSplit x).1 with lt | ge
    · exact (add_le_add_left lt.le _).trans_lt ((add_lt_add_right (p l l) _).trans_eq s.1.symm)
    · have j := Ordinal.add_sub_cancel_of_le ge
      have v : u - (lastSplit x).1 < (lastSplit x).2 := (add_lt_add_iff_left _).mp
        (by rw [j, ← s.1]; exact hu)
      rw [← j, add_assoc]; exact (add_lt_add_right (p v (p l l)) _).trans_eq s.1.symm
  have a := opow_pos k omega0_pos
  refine ⟨_, (lt_add_of_pos_right u a).trans (lt_add_of_pos_right _ a), t,
    not_principal_add (zero_le.trans_lt (lt_add_of_pos_right u a)).ne' a.ne' le_add_self, ?_⟩
  rw [logend_add a.ne']
  have v : IsLastSplit 0 (ω ^ k) (ω ^ k) :=
    ⟨(zero_add _).symm, isPrincipal_add_omega0_opow _, a.ne', dvd_zero _⟩
  simp only [logend, if_neg a.ne', lastSplit_eq v, log_opow one_lt_omega0, le_refl]

private theorem makePoint {x D r k} (h : IsTheta0 Ω x) (dv : Ω 1 ∣ D)
    (t : TRestr Ω x D) (lt : D+r < arg0 Ω x) (hr : r < x)
    (np : ¬IsPrincipal (· + ·) r) (lk : k ≤ logend r) :
    ∃ y, IsTheta0 Ω y ∧ r < y ∧ y < x ∧ argD Ω y = D ∧ D+k ≤ cofRank Ω y := by
  have r1 := hr.trans h.2.2.2
  have d := lt.trans (h.spec L).1
  have l := (starLim_add_low L (TLim_mono L t.1 1 (by decide)) r1).trans_lt (max_lt t.2 hr)
  have b := (thetaLim_lt_thetaLim_iff (m := 0) L d (h.spec L).1).mpr
    (.inl ⟨lt,l.trans_eq (h.spec L).2.2.symm⟩)
  rw [(h.spec L).2.2] at b
  have g := isTheta0_of_lt_oneInf L (thetaLim_principal L _ _) (Omega_le_thetaLim L _ _) (b.trans (infBound L h))
  have de : argD Ω (thetaLim Ω 0 (D+r)) = D := by
    unfold argD; rw [arg0_thetaLim L d]; exact (lvl_split0 L dv r1).1
  have ee : argE Ω (thetaLim Ω 0 (D+r)) = r := by
    unfold argE; rw [arg0_thetaLim L d]; exact (lvl_split0 L dv r1).2
  refine ⟨_,g,lt_thetaLim_add L dv r1 d,b,de,?_⟩
  rw [cofRank,zetaDeg,de,ee,if_neg (fun s => np (IsSupPt.principal L dv r1 d s))]
  exact add_le_add_right lk _

#print axioms bar_rank_ge
#print axioms bar_rank_lt
#print axioms lambdaOp_raise
#print axioms bar_lambda_eps_ge
#print axioms bar_lambda_eps_lt
#print axioms bar_lambda_ge
#print axioms bar_lambda_lt
#print axioms bar_trans
#print axioms fineLoc_trans
#print axioms bar_lambda_counterexample
end LogicUnity.CrossRepo.Wilken2021

