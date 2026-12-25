import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
S=R+'lanes/main/agents-2026-12-23/separation-lean/scratch/'
s=open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseGtzRed.lean').read()
s=s[s.index('/-! ### The last rule -/'):s.index('end LogicUnity.CrossRepo.WeakBase.Gtz')]
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
# generic parts kept from Gtz
i=s.index('/-- Three numbers as one. -/'); j=s.index('open Classical in\n/-- The last rule at a leaf. -/'); s=s[:i]+s[j:]
i=s.index('/-- Recursion on T with a second argument'); j=s.index('open Classical in\ntheorem chn_ex'); s=s[:i]+s[j:]
i=s.index('/-- Iteration of a function of the model. -/'); j=s.index('/-- **If no sequence of notations below'); s=s[:i]+s[j:]
i=s.index("theorem one_ne' "); j=s.index('/-- **The step**: the last'); s=s[:i]+s[j:]
s=re.sub(r"om \(([^()]*(?:\([^()]*\)[^()]*)*)\) 0 0",r"ow (\1)",s)
s=re.sub(r'\bNF\b','NFW',s); s=re.sub(r'\bnf_zero\b','nfw_zero',s); s=re.sub(r'\bnLt\b','NxE.nLt',s); s=re.sub(r'\bsig_nLt\b','NxE.sig_nLt',s)
s=re.sub(r"(?<![\w.'])ns(?![\w'])",'Sep.ns',s)
# header
r("noncomputable def hdrT (H","""/-- The last rule at the nodes for TI. -/
noncomputable def hdN (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then tri (L 3) 0 0 else if hd x = L 7 then tri (L 1) (HF (q5 x) (q1 (q4 x)) (q1 x)) 0
  else if hd x = L 8 then tri (L 2) (OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)) (if Lam (q2 x) (q1 x) then 1 else 0) else tri (L 1) (NL (q1 x) (q2 x) (q3 x)) 0
open Classical in
theorem fn_hdN : Fn fun v : Fin 1 → 𝔐.N => hdN (v 0) := by
  have h : Fn fun v : Fin 1 → 𝔐.N => (if Lam (q2 (v 0)) (q1 (v 0)) then (1 : 𝔐.N) else 0) := .ite (sig_Lam.ap2 (by ddd) (by ddd)) (.const _) (.const _)
  unfold hdN tri; ddd [fn_HF.app3, fn_OF.app4, fn_NL.app3, h]
/-- x is one of these nodes. -/
def TN (x : 𝔐.N) : Prop := hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 ∨ hd x = L 9
theorem sig_TN {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) : Sig0 𝔐 fun v => TN (F v) := by unfold TN; ddd
open Classical in
noncomputable def hdrT (H""")
r("  if hd x = L 0 then hdL (q4 x) (q5 x) else if","  if TN x then hdN x else if hd x = L 0 then hdL (q4 x) (q5 x) else if")
r("unfold hdrT tri; ddd [sig_hit,","unfold hdrT tri; ddd [sig_TN, fn_hdN.app1, sig_hit,")
r("theorem hdr_L : hdr (sL d ρ) = hdL d ρ := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp","""theorem hdr_L : hdr (sL d ρ) = hdL d ρ := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN]
theorem hdr_TT (n : 𝔐.N) : hdr (sT d ρ n) = tri (L 3) 0 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
theorem hdr_W (n : 𝔐.N) : hdr (sW d ρ n) = tri (L 1) (HF ρ (q1 d) n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
open Classical in
theorem hdr_U (n m : 𝔐.N) : hdr (sU d ρ n m) = tri (L 2) (OF ρ (q1 d) n m) (if Lam m n then 1 else 0) := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
theorem hdr_N (m n : 𝔐.N) : hdr (sN ρ m n) = tri (L 1) (NL ρ m n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]""")
r("hdrT]; simp [kd, hdr]","hdrT]; simp [TN, kd, hdr]")
r("hdrT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl","hdrT]; simp only [TN, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl")
# premises
r("(sL (q4 d) ρ) (sL (q5 d) ρ) else sL (q4 d) ρ\n","(sL (q4 d) ρ) (sL (q5 d) ρ) else if hd d = L 7 then sT d ρ (p1 (ev ρ (q3 d))) else sL (q4 d) ρ\n")
r("noncomputable def chT (H","""/-- The premises at the nodes for TI. -/
noncomputable def chN (m x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then sK (HF (q5 x) (q1 (q4 x)) (q1 x)) (sW (q4 x) (q5 x) (q1 x)) (sL (q4 (q4 x)) (upd (q5 x) (q2 (q4 x)) (q1 x))) else if hd x = L 7 then sU (q4 x) (q5 x) (q1 x) m
  else if hd x = L 8 then (if Lam (q2 x) (q1 x) then sT (q4 x) (q5 x) (q2 x) else sN (q5 x) (q2 x) (q1 x)) else fq (q1 x) (q2 x) (q3 x) m
open Classical in
theorem fn_chN : Fn fun v : Fin 2 → 𝔐.N => chN (v 0) (v 1) := by
  have h : Fn fun v : Fin 2 → 𝔐.N => (if Lam (q2 (v 1)) (q1 (v 1)) then sT (q4 (v 1)) (q5 (v 1)) (q2 (v 1)) else sN (q5 (v 1)) (q2 (v 1)) (q1 (v 1))) := .ite (sig_Lam.ap2 (by ddd) (by ddd)) (by ddd) (by ddd)
  unfold chN upd; ddd [fn_HF.app3, fn_fq.app4, h]
open Classical in
noncomputable def chT (H""")
r("  if hd x = L 0 then chL m (q4 x) (q5 x) else if","  if TN x then chN m x else if hd x = L 0 then chL m (q4 x) (q5 x) else if")
r("(by unfold chT; ddd [sig_hit,","(by unfold chT; ddd [sig_TN, fn_chN.app2, sig_hit,")
r("theorem ch_L : ch m (sL d ρ) = chL m d ρ := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp","""theorem ch_L : ch m (sL d ρ) = chL m d ρ := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN]
theorem ch_T (n : 𝔐.N) : ch m (sT d ρ n) = sK (HF ρ (q1 d) n) (sW d ρ n) (sL (q4 d) (upd ρ (q2 d) n)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
theorem ch_W (n : 𝔐.N) : ch m (sW d ρ n) = sU d ρ n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
open Classical in
theorem ch_U (n m' : 𝔐.N) : ch m (sU d ρ n m') = if Lam m' n then sT d ρ m' else sN ρ m' n := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
theorem ch_N (m' n : 𝔐.N) : ch m (sN ρ m' n) = fq ρ m' n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]""")
r("chT]; simp [ch]","chT]; simp [TN, ch]")
r("chT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl","chT]; simp only [TN, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl")
r("have w := lt_w o1.1 o2.1\n","have w := lt_w o1.1 o2.1 o1.2 o2.2\n")
# leaf
r("| ⟨C, e, f, rfl⟩ <;>\n    simp only [hdL","| ⟨C, e, f, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;>\n    simp only [hdL")
r("(ax_true (ρ := ρ) h)","(ax_true (ρ := ρ) (Gtz.der_ax.mpr (der_ax.mp h)))")
r("/-! ### The step at a tree -/\n","""  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ti.mp h).2.1
    have o := (nf_dO e (der_ti.mp h).2.2.1).1
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨gd_T.mpr h, by rw [tO_L, tO_T, dO_ti]; exact tT_lt v o (nf_dO e (der_ti.mp h).2.2.1).2, by rw [tg_L, tg_T], fun k => .inl ?_⟩
    obtain ⟨f, k⟩ := in_T.mp k
    refine in_L.mpr ⟨f, ?_⟩
    rcases k with ⟨Y, m, q⟩ | k
    · exact ⟨Y, need_ti.mpr (.inr (mem_Ga.mp m)), q⟩
    · exact ⟨Gtz.ins t 0 A, need_ti.mpr (.inl rfl), by rw [k, ev_ins hv]⟩

/-! ### The step at the nodes for transfinite induction -/

STEPTI
/-! ### The step at a tree -/
""")
r("rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, T, U, rfl⟩\n","""rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, T, U, rfl⟩ | ⟨A, a, t, d, ρ, n, hd, rfl | rfl | ⟨m', rfl⟩⟩ | ⟨ρ, m', n, rfl, k⟩
  rotate_left 3
  · exact step_T hd ρ n m X
  · exact step_W hd ρ n m X
  · exact step_U hd ρ n m' m X
  · exact step_N k ρ m X
""")
s=s.replace("**If no sequence of notations below ε₀ descends, then no derivation of PAT has the empty end sequent**","**If no sequence of notations of N descends, then no derivation of PAT with the rule TI along N₀ has the empty end sequent**").replace("pat_of_eps","con_of_next")
s=s.replace(':= rec_call (',':= Gtz.rec_call (').replace('iter_ex (','Gtz.iter_ex (')
s=re.sub(r"(?<![\w.`])ins(?![\w])",'Gtz.ins',s)
stepti='''section
variable {δ : 𝔐.N}
theorem pos_dK (h : NFW δ) (p : NxE.nLt 0 δ) : NFW (Sep.ns δ Ka) ∧ NxE.nLt 0 (Sep.ns δ Ka) := ⟨nf_ns h nf_Ka, pos_l h nf_Ka p⟩
/-- δ, 1 and K are below ω^(δ # K # x). -/
theorem lt_big {x : 𝔐.N} (h : NFW δ) (p : NxE.nLt 0 δ) (hx : NFW x) : NxE.nLt δ (ow (Sep.ns (Sep.ns δ Ka) x)) ∧ NxE.nLt one' (ow (Sep.ns (Sep.ns δ Ka) x)) ∧ NxE.nLt Ka (ow (Sep.ns (Sep.ns δ Ka) x)) := by
  obtain ⟨a, b⟩ := pos_dK h p
  have c := nf_ns a hx
  have le {y : 𝔐.N} (hy : NFW y) (l : NxE.nLt y (Sep.ns δ Ka)) : NxE.nLt y (Sep.ns (Sep.ns δ Ka) x) := by
    rw [show Sep.ns (Sep.ns δ Ka) x = Sep.ns x (Sep.ns δ Ka) from congrArg Subtype.val (NW.nadd_comm ⟨_, a⟩ ⟨x, hx⟩)]
    exact lt_of_lt_of_le (α := NW 𝔐) (a := ⟨y, hy⟩) (b := ⟨_, a⟩) (c := ⟨_, nf_ns hx a⟩) l (NW.le_nadd_right ⟨x, hx⟩ ⟨_, a⟩)
  exact ⟨lt_ow h c (le h (lt_pos' h nf_Ka (cW_left aA_ne))), w_lt nfw_zero c (le nfw_zero b), lt_ow nf_Ka c (le nf_Ka (lt_pos h nf_Ka p))⟩
theorem tT_low {x y : 𝔐.N} (h : NFW δ) (p : NxE.nLt 0 δ) (hx : NFW x) (hy : NFW y) (l : NxE.nLt x y) :
    NxE.nLt (Sep.ns (Sep.ns (ow (Sep.ns (Sep.ns δ Ka) x)) δ) one') (ow (Sep.ns (Sep.ns δ Ka) y)) := by
  have a := (pos_dK h p).1
  have c := nf_ns a hx
  have c' := nf_ns a hy
  obtain ⟨u, v, -⟩ := lt_big h p hy
  exact ns_w (nf_ns (nf_w c) h) nf_one' c' (ns_w (nf_w c) h c' (w_lt c c' (ns_r hx a hy l)) u) v
/-- The notation of `sT` is below that of the leaf. -/
theorem tT_lt (n : 𝔐.N) (h : NFW δ) (p : NxE.nLt 0 δ) : NxE.nLt (tT δ n) (ow (Sep.ns (Sep.ns δ Ka) Ka)) := by unfold tT tW; exact tT_low h p (nf_pos n).1 nf_Ka (nf_pos n).2
/-- The notation of `sU` is below that of `sW`. -/
theorem tU_lt (n m : 𝔐.N) (h : NFW δ) (p : NxE.nLt 0 δ) : NxE.nLt (tU δ n m) (tW δ n) := by
  have b := lt_big h p (nf_pos n).1
  have a := nf_ns (pos_dK h p).1 (nf_pos n).1
  unfold tU; split_ifs with c
  · have k : NxE.nLt (tT δ m) (tW δ n) := by unfold tT tW; exact tT_low h p (nf_pos m).1 (nf_pos n).1 (by rw [pos_eq c.1, pos_eq c.2.1]; exact c.2.2)
    unfold tW at k ⊢; exact ns_w (nf_tT m h).1 nf_one' a k b.2.1
  · unfold tW; exact ns_w nf_Ka nf_one' a b.2.2 b.2.1
end
'''
r("/-- **The step at a leaf.** -/",stepti.replace('\\','\\')+"/-- **The step at a leaf.** -/")
st='''section
variable {A a t d : 𝔐.N}
theorem cj_HF (ρ A n : 𝔐.N) : Cj (HF ρ A n) := by unfold HF; exact .inr (by simp)
theorem dj_OF (ρ A n m : 𝔐.N) : Dj (OF ρ A n m) := by unfold OF; exact .inl (by simp)
theorem sub_HF (ρ A n m : 𝔐.N) : Sub (HF ρ A n) m = OF ρ A n m := by unfold HF OF NL; rw [sub_Al, num_Or, num_ng]
/-- Γ, A(n). -/
theorem step_T (h : Der (dTi A a t d)) (ρ n m X : 𝔐.N) : StH (sT (dTi A a t d) ρ n) ∧ (¬ kd (sT (dTi A a t d) ρ n) = L 0 → StC (sT (dTi A a t d) ρ n) m X (ch m (sT (dTi A a t d) ρ n))) := by
  obtain ⟨-, -, hd, hA, fr⟩ := der_ti.mp h
  have o := nf_dO d hd
  obtain ⟨H1, -, -⟩ := hdr_tri (hdr_TT (d := dTi A a t d) (ρ := ρ) n)
  rw [ch_T, q1_dn, q2_dn, q4_dn]
  refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_W.mpr h, gd_L.mpr hd⟩, ?_, ?_, fun k => .inl (in_T.mpr ?_)⟩⟩
  · rw [tO_K, tO_W, tO_L, tO_T]; unfold tT; exact lt_one' (nf_ns (nf_tW n o.1) o.1)
  · rw [tg_K, tg_W, tg_L, tg_T, dg_ti, rk_HF (a := a)]; exact max_le (max_le le_rfl (le_max_left _ _)) (le_max_right _ _)
  · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
    · obtain ⟨f, k⟩ := in_W.mp k; exact ⟨f, .inl (k.resolve_right c)⟩
    · obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
      have u : ev (upd ρ a n) (fv a) = cst n := by rw [ev_fv, get_same]
      have q := ev_upd (ρ := ρ) (m := n) A hA
      refine ⟨f, ?_⟩
      by_cases c1 : Y = ng (hyp A (fv a))
      · refine absurd ?_ c
        rw [c1, ev_ng, ev_hyp u]; unfold HF; rw [q, ev_LC]
      by_cases c2 : Y = Gtz.ins (fv a) 0 A
      · exact .inr (by rw [c2, ev_ins u, q])
      · exact .inl ⟨Y, mem_Ga.mpr ⟨m, c1, c2⟩, ev_upd Y (fr Y m c1 c2)⟩
/-- Γ, ∀y(Λ(y,n) → A(y)). -/
theorem step_W (h : Der (dTi A a t d)) (ρ n m X : 𝔐.N) : StH (sW (dTi A a t d) ρ n) ∧ (¬ kd (sW (dTi A a t d) ρ n) = L 0 → StC (sW (dTi A a t d) ρ n) m X (ch m (sW (dTi A a t d) ρ n))) := by
  have o := nf_dO d (der_ti.mp h).2.2.1
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_W (d := dTi A a t d) (ρ := ρ) n)
  rw [q1_dn] at H2
  rw [ch_W]
  refine ⟨.inr (.inl ⟨H1, H2 ▸ cj_HF _ _ _, ?_⟩), fun _ => ⟨gd_U.mpr h, ?_, by rw [tg_U, tg_W], fun k => ?_⟩⟩
  · rw [H2]; exact in_W.mpr ⟨cj_nfls (.inl (cj_HF _ _ _)), .inr rfl⟩
  · have := tU_lt n m o.1 o.2; rw [tO_U, tO_W]; unfold tU at this; exact this
  · obtain ⟨f, k⟩ := in_U.mp k
    refine k.elim (fun k => .inl (in_W.mpr ⟨f, .inl k⟩)) fun k => .inr ⟨by rw [H1]; simp, ?_⟩
    rw [Adf, if_pos H1, H2, sub_HF, k]
/-- Γ, Λ(m,n) → A(m). -/
theorem step_U (h : Der (dTi A a t d)) (ρ n m' m X : 𝔐.N) : StH (sU (dTi A a t d) ρ n m') ∧ (¬ kd (sU (dTi A a t d) ρ n m') = L 0 → StC (sU (dTi A a t d) ρ n m') m X (ch m (sU (dTi A a t d) ρ n m'))) := by
  have o := nf_dO d (der_ti.mp h).2.2.1
  obtain ⟨H1, H2, H3⟩ := hdr_tri (hdr_U (d := dTi A a t d) (ρ := ρ) n m')
  rw [q1_dn] at H2
  have nz : ¬ kd (sU (dTi A a t d) ρ n m') = L 3 := by rw [H1]; simp
  have F : Adf m (sU (dTi A a t d) ρ n m') = Sub (OF ρ A n m') (open Classical in if Lam m' n then 1 else 0) := by rw [Adf, if_neg (by rw [H1]; simp), if_pos H1, H2, H3]
  rw [ch_U]
  refine ⟨.inr (.inr (.inl ⟨H1, H2 ▸ dj_OF _ _ _ _, ?_⟩)), fun _ => ?_⟩
  · rw [H2]; exact in_U.mpr ⟨cj_nfls (.inr (dj_OF _ _ _ _)), .inr rfl⟩
  by_cases c : Lam m' n
  · rw [if_pos c] at F ⊢
    refine ⟨gd_T.mpr h, by rw [tO_T, tO_U, if_pos c]; exact lt_one' (nf_tT m' o.1).1, by rw [tg_U, tg_T], fun k => ?_⟩
    obtain ⟨f, k⟩ := in_T.mp k
    refine k.elim (fun k => .inl (in_U.mpr ⟨f, .inl k⟩)) fun k => .inr ⟨nz, ?_⟩
    rw [F, k]; unfold OF; rw [sub_Or, if_neg one_ne]
  · rw [if_neg c] at F ⊢
    refine ⟨gd_N.mpr c, by rw [tO_N, tO_U, if_neg c]; exact lt_one' nf_Ka, by rw [tg_N]; exact zero_le, fun k => .inr ⟨nz, ?_⟩⟩
    rw [F, (in_N.mp k).2]; unfold OF; rw [sub_Or, if_pos rfl]
/-- ¬Λ(m,n). -/
theorem step_N {m' n : 𝔐.N} (h : ¬ Lam m' n) (ρ m X : 𝔐.N) : StH (sN ρ m' n) ∧ (¬ kd (sN ρ m' n) = L 0 → StC (sN ρ m' n) m X (ch m (sN ρ m' n))) := by
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_N (ρ := ρ) m' n)
  obtain ⟨a, b, c, e⟩ := fq_spec h ρ m X
  rw [ch_N]
  refine ⟨.inr (.inl ⟨H1, H2 ▸ NL_cj _ _ _, ?_⟩), fun _ => ⟨a, by rw [tO_N]; exact e, by rw [c]; exact zero_le, fun k => .inr ⟨by rw [H1]; simp, ?_⟩⟩⟩
  · rw [H2]; exact in_N.mpr ⟨cj_nfls (.inl (NL_cj _ _ _)), rfl⟩
  · rw [Adf, if_pos H1, H2]; exact b k
end
'''
r("STEPTI\n",st)
head='''import RoadWeakBaseSepFal

/-!
# WEAK BASE, transfinite induction below K, part 6: the reduction, in every model of RCA₀

`RoadWeakBaseGtzRed` for the system with the rule TI along N₀, with the same names.
* At a leaf `dTi A a t e` the next tree is `sT d ρ v` for the value v of t. `sT d ρ n` (Γ, A(n)) is the cut of `sW d ρ n` and of the premise with n for its variable; `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))) has the premises `sU d ρ n m`;
  `sU d ρ n m` (Γ, Λ(m,n) → A(m)) has the premise `sT d ρ m` if m is before n, and otherwise `sN ρ m n`, whose premises are the trees `fq` of `RoadWeakBaseSepFal`. `step_T`, `step_W`, `step_U`, `step_N`.
* **`step`**, **`step_empty`**: as there; the notations are those of N.
* **`con_of_next`**: if no sequence of notations of N descends, then there is no d with `Der d` and `need d = 0`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Sep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.NxE (NFW sig_nfw nfw_zero nfw_K aA aA_ne cW_left N0 sig_n0)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding HIDE
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A code has no other free variables than those of the codes put in. -/
theorem oc_cF {a : 𝔐.N} {n k : ℕ} (φ : Syn.Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ i j, ¬ Oc a (e i j)) → ¬ Oc a (Unprov.cF e d φ) ∧ ¬ Oc a (ng (Unprov.cF e d φ)) := by
  have T {n : ℕ} {e : Fin n → 𝔐.N} (h : ∀ i, ¬ Oc a (e i)) (t : Syn.Tm n) : ¬ Oc a (Unprov.cT e t) := by
    induction t with
    | var i => exact h i
    | zero | one => simp [Unprov.cT, Gtz.Std.oc_cst, Gtz.Std.oc_Sc]
    | add _ _ p q => simp [Unprov.cT, Gtz.Std.oc_Ad, p, q]
    | mul _ _ p q => simp [Unprov.cT, Gtz.Std.oc_Mu, p, q]
  induction φ with
  | eq s t => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, T (fun i => h i d)]
  | lt s t => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, Gtz.Std.oc_Al, Gtz.Std.oc_Ex, Gtz.Std.oc_Ad, Gtz.Std.oc_Sc, Gtz.Std.oc_bv, T (fun i => h i (d+1))]
  | mem => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, Gtz.Std.oc_cst]
  | not φ p => intro e d h; simp only [Unprov.cF, Unprov.ng_ng_cF]; exact (p h).symm
  | and φ ψ p q => intro e d h; simp [Unprov.cF, Gtz.Std.oc_An, Gtz.Std.oc_Or, p h, q h]
  | all φ p =>
    intro e d h
    have := p (e := Fin.cons (Unprov.bnd d) e) (d := d+1) fun i j => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => h i j) i
    simpa [Unprov.cF, Gtz.Std.oc_Al, Gtz.Std.oc_Ex] using this
  | allS φ p => intro e d h; exact p h
/-- The value of the code of Λ does not depend on the assignment. -/
theorem ev_LC {ρ a n : 𝔐.N} : ev (upd ρ a n) LC = ev ρ LC := by
  refine ev_upd _ ?_
  rw [LC]; exact (oc_cF lam fun i j => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => i.elim0) i) i).1

'''
# hide everything that is declared in Gtz drv/tre/red and is also declared in Sep
def decl(t): return set(re.findall(r"(?:theorem|def|abbrev) ([\w']+)",t))
seps=set()
for f in ['Drv','Sum','Tre','Fal']: seps|=decl(open(S+'RoadWeakBaseSep%s.lean'%f).read())
seps|=decl(s)
g=set()
for f in ['Drv','Tre','Red','Trm']: g|=decl(open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseGtz%s.lean'%f).read())
root=decl(open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseGtzTre.lean').read())
hide=sorted((seps&g)-{'max'})
s=s.replace("/-! ### Notations, on codes -/","")
open(S+'RoadWeakBaseSepRed.lean','w').write(head.replace('HIDE',' '.join(hide))+s+"end LogicUnity.CrossRepo.WeakBase.Sep\n#print axioms LogicUnity.CrossRepo.WeakBase.Sep.con_of_next\n")
