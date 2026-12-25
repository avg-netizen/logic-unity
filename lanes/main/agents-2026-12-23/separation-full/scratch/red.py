import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=R+'lean/LogicUnity/CrossRepo/'
D=R+'lanes/main/agents-2026-12-23/separation-full/scratch/'
g=open(C+'RoadWeakBaseGtsRed.lean').read()
g=g[g.index('/-! ### The cuts allowed below a bound -/'):g.index('/-! ### No derivation of the empty sequent -/')]
def decl(t): return re.findall(r"^(?:@\[simp\] )?(?:private |noncomputable )?(?:theorem|def|abbrev) ([\w'.₀]+)",t,re.M)
# the names that this system has anew
new=set()
for f in ['RoadWeakBaseSepFDrv','RoadWeakBaseSepFSum','RoadWeakBaseSepFTre','RoadWeakBaseSepFFal']: new|=set(decl(open(D+f+'.lean').read()))
new|=set(re.search(r'export LogicUnity.CrossRepo.WeakBase.Ras \((.*?)\)',open(D+'RoadWeakBaseSepFSum.lean').read(),re.S).group(1).split())
old=set()
for f in ['Drv','Sum','Tre','Dv','Fml','Trm']: old|=set(decl(open(C+'RoadWeakBaseGts%s.lean'%f).read()))
new&=old; new-={'up','L1'}
L=g.split('\n'); ch=[]; cur=[]; prev=False; doc=False
start=re.compile(r'(/--|theorem|noncomputable def|def|@\[simp\]|open Classical in|set_option|/-!|section|end|variable)')
for l in L:
    if start.match(l) and not prev: ch.append(cur); cur=[]
    cur.append(l)
    prev=bool(re.match(r'(/--|open Classical in|set_option)',l))
ch.append(cur)
out=[]; skipped=[]
for c in ch:
    t='\n'.join(c).rstrip()
    if not t.strip(): continue
    if t.startswith('/-!'): out.append('\n'+t+'\n'); continue
    n=decl(t)
    if not n: out.append(t); continue
    if set(re.findall(r"[\w'₀]+",re.sub(r'/--.*?-/','',t,flags=re.S)))&new: out.append(t); new.add(n[0])
    else: skipped.append(n[0])
s='\n'.join(out)
print('reused from Gts:',' '.join(skipped))
def rp(a,b,k=1):
    global s
    assert s.count(a)==k,(a,s.count(a)); s=s.replace(a,b)
s=re.sub(r'\n/-! ### The cuts allowed below a bound -/\n+(section\nvariable[^\n]*\nend\n)?','\n',s)
rp("else if hd x = L 5 then Gtz.tri (L 2) (ng (q1 x)) (q2 x)\n","""else if hd x = L 5 then Gtz.tri (L 2) (ng (q1 x)) (q2 x)
  else if hd x = L 6 then Gtz.tri (L 3) 0 0 else if hd x = L 7 then Gtz.tri (L 1) (HF (q5 x) (q1 (q4 x)) (q1 x)) 0 else if hd x = L 8 then Gtz.tri (L 2) (OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)) (if Lam (q2 x) (q1 x) then 1 else 0)
  else if hd x = L 9 then Gtz.tri (L 1) (NL (q1 x) (q2 x) (q3 x)) 0
""")
rp("unfold hdrT Gtz.tri; ddd [","unfold hdrT Gtz.tri; ddd [fn_HF.app3, fn_OF.app4, fn_NL.app3, sig_Lam.ap2, ")
i=s.index('open Classical in\ntheorem hdr_K')
s=s[:i]+'''theorem hdr_T (n : 𝔐.N) : hdr (sT d ρ n) = Gtz.tri (L 3) 0 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_W (n : 𝔐.N) : hdr (sW d ρ n) = Gtz.tri (L 1) (HF ρ (q1 d) n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
theorem hdr_U (n m : 𝔐.N) : hdr (sU d ρ n m) = Gtz.tri (L 2) (OF ρ (q1 d) n m) (if Lam m n then 1 else 0) := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_N (m n : 𝔐.N) : hdr (sN ρ m n) = Gtz.tri (L 1) (NL ρ m n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
'''+s[i:]
rp("sL (q4 d) (upd ρ (fX (q2 d)) m) else sL (q4 d) ρ","sL (q4 d) (upd ρ (fX (q2 d)) m) else if hd d = L 12 then sT d ρ (p1 (ev ρ (q3 d))) else sL (q4 d) ρ")
rp("else if hd x = L 5 then sI (Sub (q1 x) (q2 x))\n","""else if hd x = L 5 then sI (Sub (q1 x) (q2 x))
  else if hd x = L 6 then sK (HF (q5 x) (q1 (q4 x)) (q1 x)) (sW (q4 x) (q5 x) (q1 x)) (sL (q4 (q4 x)) (upd (q5 x) (fv (q2 (q4 x))) (q1 x))) else if hd x = L 7 then sU (q4 x) (q5 x) (q1 x) m
  else if hd x = L 8 then (if Lam (q2 x) (q1 x) then sT (q4 x) (q5 x) (q2 x) else sN (q5 x) (q2 x) (q1 x)) else if hd x = L 9 then fq (q1 x) (q2 x) (q3 x) m
""")
rp("theorem ch_ex :","theorem ch_ex :")
rp("(by unfold chT; ddd [","(by unfold chT upd; ddd [fn_HF.app3, fn_fq.app4, sig_Lam.ap2, ")
i=s.index('open Classical in\ntheorem ch_ex'); s=s[:i]+'set_option maxHeartbeats 2000000 in\n'+s[i:]
i=s.index('open Classical in\ntheorem ch_K')
s=s[:i]+'''theorem ch_T (n : 𝔐.N) : ch m (sT d ρ n) = sK (HF ρ (q1 d) n) (sW d ρ n) (sL (q4 d) (upd ρ (fv (q2 d)) n)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_W (n : 𝔐.N) : ch m (sW d ρ n) = sU d ρ n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_U (n m' : 𝔐.N) : ch m (sU d ρ n m') = if Lam m' n then sT d ρ m' else sN ρ m' n := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_N (m' n : 𝔐.N) : ch m (sN ρ m' n) = fq ρ m' n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
'''+s[i:]
i=s.index('/-- **The step at a leaf.** -/')
s=s[:i]+'''/-- **The step at the three nodes for transfinite induction.** -/
theorem step_ti {A a t f ρ n : 𝔐.N} (h : Der (dTi A a t f)) (m X : 𝔐.N) :
    (StH false (sT (dTi A a t f) ρ n) ∧ (¬ kd (sT (dTi A a t f) ρ n) = L 0 → StC false (sT (dTi A a t f) ρ n) m X (ch m (sT (dTi A a t f) ρ n)))) ∧
    (StH false (sW (dTi A a t f) ρ n) ∧ (¬ kd (sW (dTi A a t f) ρ n) = L 0 → StC false (sW (dTi A a t f) ρ n) m X (ch m (sW (dTi A a t f) ρ n)))) ∧
    ∀ m', StH false (sU (dTi A a t f) ρ n m') ∧ (¬ kd (sU (dTi A a t f) ρ n m') = L 0 → StC false (sU (dTi A a t f) ρ n m') m X (ch m (sU (dTi A a t f) ρ n m'))) := by
  classical
  obtain ⟨-, -, hf, hA, fr⟩ := der_ti.mp h
  have o := (vn_dO f hf).1
  have n21 : ¬ (L 2 : 𝔐.N) = L 1 := one_ne' (by norm_num)
  refine ⟨?_, ?_, fun m' => ?_⟩
  · obtain ⟨H1, -, -⟩ := hdr_tri (hdr_T (d := dTi A a t f) (ρ := ρ) n)
    rw [ch_T, q1_dn, q2_dn, q4_dn]
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨.inr rfl, gd_W.mpr h, gd_L.mpr hf⟩, by rw [tO_K, tO_W, tO_L, tO_T]; exact tT_cut o n, ?_, fun k => .inl ?_⟩⟩
    · rw [tb_K, tb_W, tb_L, tb_T, dh_ti, show rk' false (HF ρ A n) = Gts.up (Gts.up (sh A)) from sh_HF _ _ _]
      exact max_le (max_le le_rfl (le_max_left _ _)) (le_max_right _ _)
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · obtain ⟨f1, k⟩ := in_W.mp k; exact in_T.mpr ⟨f1, .inl (k.resolve_right c)⟩
      · have u : ev (upd ρ (fv a) n) (fv a) = cst n := by rw [ev_fv, get_same]
        have q := ev_upd (ρ := ρ) (m := n) A hA
        obtain ⟨f1, Y, y, rfl⟩ := in_L.mp k
        by_cases c1 : Y = ng (hyp A (fv a))
        · exact absurd (by rw [c1, ev_ng, ev_hyp u, HF, HF, q, ev_LC]) c
        by_cases c2 : Y = ins false (fv a) 0 A
        · exact in_T.mpr ⟨f1, .inr (by rw [c2, ev_ins u, q])⟩
        · exact in_T.mpr ⟨f1, .inl ⟨Y, mem_tt.mpr ⟨y, c1, c2⟩, ev_upd Y (fr Y y c1 c2)⟩⟩
  · have H := hdr_W (d := dTi A a t f) (ρ := ρ) n
    rw [q1_dn] at H
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    rw [ch_W]
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cj_HF _ _ _, by rw [H2]; exact in_W.mpr ⟨cj_nfls (.inl (cj_HF _ _ _)), .inr rfl⟩⟩), fun _ => ⟨gd_U.mpr h, by rw [tO_U, tO_W]; exact tU_lt o n m, by rw [tb_U, tb_W], fun k => ?_⟩⟩
    obtain ⟨f1, k | k⟩ := in_U.mp k
    · exact .inl (in_W.mpr ⟨f1, .inl k⟩)
    · exact .inr ⟨by rw [H1]; exact one_ne' (by norm_num), by rw [Adf, H1, H2, if_pos rfl, sub_HF, k]⟩
  · have H := hdr_U (d := dTi A a t f) (ρ := ρ) n m'
    rw [q1_dn] at H
    obtain ⟨H1, H2, H3⟩ := hdr_tri H
    have nz : ¬ kd (sU (dTi A a t f) ρ n m') = L 3 := by rw [H1]; exact one_ne' (by norm_num)
    rw [ch_U]
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; exact dj_OF _ _ _ _, by rw [H2]; exact in_U.mpr ⟨cj_nfls (.inr (dj_OF _ _ _ _)), .inr rfl⟩⟩)), fun _ => ?_⟩
    by_cases c : Lam m' n
    · rw [if_pos c] at H3 ⊢
      refine ⟨gd_T.mpr h, by rw [tO_U, tU, if_pos c, tO_T]; exact lt_vS (vn_tT o m').1, by rw [tb_T, tb_U], fun k => ?_⟩
      obtain ⟨f1, k | k⟩ := in_T.mp k
      · exact .inl (in_U.mpr ⟨f1, .inl k⟩)
      · exact .inr ⟨nz, by rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, OF, sub_Or, if_neg one_ne, k]⟩
    · rw [if_neg c] at H3 ⊢
      refine ⟨gd_N.mpr c, by rw [tO_U, tU, if_neg c, tO_N]; exact lt_vS vn_GG, by rw [tb_N]; exact zero_le, fun k => .inr ⟨nz, ?_⟩⟩
      rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, OF, sub_Or, if_pos rfl, (in_N.mp k).2]
/-- **The step at a true ¬Λ(m,n)**: the premise number k is the tree for ¬θ(k,m,n). -/
theorem step_N {m' n : 𝔐.N} (h : ¬ Lam m' n) (ρ m X : 𝔐.N) : StH false (sN ρ m' n) ∧ (¬ kd (sN ρ m' n) = L 0 → StC false (sN ρ m' n) m X (ch m (sN ρ m' n))) := by
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_N (ρ := ρ) m' n)
  obtain ⟨a, b, c, e⟩ := fq_spec h ρ m X
  rw [ch_N]
  refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact NL_cj _ _ _, by rw [H2]; exact in_N.mpr ⟨cj_nfls (.inl (NL_cj _ _ _)), rfl⟩⟩), fun _ => ⟨a, by rw [tO_N]; exact e, by rw [c]; exact zero_le, fun k => .inr ⟨by rw [H1]; exact one_ne' (by norm_num), ?_⟩⟩⟩
  rw [Adf, if_pos H1, H2]; exact b k

'''+s[i:]
rp("⟨F, a, e, rfl⟩ <;>\n    simp only [hdL","⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;>\n    simp only [hdL")
rp("ev_ins (by rw [ev_fX, get_same]), ev_upd F hA]\n","""ev_ins (by rw [ev_fX, get_same]), ev_upd F hA]
  · -- transfinite induction: the node for the value v of t
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨-, ht, he, -⟩ := der_ti.mp h
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    rw [hv, p1_cst]
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_T.mpr h, by rw [tO_T, tO_L, dO_ti]; exact tT_D (vn_dO e he).1 v, by rw [tb_T, tb_L], fun k => .inl ?_⟩⟩
    obtain ⟨f1, ⟨Y, y, k⟩ | k⟩ := in_T.mp k
    · exact in_L.mpr ⟨f1, Y, need_ti.mpr (.inr (mem_tt.mp y)), k⟩
    · exact in_L.mpr ⟨f1, _, need_ti.mpr (.inl rfl), by rw [k, ev_ins hv]⟩
""")
rp("sig_StC]) ?_ ?_ ?_ E ?_ ?_","sig_StC]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_")
rp("exact step_J h c c' m X\n","exact step_J h c c' m X\n    · rintro rfl A a t f ρ n h m X; exact step_ti h m X\n    · rintro rfl ρ m' n h m X; exact step_N h ρ m X\n")
head='''import RoadWeakBaseSepFFal
import LogicUnity.CrossRepo.RoadWeakBaseGtsRed

/-!
# WEAK BASE, the system S with transfinite induction along all canonical codes: the reduction, in every model of RCA₀

`RoadWeakBaseGtsRed` for the system of `RoadWeakBaseSepFDrv`, with the same names, in the namespace `Gts.SepF`.
* **`step_ti`**: the step at the three nodes for transfinite induction. `sT d ρ n` (Γ, A(n)) is the cut of `sW d ρ n` and of the premise with n for its variable; `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))) has the premises `sU d ρ n m`;
  `sU d ρ n m` (Γ, Λ(m,n) → A(m)) has the premise `sT d ρ m` if Λ(m,n), and otherwise `sN ρ m n`. **`step_N`**: the premises of `sN ρ m n` (¬Λ(m,n)) are the trees `fq` of `RoadWeakBaseSepFFal`.
* `step_L`: at a leaf `dTi A a t e` the next tree is `sT d ρ v` for the value v of t.
* **`step`**, **`step_empty`**: as there; the heights are sums in M.
* **`con_of_mo`: if no sequence in M descends, then there is no d with `Der d` and `need d = 0`.** The hypothesis is the statement of `Uni.tru_moSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Lam HF OF NL fq

'''
tail='''
/-! ### No derivation of the empty sequent -/

/-- **If no sequence in M descends, then no derivation of S with transfinite induction along all canonical codes has the empty end sequent**, in every model of RCA₀. -/
theorem con_of_mo (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Swo.Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  -- the lower tree at the start: `sE` over `sR` taken dh d times
  have gd : Gd false (sL d 0) := gd_L.mpr hd
  have r X := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (sE (Rn (sL d 0) (dh d)))
  have p (n : 𝔐.N) : ∀ X, Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0 := by
    refine strong2 (R := fun n X => Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨gd_E.mpr ⟨(r 0).1, b⟩, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp ((r X).2.1.mp (in_E.mp k)); rw [h0] at m; exact mem_nil m, tb_E⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  -- the height s of a tree as the element ⟨0; 0, 0; s⟩ of M
  have f : IsFun (relSet fun n y : 𝔐.N => y = uS (tO (F n))) := ⟨relSet_mem (by unfold uS; rdd [Fn.mv, fn_tO.app1, hF.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : 𝔐.N) : f.val n = uS (tO (F n)) := (mem_relSet (R := fun n y : 𝔐.N => y = uS (tO (F n)))).mp (f.pair_val n)
  refine w ⟨_, f, fun n => by rw [v]; exact mo_uS.mpr (vn_tO _ (p n 0).1).1, fun n => ?_⟩
  rw [v, v, Fs, cE_uS]; exact (step_empty (p n 0).1 (fun X => (p n X).2.1) (p n 0).2.2).2.2.2
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.con_of_mo
'''
s=re.sub(r'(?<![\w.])up\b(?=[ \]])','Gts.up',s)
open(D+'RoadWeakBaseSepFRed.lean','w').write(head+s.strip()+'\n'+tail)
