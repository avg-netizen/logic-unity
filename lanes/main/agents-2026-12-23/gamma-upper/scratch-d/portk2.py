from lib import *
s=T('RoadWeakBaseCovUpEndK2')
s.head('''import LogicUnity.CrossRepo.RoadWeakBaseGamUpHit

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: Lemma 5 in kind 2, and for all terms

After `nt-order/PROOF.md`, section 4, Lemma 5, for the names of `RoadWeakBaseGamUpBoxDef`. In every model of RCA₀. Made from `RoadWeakBaseCovUpEndK2`.
* `qv_e`, `qv_m`, `qv_p`: the number q of kind 2.
* **`down2`**: Lemma 5 for W of kind 2 and t = g x, h x y, f x y z, k(x,b), if it holds for the parts of t.
* **`down_all`**: Lemma 5: for each term t of `ntSent` and each good name W with t in S(W): V(W/t) < V(W), and W/t is good.
-/

''')
s.t=s.t.replace(' (S : LS 𝔐)\nopen',' [LS 𝔐]\nopen')
s.common(); s.t=s.t.replace('Lemma 6','Lemma 5')
s.r('open NxE.Clo (Kl lP L0 lP_Kl t2_Kl lt_Kl)\n','open Cup (sc sc_inj I)\nopen Ntg (gam)\n')
s.r('less qm qp qm_lt qp_lt qp_qm qm_ell','less qm qp qm_lt qp_lt qp_qm')
s.r('qv W = Cml.ell','qv W = gam'); s.r('(Cml.ell : 𝔐.N)','(gam : 𝔐.N)',2)
s.r('theorem lb_bf :','theorem lb_bf\' :') if False else None
s.r(' (tn : t ≠ atom 0) (hl : lb t ≠ sc 4 ∧ lb t ≠ sc 5)',' (hl : lb t ≠ sc 4)')
s.t=s.t.replace('lP t','t1 t').replace('NxE.Clo.Lb (t2 t)','Lab (t2 t)')
s.cut('\n    (h3 : lb t = 1 → t2 t',' : cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W) := by\n  classical')
s.r('obtain ⟨⟨mc, mn, kk⟩, c2, ⟨ck, mk⟩, cg⟩ := o2\n  have mf := kk.1\n  have mh := kk.2.1\n','obtain ⟨⟨mc, mf, mh⟩, c2, ⟨ck, mk⟩, cg⟩ := o2\n')
s.r('tail_ex t0 tc tn W','tail_ex t0 tc W')
s.r('kb 0 (LS.quo (t2 t) L) 0','kb 0 (LS.quo (t2 t) L)')
s.r('hl.1 (by','hl (by'); s.cut("  have mn' : Mb nn W'",'  have bA0')
s.r("Mb (kb 0 (pd (kL W')) 0) W'","Mb (kb 0 (pd (kL W'))) W'")
s.r("⟨⟨mc', mn', mf', mh', mn'⟩,","⟨⟨mc', mf', mh'⟩,")
s.r('k[∗; L, ∞]','k[∗; L]'); s.r('k_b x in the box','k(x,b) in the box')
s.r('⟨-, ⟨-, mq, mL, -⟩ | ⟨h, -⟩⟩ := g','⟨-, ⟨-, mq, mL⟩ | ⟨h, -⟩⟩ := g')
s.r('hd R₁ = kb 0 L 0 := (cnt_one fn_nk nk_ne fk (b := kb 0 L 0) ⟨lb_kb _ _ _,','hd R₁ = kb 0 L := (cnt_one fn_nk nk_ne fk (b := kb 0 L) ⟨lb_kb _ _,')
s.r('show t2 (kb 0 L 0) = L','show t2 (kb 0 L) = L')
s.cut('    -- the place of N','    have okq :=')
s.r("(kb (z' + 1) 0 0)","(kb (p + 1) L)",12) if s.t.count("(kb (z' + 1) 0 0)")==12 else s.sub(r"\(?kb \(z' \+ 1\) 0 0\)?",lambda m: m.group(0).replace("z'","p").replace(" 0 0"," L"))
s.t=s.t.replace("kb (z' + 1) 0 0","kb (p + 1) L")
s.t=s.t.replace('(pn_zero)','pn_zero')
s.r("rw [nx, if_pos j, if_pos ⟨kk, z⟩, eN, eb, hy0]; simp only [kb, t2_node, t3_node]","rw [nx, if_pos j, z, pl_zero, e1, eb, hy0]; simp only [kb, t2_node]")
s.t=s.t.replace("fb_kb'","fb_kb").replace("fb_node'","fb_node").replace("hb_kb'","hb_kb").replace("lb_kb _ _ _","lb_kb _ _")
s.r('v_E','LS.v_zero',2); s.r('LS.val_ell _ ok l','LS.val_gam _ ok l')
s.r("(he_cons).mpr ⟨hb_kb' (pn_zero) okq _, (he_cons).mpr ⟨hb_kb' ((pn_succ).mpr nz) LS.ok_zero _, rest.1⟩⟩" if False else "hb_kb pn_zero okq _","hb_kb pn_zero okq")
s.r("hb_kb (pn_succ.mpr nz) LS.ok_zero _","hb_kb (pn_succ.mpr np) ok")
s.r("exact lz) (v_low2 pos LS.ok_zero) (nu_low pos (V_ne W) _))","exact lp) (v_low2 pos ok))")
s.r('nx_new hb bm g (fun h => hk ⟨h.1, h.2.2⟩) h1 h2','nx_new hb bm g h1 h2')
s.r('exact qm_ell qell','exact qm_gam qell')
s.cut('/-- **Lemma 5**: for each term t of `Cq`','end LogicUnity','''/-- **Lemma 5**: for each term t of `ntSent` and each good name W with t in S(W): V(W/t) < V(W), and W/t is good. -/
theorem down_all (t W : 𝔐.N) (ht' : Nt t) (m : Q t W ≠ 0) (n : Nm W) : cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W) := by
  revert ht' m n
  refine strong2 (R := fun t W => Nt t → Q t W ≠ 0 → Nm W → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W))
    (.imp (sig_nt.ap1 (.var 0)) (.imp (Fn.eqF fn_Q (.const _)).not (.imp (sig_nm.ap1 (.var 1)) (.and ((ofn_cE.app2 (fn_V.app1 fn_qq) (fn_V.app1 (.var 1))).sig .lt) (sig_nm.ap1 fn_qq)))))
    (fun t ih W ht' m n => ?_) t W
  by_cases tc : t = cc
  · rw [tc] at m ⊢; rw [Q_cc] at m; rw [qq_cc m]; exact down_c m
  have low {s : 𝔐.N} (l : s < t) (hs : Nt s) : Low W s := ⟨nt_ne hs, fun a pa mm => ih s l _ hs mm (nm_pl n pa)⟩
  have t0 := nt_ne ht'
  have h1 : lb t = 1 → Low W (t1 t) ∧ Lab (t2 t) := by
    rcases nt_shape ht' with h | ⟨j, x, y, z, h, j1, -⟩ | ⟨x, b, h, hb, hx⟩
    · exact absurd h tc
    · intro h'; rw [h, lb_node] at h'; exact absurd h' j1
    · intro _; have l := lt_kk x b
      rw [← h] at l; rw [h, t1_kk, t2_kk]; exact ⟨low l hx, hb⟩
  have h2 : lb t ≠ 1 → Low W (t1 t) ∧ Low W (t2 t) ∧ Low W (t3 t) := by
    rcases nt_shape ht' with h | ⟨j, x, y, z, h, -, -, -, -, hx, hy, hz⟩ | ⟨x, b, h, -⟩
    · exact absurd h tc
    · intro _; have l := lt_node j x y z
      rw [← h] at l; rw [h, t1_node, t2_node, t3_node]; exact ⟨low l.1 hx, low l.2.1 hy, low l.2.2 hz⟩
    · intro h'; exact absurd (by rw [h, lb_kk]) h'
  by_cases c : A 3 W = 0 ∨ A 2 W = 0
  · exact down01 t0 tc n c m h1 h2
  push Not at c
  exact down2 t0 tc (lb_t ht' tc) n c.1 c.2 m h1 h2

''')
s.save('RoadWeakBaseGamUpK2')
