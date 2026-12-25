from lib import *
# --- Lemma 5 in the kinds 0 and 1
s=T('RoadWeakBaseCovUpEndDn')
s.head('''import LogicUnity.CrossRepo.RoadWeakBaseGamUpNm

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: Lemma 5 in the kinds 0 and 1

After `nt-order/PROOF.md`, section 4, Lemma 5, for the names of `RoadWeakBaseGamUpBoxDef`. In every model of RCA₀. Made from `RoadWeakBaseCovUpEndDn`.
* `Low W s`: Lemma 5 for the term s at W and at the names in its places.
* `New u b b'`: what a new box b' for the old box b satisfies: with as many free places its member is smaller, or it has fewer free places; its parts are below u; its places hold good names. **`nx_new`**: the boxes that replace the first box with t are such boxes.
* `Dn u l R R'`: how the sums change: A_l gets smaller, those above stay, those below keep their members below u. **`down_sum`**.
* **`V_down`**: so V(W/t) < V(W), and W/t is good, if W is of the kinds 0 or 1, or l = 3. **`down01`**: Lemma 5 for these W and t = g x, h x y, f x y z, k(x,b), if it holds for the parts of t.

Not here: kind 2 with l < 3; the quotient by c; the induction on t; the first step.
-/

''')
s.t=s.t.replace(' (S : LS 𝔐)\nopen',' [LS 𝔐]\nopen')
s.common()
if 'variable {S} ' in s.t: s.r('variable {S} ','variable ')
s.r('open NxE.Clo (lP L0)\n',''); s.t=s.t.replace('Lemma 6','Lemma 5')
s.t=s.t.replace('lP t','t1 t').replace('NxE.Clo.Lb (t2 t)','Lab (t2 t)')
s.r("(Wob.ins (at' (LS.v (t2 b))) (Wob.ins (at' (nu (t3 b))) 0))","(Wob.ins (at' (LS.v (t2 b))) 0)")
s.r('kb (p + 1) (t2 b) (t3 b)','kb (p + 1) (t2 b)',3)
s.r('k[p; L, d] with p','k[p; L] with p')
s.r('simp only [Hb, j\', kb, t1_node, t2_node, t3_node]','simp only [Hb, j\', kb, t1_node, t2_node]',2)
s.cut('/-- k[p; L, d] with L or d replaced. -/','/-- **The boxes that replace','''/-- k[p; L] with L replaced. -/
theorem nwL {L' : 𝔐.N} (hb : Hb b) (bd : Bd (mS V b) u) (j : lb b = 1) (ok : LS.ok L') (l : cE (LS.v L') (LS.v (t2 b)) = .lt) : New u b (kb (t1 b) L') := by
  have j' : lb (kb (t1 b) L') = 1 := by rw [kb, lb_node]
  rw [mS_k j, ad_bd, bd_ins, cT_lt] at bd
  rw [New, fb_k j, fb_k j', mB, mB, cE_gE, mS_k j, mS_k j']
  simp only [Hb, j', kb, t1_node, t2_node]
  refine ⟨.inl ⟨trivial, ?_⟩, ad_bd.mpr ⟨bd.1, bd_ins.mpr ⟨cT_lt.mpr (cE_lt_trans l bd.2.1), bd_nil _⟩⟩, hb.1, fun h => absurd (lb_node _ _ _ _) h, fun h => absurd (lb_node _ _ _ _) h, fun _ => ok⟩
  rw [ad_cmp]; exact ins_lt (cT_lt.mpr l) _

''')
s.r(' (c : ¬ (lb t = 1 ∧ K2 W ∧ t1 b = 0))','')
s.r('⟨e, ⟨j, m, mL, dL⟩ | ⟨j, m1, m2, m3⟩⟩ := g','⟨e, ⟨j, m, mL⟩ | ⟨j, m1, m2, m3⟩⟩ := g')
s.cut('    rw [nx, if_pos j, if_neg fun h => c ⟨j, h⟩, e1]','  · obtain ⟨lo1, lo2, lo3⟩ := h\' j','''    rw [nx, if_pos j, e1]
    refine ⟨[kb (t1 b) (LS.quo (t2 t) (t2 b)), kb (p + 1) (t2 b)], rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact nwL hb bd jb (LS.ok_quo _ _ hL ok mL) (LS.val_lt _ _ hL ok mL)
    · exact nwp hb bd n l1 jb l2
''')
s.r(' (c : lb t = 1 → ¬ K2 W)',''); s.r('nx_new hb bm g (fun ⟨h, k, _⟩ => c h k) h1 h2','nx_new hb bm g h1 h2')
s.r('for t not c and not n','for t not c'); s.r(' (tn : t ≠ atom 0)','')
s.r('tail_ex t0 tc tn W','tail_ex t0 tc W'); s.r('down_sum T (fun _ k => c.elim (A_mb (by omega) fb_bf W k.1) (A_mb (by omega) fb_bh W k.2.1)) h1','down_sum T h1')
s.save('RoadWeakBaseGamUpDn')
