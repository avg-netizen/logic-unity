"""CovUpBoxDef -> GamUpBoxDef: no box n, no depth, no name N, no bound d; sets of labels as a class."""
import re
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(R+'RoadWeakBaseCovUpBoxDef.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
def cut(a,b,new=''):
    global s
    assert s.count(a)==1 and s.count(b)>=1,(s.count(a),s.count(b),a[:60],b[:60])
    i=s.index(a); j=s.index(b,i); s=s[:i]+new+s[j:]
cut('import LogicUnity.CrossRepo.RoadWeakBaseCovLowWord','namespace LogicUnity','''import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys
import LogicUnity.CrossRepo.RoadWeakBaseCovUpName
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal

/-!
# WEAK BASE, the well-order for the terms of `ntSent`, upper side: names with boxes, their values, and the quotients

After `nt-order/PROOF.md`, section 4. In every model of RCA₀. Definitions with their defining clauses; Lemma 5 is proved elsewhere. Made from `RoadWeakBaseCovUpBoxDef`, without the box n, the depth of labels and the name N.
* Terms are those of `ntSent` (`Ktc.Nt`): c = `cc`, g x = `node 3 c c x`, h x y = `node 0 x y c`, f x y z = `node 2 x y z`, k(x,b) = `node 1 x b c` with b a label (`Ktc.Lab`).
* **`LS`**: what is used of the sets of labels, as a class: membership, quotient, values. The name 0 is the set Lab of all labels, with the value Γ.
* **Names** W are lists of boxes `node j p q r`. A place is 0 (free) or p + 1 (it holds the name p). The boxes: `nc` (c), `node 3 en en p` (g[p]), `node 0 p q en` (h[p,q]), `node 2 p q r` (f[p,q,r]) with `en` the place that holds {c}; and `kb p L` (k[p; L]).
* `fb b`: the number of free places. `mB g b`: the member. `A i W`: the sum of the members of the boxes with i free places. `qv W`: the number q of kind 2. **`V W`**: the value.
* **`Q t W`**: 0 if t is not in S(W), otherwise W/t, plus 2. `qq t W` is W/t. W/c is empty. The first box that contains t is replaced, the others stay. `Tail`: the same along the list.

Differences from the text: the member of k[p;L] is G([V(p), v(L)]) for each p, also a free one; q is G([v(L)]) or G([v(L), seed]), with v(L) as one expression; a box k with an empty set of labels, and a box with an empty name in a place, are kept.
-/

''')
s=s.replace('LogicUnity.CrossRepo.WeakBase.Cup.Box','LogicUnity.CrossRepo.WeakBase.Gup.Box')
r('open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl)\n','open Cup (sc sc_inj)\nopen Ntg (gam Mg Mgs)\n')
cut('/-! ### The depth of a label -/','/-! ### Boxes -/','''/-! ### What is used of the sets of labels -/

/-- **Sets of labels**, given by numbers L; 0 is the set of all labels, with the value Γ. -/
class LS (𝔐 : Model.{0}) [RCA0 𝔐] where
  /-- the label b is in L -/
  mem : 𝔐.N → 𝔐.N → Prop
  /-- L/b -/
  quo : 𝔐.N → 𝔐.N → 𝔐.N
  ok : 𝔐.N → Prop
  /-- the value v(L), one expression -/
  v : 𝔐.N → 𝔐.N
  sig_mem : Sig0 𝔐 fun x : Fin 2 → 𝔐.N => mem (x 0) (x 1)
  fn_quo : Fn fun x : Fin 2 → 𝔐.N => quo (x 0) (x 1)
  sig_ok : Sig0 𝔐 fun x : Fin 1 → 𝔐.N => ok (x 0)
  fn_v : Fn fun x : Fin 1 → 𝔐.N => v (x 0)
  ok_zero : ok 0
  mem_zero : ∀ b, Lab b → mem b 0
  ok_quo : ∀ b L, Lab b → ok L → mem b L → ok (quo b L)
  /-- The quotient L/b loses no label that is not above b. -/
  quo_mem : ∀ b a L, Lab b → Lab a → ok L → mem b L → mem a L → ¬ Emb b a → mem a (quo b L)
  val_lt : ∀ b L, Lab b → ok L → mem b L → cE (v (quo b L)) (v L) = .lt
  v_zero : v 0 = gam
  val_gam : ∀ L, ok L → L ≠ 0 → cE (v L) gam = .lt
  mg_v : ∀ L, ok L → Mg (v L)

''')
r('/-- The box n. -/\ndef nn : 𝔐.N := node (sc 5) 1 1 1\n','')
r('/-- The place that holds the name {n}. -/\ndef en : 𝔐.N := cons nn 0 + 1','/-- The place that holds the name {c}. -/\ndef en : 𝔐.N := cons nc 0 + 1')
cut('/-- **k[p; L, d].** -/','/-! ### The values -/','''/-- **k[p; L].** -/
def kb (p L : 𝔐.N) : 𝔐.N := node 1 p L 0
/-- **The name W₀ of all terms.** -/
def top : 𝔐.N := cons nc (cons bg (cons bh (cons bf (cons (kb 0 0) 0))))
theorem fn_kb : Fn fun v : Fin 2 → 𝔐.N => kb (v 0) (v 1) := by unfold kb; tdd

variable [LS 𝔐]

''')
r("Wob.ad g (t1 b) (Wob.ins (at' (v (t2 b))) (Wob.ins (at' (nu (t3 b))) 0))","Wob.ad g (t1 b) (Wob.ins (at' (LS.v (t2 b))) 0)")
r('k[∗; L, d]','k[∗; L]')
r("ℓ for L = E without g[∗]","Γ for L = Lab without g[∗]")
r("(at' (v (pd (kL W))))","(at' (LS.v (pd (kL W))))",2)
r('then Cml.ell else','then gam else')
r('have w := fn_v.app1 p','have w := (LS.fn_v (𝔐 := 𝔐)).app1 p')
r('fn_v.app1, fn_nu.app1','(LS.fn_v (𝔐 := 𝔐)).app1')
cut('/-! ### The quotients by c and n, and the name N -/','/-! ### Membership and quotient -/')
r('variable (S : LS 𝔐) (q : 𝔐.N → 𝔐.N → 𝔐.N)','variable (q : 𝔐.N → 𝔐.N → 𝔐.N)')
r('(lb t = 1 ∧ q (lP t) (pl W (t1 b)) ≠ 0 ∧ S.mem (t2 t) (t2 b) ∧ Bl (dp (t2 t)) (t3 b) ∨','(lb t = 1 ∧ q (t1 t) (pl W (t1 b)) ≠ 0 ∧ LS.mem (t2 t) (t2 b) ∨')
cut('open Classical in\n/-- The place of N','open Classical in\n/-- **The new boxes in front')
cut('    if K2 W ∧ t1 b = 0','  else if lb t = 1 + 1 + 1','    cons (kb (t1 b) (LS.quo (t2 t) (t2 b))) (cons (kb (pd (q (t1 t) (pl W (t1 b)))) (t2 b)) r)\n')
r('if t = cc then (if Mb nc W then qC W + 1 + 1 else 0) else if t = atom 0 then (if Mb nn W then qN W + 1 + 1 else 0) else if f = 0 then 0 else f + 1','if t = cc then (if Mb nc W then 1 + 1 else 0) else if f = 0 then 0 else f + 1')
r('end\nvariable (S : LS 𝔐)\n','end\n')
cut('  have b : Fn fun v : Fin 3 → 𝔐.N => qC (v 1)','theorem rp_ex','  exact .ite (by tdd) (.ite (a _) (.const _) (.const _)) (by tdd)\n')
r('simp only [stp, ht, nx, u1, u2, u3, pN, Bl]; tdd [fn_pl.app2, S.sig_mem.ap2, S.fn_quo.app2, fn_dp.app1, fn_lP.app1, fn_nN.app2, fn_kb.app3, sig_k2.ap1]','simp only [stp, ht, nx, u1, u2, u3]; tdd [fn_pl.app2, (LS.sig_mem (𝔐 := 𝔐)).ap2, (LS.fn_quo (𝔐 := 𝔐)).app2, fn_kb.app2]')
cut('theorem lP_lt','theorem stp_congr')
r("  have e4 := h _ _ (lP_lt t0) (pl_le ((t1_le _).trans k)); have e5 := h _ _ (lP_lt t0) (le_refl W); have e6 := h _ _ ((t2_le _).trans_lt (t1_lt t0)) (le_refl W)\n",'')
r('unfold ht; rw [e1, e2, e3, e4]','unfold ht; rw [e1, e2, e3]')
r('  have hp : pN q t W = pN q\' t W := by unfold pN; rw [e5, e6]\n','')
r('unfold nx u1 u2 u3; rw [e1, e2, e3, e4, hp]','unfold nx u1 u2 u3; rw [e1, e2, e3]')
r('for t not c and not n','for t not c')
r('(t0 : t ≠ 0) (tc : t ≠ cc) (tn : t ≠ atom 0) (W : 𝔐.N)','(t0 : t ≠ 0) (tc : t ≠ cc) (W : 𝔐.N)')
r('rw [fin, if_neg tc, if_neg tn] at e','rw [fin, if_neg tc] at e')
r('''  · exact iff_of_true (succ_ne_zero _) h
  · exact iff_of_false (fun k => k rfl) h
theorem qq_cc (h : Mb nc W) : qq S cc W = qC W := by''','''  · exact iff_of_true (succ_ne_zero _) h
  · exact iff_of_false (fun k => k rfl) h
/-- **W/c is empty.** -/
theorem qq_cc (h : Mb nc W) : qq S cc W = 0 := by''')
r('rw [qq, e, fin, if_pos rfl, if_pos h, pd_succ, pd_succ]\n',"rw [qq, e, fin, if_pos rfl, if_pos h, pd_succ, show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]\n")
cut('theorem a0_cc','/-- The place of W/t. -/')
r('''    split_ifs at h ⊢ <;> first | exact absurd rfl h | (rw [pd_succ]; first | exact succ_ne_zero _ | assumption)''','''    split_ifs at h ⊢ <;> first | exact absurd rfl h | (rw [pd_succ]; first | exact one_ne | assumption)''')
# the instance only from the members on; kL before them
r('variable [LS 𝔐]\n\n','')
a='open Classical in\n/-- The sum in a member. -/'; b='open Classical in\ntheorem kL_ex'; c='open Classical in\n/-- **The number q of kind 2'
i,j,k=s.index(a),s.index(b),s.index(c); assert i<j<k
s=s[:i]+s[j:k]+'variable [LS 𝔐]\n'+s[i:j]+s[k:]
# the class: no explicit S
s=re.sub(r"\((rp_ex|Q_ex|fn_rp|fn_Q) S\)",r"\1",s)
s=re.sub(r"(?<![\w.])(ht|nx|stp|rp|Q|qq|Tail|fn_rp|fn_Q|rp_def|stp_congr) S(?![\w.])",r"\1",s)
s=s.replace('(Q S)','Q')
assert not re.search(r"(?<![\w.])S(?![\w.])",s.split('-/\n\nnamespace')[1].replace('S(W)','')), [m.group(0) for m in re.finditer(r".{30}(?<![\w.])S(?![\w.]).{20}",s.split('-/\n\nnamespace')[1])]
import os
open(os.path.dirname(os.path.abspath(__file__))+'/RoadWeakBaseGamUpBoxDef.lean','w').write(s)
