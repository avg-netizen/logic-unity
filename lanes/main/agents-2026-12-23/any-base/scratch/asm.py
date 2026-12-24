"""asm.py: gen_row.txt, gen_read.txt -> RoadWeakBaseBasRow.lean, RoadWeakBaseBasRead.lean (the changes by hand are the replacements below)"""
import os,re
H=os.path.dirname(os.path.abspath(__file__))+'/'
def rep(t,a,b,n=1):
    assert t.count(a)==n,(t.count(a),a); return t.replace(a,b)
dd='(S : Stp 𝔐) (S : Stp 𝔐)'
t=open(H+'gen_row.txt').read().replace(dd,'(S : Stp 𝔐)').replace('(Tb_ex (𝔐 := 𝔐))','(Tb_ex S)')
t=rep(t,'k * nu 6 + nu 2 := by unfold','k * nu 6 + nu 2 := by unfold',0)
t=rep(t,'def tbl (S : Stp 𝔐) (k : 𝔐.N) : 𝔐.N := k * nu 6 + nu 2','def tbl (S : Stp 𝔐) (k : 𝔐.N) : 𝔐.N := k * nu 6 + leng (S.T 0)')
t=rep(t,'tbl S (0 : 𝔐.N) = nu 2','tbl S (0 : 𝔐.N) = leng (S.T 0)')
t=rep(t,'  · rw [Tb_zero, T0, tup, leng_act, tbl_zero]; simp only [li, leng_cons, leng_nil, nu]\n','  · rw [Tb_zero, tbl_zero, S.len]\n')
t=rep(t,'have : (a + mns k a) * nu 6 + nu 2 = a * nu 6 + nu 2 +','have : (a + mns k a) * nu 6 + leng (S.T 0) = a * nu 6 + leng (S.T 0) +')
t=rep(t,'''  · rw [Tb_zero, T0]
    exact gd_up (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod (nu_mono (by decide)) _) .nil)) (nu_mono (by decide)) _
''','  · rw [Tb_zero]; exact S.gd _ h\n')
t=rep(t,'''  · rw [Tb_zero, T0, tup, nth_act, li, nth_zero, fe_rrow, fe_row, up_low, thr_nu]
    · rw [thr_nu]; exact nu_lt (by decide)
    · exact up_zero (nu_lt (i := 0) (by decide)) _
''','  · rw [Tb_zero]; exact S.fst _\n')
t=rep(t,'rw [leng_Tb, tbl]; exact (nu_lt (i := 0) (j := 2) (by decide)).trans_le le_add_self','rw [leng_Tb]; exact tbl_pos k')
t=rep(t,'  rw [tbl]; exact (nu_lt (i := 0) (j := 2) (by decide)).trans_le le_add_self','  exact tbl_pos k')
t=rep(t,'theorem leng_Tb (','theorem tbl_pos (k : 𝔐.N) : 0 < tbl S k := (pos_iff_ne_zero.mpr S.ne).trans_le le_add_self\ntheorem leng_Tb (')
t=rep(t,'Lb S k P Q j ≠ 0 := Lb_ne k P Q j','Lb S k P Q j ≠ 0 := by\n  rw [Lb]; exact app_ne0 (fun e => (tbl_pos (S := S) k).ne\' (by rw [← leng_Tb k j, e, leng_nil])) _')
irr='attribute [local irreducible] T0 Tn trel tunr tup tdn nod slo Bl dbl snc dat pce\n'
t=t.replace('theorem fn_Lb','attribute [local irreducible] Tb in\ntheorem fn_Lb')
t=t.replace('def tbl (S','noncomputable def tbl (S')
i=t.index('have e : Rl S k K');j=t.index('rfl',i);t=t[:i]+t[i:j].rstrip()+'\n    rfl'+t[j+3:]
i=t.index('  have e : Rl S k K');t=t[:i]+t[i:].replace(':= by conv_lhs => rw',':= by\n    conv_lhs => rw',1)
t=rep(t,'rw [RR_mov, mvR, ← app_as]; congr 1','rw [RR_mov, mvR, ← app_as]; congr 1; rw [frs]')
a,b=t.split('-- ROW2')
def after(t,key,ins):
    i=t.index(key);j=t.index('\n',i)+1;return t[:j]+ins+t[j:]
a=a.replace('attribute [local irreducible] Tb in\n','')
for x in ('Lb','frs','mvR'): a=after(a,'theorem fn_'+x,'attribute [local irreducible] %s\n'%x)
v='variable {a b c d e i j k l m n o p q r w x y z t K L P Q U V W X Y Z xs : 𝔐.N} {S : Stp 𝔐}\n'
hd='''namespace LogicUnity.CrossRepo.WeakBase.Bas
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false
'''
HR='''import LogicUnity.CrossRepo.RoadWeakBaseUrdCode

/-!
# WEAK BASE, tapes over any base step, part 1: the rows of a source, in every model of RCA₀

`lanes/main/agents-2026-12-23/any-base/PROOF.md`. The modules `RoadWeakBaseTap*` and `RoadWeakBaseUrd*` print sources over one base step, the step ε: two rows T₀(j) at each place j.
Here the step is an argument.

* `Stp 𝔐`: a base step of the model, a function T of the model whose values are tapes of one length, not empty, that begin with a row (3,…), and have no row (0,·,·,3,…) at the places j ≥ 4. `Stp.of B`: the step that is given by one tape B, the rows at the place 5. `eps`: the step ε.
* `RR S k p`, `prt S p`: the rows of a source, and the printed tape, over the step S. Only the clause for T₀ is changed.
* `prt_eps`: over ε this is the function `prt` of `RoadWeakBaseTapRow`.
* `leng_Tb`, `Tb_first`, `Tb_low`, `gd_Tb`, `fr_RR`: what the reading of tapes uses of the step (section 2 of the paper proof).

The proofs are those of `RoadWeakBaseTapRow` and `RoadWeakBaseUrdRow`; the lemmas in which no step occurs are used from there.
-/

universe u

'''
ST='''
/-- **A base step of the model.** T(j) are the rows for the place j. -/
structure Stp (𝔐 : Model.{u}) [RCA0 𝔐] where
  T : 𝔐.N → 𝔐.N
  fn : Fn fun v : Fin 1 → 𝔐.N => T (v 0)
  len : ∀ j, leng (T j) = leng (T 0)
  ne : leng (T 0) ≠ 0
  fst : ∀ j, fe (nth (T j) 0) = thr
  gd : ∀ j, nu 4 ≤ j → Gd (T j)

/-- The step given by the rows B at the place 5: at the place j the entries ≥ 5 are raised by j − 5. -/
noncomputable def Stp.of (B : 𝔐.N) (h0 : B ≠ 0) (h1 : fe (nth B 0) = thr) (h2 : Gd B) : Stp 𝔐 where
  T j := tup (nu 5) (mns j (nu 5)) B
  fn := by rdd [fn_tup.app3, fn_mns.app2]
  len j := by rw [tup, tup, leng_act, leng_act]
  ne := by rw [tup, leng_act]; exact mt leng_eq_zero.mp h0
  fst j := by
    rw [tup, nth_act, fe_rrow (up_zero (nu_lt (i := 0) (by decide)) _), h1, up_low]
    rw [thr_nu]; exact nu_lt (by decide)
  gd j _ := gd_up h2 (nu_mono (by decide)) _
/-- The step ε: the rows (3,4,5,6;1), (0,1,2,5,6,7;3) at the place 5. -/
noncomputable def eps (𝔐 : Model.{u}) [RCA0 𝔐] : Stp 𝔐 :=
  .of (li [row [nu 3, nu 4, nu 5, nu 6] 1, nod (nu 5) (nu 6)]) (cons_ne _ _) (by rw [li, nth_zero, fe_row, thr_nu]) (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod (nu_mono (by decide)) _) .nil))

/-! ### The rows of a source over the step S -/

'''
EP='''
/-! ### More steps -/

/-- A step with more rows at the end: X(j), of constant length, without a row (0,·,·,3,…). -/
noncomputable def Stp.add (S : Stp 𝔐) (X : 𝔐.N → 𝔐.N) (hX : Fn fun v : Fin 1 → 𝔐.N => X (v 0)) (l : ∀ j, leng (X j) = leng (X 0)) (g : ∀ j, nu 4 ≤ j → Gd (X j)) : Stp 𝔐 where
  T j := app (S.T j) (X j)
  fn := by rdd [fn_app.app2, S.fn.app1, hX.app1]
  len j := by rw [Skl.leng_app, Skl.leng_app, S.len j, l j]
  ne := by rw [Skl.leng_app]; exact fun e => S.ne (le_antisymm (le_self_add.trans e.le) _root_.zero_le)
  fst j := by rw [nth_app1 (by rw [S.len j]; exact pos_iff_ne_zero.mpr S.ne)]; exact S.fst j
  gd j h := (S.gd j h).app (g j h)
/-- One more row node(j, j + |T(j)|): the library's `capStep`. -/
noncomputable def Stp.cap (S : Stp 𝔐) : Stp 𝔐 := S.add (fun j => cons (nod j (j + leng (S.T j))) 0) (by rdd [fn_nod.app2, fn_leng.app1, S.fn.app1]) (fun j => by rw [leng_cons, leng_cons])
  fun j h => .cons (gr_nod h _) .nil
/-- One more row (3, 4, j, k, k+1; 2), k = j + |T(j)|: the library's `feed`. -/
noncomputable def Stp.feed (S : Stp 𝔐) : Stp 𝔐 := S.add (fun j => cons (row [nu 3, nu 4, j, j + leng (S.T j), j + leng (S.T j) + 1] (nu 2)) 0) (by simp only [row, li]; rdd [fn_leng.app1, S.fn.app1])
  (fun j => by rw [leng_cons, leng_cons]) fun j _ => .cons (gr_thr _ _ _ _ _) .nil
/-- The step T_k that is used below k raises: for k = 1 the library's `largeRows`. -/
noncomputable def Stp.up (S : Stp 𝔐) (k : 𝔐.N) : Stp 𝔐 where
  T := Tb S k
  fn := by rdd [(fn_Tb S).app2]
  len j := by rw [leng_Tb, leng_Tb]
  ne := by rw [leng_Tb]; exact (tbl_pos k).ne'
  fst := Tb_first k
  gd _ h := gd_Tb h k
/-- T_{k+n} over S is T_n over the step T_k. -/
theorem Tb_up (k n j : 𝔐.N) : Tb (S.up k) n j = Tb S (k + n) j := by
  refine strong1 (R := fun n => Tb (S.up k) n j = Tb S (k + n) j) (by rdd [(fn_Tb (S.up k)).app2, (fn_Tb S).app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [Tb_zero, RCA0.add_zero]; rfl
  · rw [Tb_succ, ih _ (lt_succ_self _), ← add_assoc, Tb_succ]
/-! ### The step ε -/

theorem Tb_eps (k j : 𝔐.N) : Tb (eps 𝔐) k j = WeakBase.Tb k j := by
  refine strong1 (R := fun k => Tb (eps 𝔐) k j = WeakBase.Tb k j) (by rdd [(fn_Tb (eps 𝔐)).app2, WeakBase.fn_Tb.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, WeakBase.Tb_zero, T0]; rfl
  · rw [Tb_succ, WeakBase.Tb_succ, ih _ (lt_succ_self _)]
theorem Lb_eps (k P Q j : 𝔐.N) : Lb (eps 𝔐) k P Q j = WeakBase.Lb k P Q j := by rw [Lb, WeakBase.Lb, Tb_eps]
theorem mvR_eps (k P Q d K w : 𝔐.N) : mvR (eps 𝔐) k P Q d K w = WeakBase.mvR k P Q d K w := by rw [mvR, WeakBase.mvR, frs, WeakBase.frs, Lb_eps, Lb_eps]
/-- **Over the step ε the rows are those of `RoadWeakBaseTapRow`.** -/
theorem RR_eps (p k : 𝔐.N) : RR (eps 𝔐) k p = WeakBase.RR k p ∧ Rl (eps 𝔐) k p = WeakBase.Rl k p := by
  refine strong2 (R := fun p k => RR (eps 𝔐) k p = WeakBase.RR k p ∧ Rl (eps 𝔐) k p = WeakBase.Rl k p) (by rdd [(fn_RR (eps 𝔐)).app2, (fn_Rl (eps 𝔐)).app2, WeakBase.fn_RR.app2, WeakBase.fn_Rl.app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · rw [RR, (RR_ex _).choose_spec.choose_spec.2.2.1, WeakBase.RR, WeakBase.RR_ex.choose_spec.choose_spec.2.2.1]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [mvR_eps]
    exact congr (congr (congrArg₂ (fun x y => WeakBase.mvR k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, WeakBase.Rl_nil]
    · rw [Rl, (RR_ex _).choose_spec.choose_spec.2.2.2, WeakBase.Rl, WeakBase.RR_ex.choose_spec.choose_spec.2.2.2, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2
theorem prt_eps (p : 𝔐.N) : prt (eps 𝔐) p = WeakBase.prt p := by rw [prt, WeakBase.prt, (RR_eps _ _).1]
'''
row=HR+hd+ST.split('/-! ### The rows')[0]+'section\n'+v+'\n/-! ### The rows'+ST.split('/-! ### The rows')[1]+irr+a.rstrip()+'\n\n/-! ### What the reading uses of the step -/\n'+b.rstrip()+'\n'+EP+'end\n\nend LogicUnity.CrossRepo.WeakBase.Bas\n'
open(H+'RoadWeakBaseBasRow.lean','w').write(row)
r=open(H+'gen_read.txt').read().replace(dd,'(S : Stp 𝔐)')
HD='''import RoadWeakBaseBasRow

/-!
# WEAK BASE, tapes over any base step, part 2: unique reading over the step S, in every model of RCA₀

* **`unique_reading`**: p, q legal and R_k(p) = R_l(q) over one step S give p⟨k⟩ = q⟨l⟩.

The proofs are those of `RoadWeakBaseUrdRead`. U.4 (`Urd.snd_eq`), U.5 (`Urd.blocks`) and U.7 (`Urd.sum_eq`) do not mention the step and are used from there.
-/

universe u

'''
r=r.replace('RR S l p) (hp','RR S l p) (hp')
read=HD+hd+'attribute [local irreducible] Lr Lb Tb blk slo frs wr dat\n\nsection\n'+v.replace('xs :',"xs i' k' d' w' A A' K' L' P' Q' R R' X' :")+'\n'+r.rstrip()+'\nend\n\nend LogicUnity.CrossRepo.WeakBase.Bas\n'
read=read.replace('unfold Beg S P1','unfold Beg P1').replace('strip hp','strip (S := S) hp').replace('strip hq','strip (S := S) hq').replace(':= fr_RR p',':= fr_RR (S := S) p').replace(':= fr_RR q',':= fr_RR (S := S) q')
read=read.replace('have := no_other_n (leng','have := no_other_n (S := S) (leng').replace('(Lb_fst (pos_of','(Lb_fst (S := S) (pos_of').replace('(Lb_snd k P Q j 0)','(Lb_snd (S := S) k P Q j 0)').replace('have fA := hm.fr1 c','have fA := mo_fr1 (S := S) hm c').replace('have := kid_short (hu.ba','have := kid_short (mo_ba (S := S) hu').replace('mo_ba (S := S) hu k','mo_ba (S := S) hu k')
read=re.sub(r'\b(h[umn])\.(rows|fr1|fr2|ks|ba|cs)\b(?! )',r'(mo_\2 \1)',read)
read=re.sub(r'\((h[umn])\.(rows|fr1|fr2|ks|ba|cs) ',r'(mo_\2 \1 ',read)
read=re.sub(r'\b(h[umnv]|h)\.(rows|fr1|fr2|ks|ba|cs) (_|\w+)',r'(mo_\2 \1 \3)',read)
read=re.sub(r'\b(hv)\.(rows|fr1|fr2|ks|ba|cs)\b',r'(mo_\2 \1)',read)
open(H+'RoadWeakBaseBasRead.lean','w').write(read)
