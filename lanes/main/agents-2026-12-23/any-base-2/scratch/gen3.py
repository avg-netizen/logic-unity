exec(open('gen.py').read().split('# ---------------- rows')[0])
O='with-s3/'
BAD='''
/-! ### A segment with bad rows -/

/-- The rows (3,4,j,j+1;1), (0,1,2,3,j+1,j+2;3). -/
def badT (j : ℕ) : Pat := [LogicUnity.CrossRepo.BOGainMultiplication.stub j, ([0,1,2,3,j+1,j+2],3)]
/-- **`badT` is a segment of the library with a bad row**; so the condition (S3) of `RoadWeakBaseBasRow` does not hold for all segments. -/
theorem badT_seg : Segment badT ∧ Bad (nth (ct (badT 5)) 1) := by
  refine ⟨⟨fun j _ => ⟨_, rfl⟩, fun j g c e l d => ?_⟩, ?_⟩
  · simp only [badT, LogicUnity.CrossRepo.BOGainMultiplication.stub, LogicUnity.CrossRepo.BOPath.Above.liftAt, mapRow, LogicUnity.TrackA.Raw.sh, List.map_cons, List.map_nil]
    simp only [show ¬ j < c by omega, show ¬ j + 1 < c by omega, show ¬ j + 2 < c by omega, show 3 < c by omega, show 4 < c by omega, show 0 < c by omega, show 1 < c by omega, show 2 < c by omega, if_true, if_false]
    simp only [show j + 1 + d = j + d + 1 by omega, show j + 2 + d = j + d + 2 by omega]
  · have e : nth (ct (badT 5)) 1 = cr ([0,1,2,3,6,7],3) := by
      rw [badT, ct, ct, show (1 : standard.N) = 0 + 1 from (_root_.zero_add _).symm, nth_succ, nth_zero]
    rw [e]
    exact ⟨by rw [fe, cr, hd_cons, hd_cw]; rfl, by rw [ff, cr, hd_cons, tl_cw, tl_cw, tl_cw, hd_cw]; rfl⟩
'''
# ---- order
s=ren(rd('RoadWeakBaseBasOrd')); s=s[s.index('universe u'):]
a=s.index('/-! ### What holds without any condition on the step -/'); b=s.index('end LogicUnity.CrossRepo.WeakBase.Bat ') if 'end LogicUnity.CrossRepo.WeakBase.Bat ' in s else s.index('end LogicUnity.CrossRepo.WeakBase.Bat\n')
link='''/-! ### The steps with the condition (S3) -/

/-- A step of `RoadWeakBaseBasRow` (with the condition: no row (0,·,·,3,…)) is a step here. -/
def ofStp (S : Bas.Stp 𝔐) : Base 𝔐 := ⟨S.T, S.fn, S.len, S.ne, S.fst, fun j h => (S.gd j h).wt⟩
section
variable (S : Bas.Stp 𝔐)
theorem Tb_ofStp (k j : 𝔐.N) : Tb (ofStp S) k j = Bas.Tb S k j := by
  refine strong1 (R := fun k => Tb (ofStp S) k j = Bas.Tb S k j) (by rdd [(fn_Tb (ofStp S)).app2, (Bas.fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, Bas.Tb_zero]; rfl
  · rw [Tb_succ, Bas.Tb_succ, ih _ (lt_succ_self _)]
theorem mvR_ofStp (k P Q d K w : 𝔐.N) : mvR (ofStp S) k P Q d K w = Bas.mvR S k P Q d K w := by
  have l (k P Q j : 𝔐.N) : Lb (ofStp S) k P Q j = Bas.Lb S k P Q j := by rw [Lb, Bas.Lb, Tb_ofStp]
  rw [mvR, Bas.mvR, frs, Bas.frs, l, l]
theorem RR_ofStp (p k : 𝔐.N) : RR (ofStp S) k p = Bas.RR S k p ∧ Rl (ofStp S) k p = Bas.Rl S k p := by
  refine strong2 (R := fun p k => RR (ofStp S) k p = Bas.RR S k p ∧ Rl (ofStp S) k p = Bas.Rl S k p) (by rdd [(fn_RR (ofStp S)).app2, (fn_Rl (ofStp S)).app2, (Bas.fn_RR S).app2, (Bas.fn_Rl S).app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · rw [RR, (RR_ex _).choose_spec.choose_spec.2.2.1, Bas.RR, (Bas.RR_ex S).choose_spec.choose_spec.2.2.1]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [mvR_ofStp]
    exact congr (congr (congrArg₂ (fun x y => Bas.mvR S k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, Bas.Rl_nil]
    · rw [Rl, (RR_ex _).choose_spec.choose_spec.2.2.2, Bas.Rl, (Bas.RR_ex S).choose_spec.choose_spec.2.2.2, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2
/-- **Over such a step the print is that of `RoadWeakBaseBasRow`.** -/
theorem prt_ofStp (p : 𝔐.N) : prt (ofStp S) p = Bas.prt S p := by rw [prt, Bas.prt, (RR_ofStp S _ _).1]
end

'''
s=s[:a]+link+s[b:]
s=s.replace('#print axioms order_any\n','#print axioms prt_ofStp\n')
head='''import RoadWeakBaseBatRead
import LogicUnity.CrossRepo.RoadWeakBaseBasOrd

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 3: the order of the canonical tapes, in every model of RCA₀

`RoadWeakBaseBasOrd` for the steps `Base` of `RoadWeakBaseBatRow`, with the same names and proofs.

* `prt_iff`: two legal sources have the same tape over S iff they have ≡ values. `Tp S U`: U is the tape of a legal source. `tLt S`: the order of the tapes by the values of their sources (`tLt_prt`).
* **`tp_lin`**: it is a linear order. **`tp_wo`**: with KT(Σ) no sequence of tapes of the model descends. **`change`**, `carry`: two steps give the same order. `tp_eps`: over ε these are the canonical codes of the parser.
* `ofStp`, `prt_ofStp`: the steps of `RoadWeakBaseBasRow` are steps here, with the same print.
-/

'''
s=s.replace('variable {p q r U V W : 𝔐.N} {S S\' : Base 𝔐}','variable {p q r U V W : 𝔐.N} {S S\' : Base 𝔐}')
open('RoadWeakBaseBatOrd.lean','w').write(head+s)
# ---- reader
s=ren(open(O+'RoadWeakBaseBatBnd.lean').read())
s=s.replace('import LogicUnity.CrossRepo.RoadWeakBaseBasOrd','import RoadWeakBaseBatOrd').replace('(`Base`). `RoadWeakBaseBasOrd` defines','(`Base`). `RoadWeakBaseBatOrd` defines')
open('RoadWeakBaseBatBnd.lean','w').write(s)
# ---- sentences
s=open(O+'RoadWeakBaseBatSen.lean').read()
s=re.sub(r'\bStp\b','Base',s).replace('WeakBase.Bas ','WeakBase.Bat ').replace('Bas.','Bat.').replace('RoadWeakBaseBasRow','RoadWeakBaseBatRow')
s=sub(s,'for j ≥ 4 all rows are rows, and none has the form (0,·,·,3,…). -/','for j ≥ 4 the members of X(j) are rows. -/')
s=sub(s,'∀ j, nu 4 ≤ j → Gd (vl X j)\n','∀ j, nu 4 ≤ j → Wt (vl X j)\n')
s=sub(s,'S.fst, S.gd⟩','S.fst, S.wt⟩')
s=s.replace('dGd','dWt').replace('Gd (v 0 : 𝔐.N)','Wt (v 0 : 𝔐.N)').replace('Gr (nth (v 0) i)','Wr (nth (v 0) i)').replace('fun 𝔐 _ r => Gr r','fun 𝔐 _ r => Wr r').replace('Gd (vl (V 0).1 j)','Wt (vl (V 0).1 j)')
s=sub(s,'  unfold Gr Wr fe ff thr\n  exact .and (.and (by dff) (.ap1 dLs (by dff))) (by dff)\n','  unfold Wr\n  exact .and (by dff) (.ap1 dLs (by dff))\n')
open('RoadWeakBaseBatSen.lean','w').write(s)
# ---- library
s=open(O+'RoadWeakBaseBatStd.lean').read()
s=re.sub(r'\bStp\b','Base',s).replace('WeakBase.Bas ','WeakBase.Bat ').replace('Bas.','Bat.')
s=sub(s,'import LogicUnity.CrossRepo.RoadWeakBaseBasOrd\n','import RoadWeakBaseBatOrd\nimport LogicUnity.CrossRepo.RoadWeakBaseLinKt\n')
s=sub(s,'import LogicUnity.CrossRepo.RoadCrossRootTreeStep\n','')
a=s.index('/-- **No row of U has'); b=s.index('theorem hd_cw'); s=s[:a]+s[b:]
s=sub(s,'/-! ### The condition on rows -/','/-! ### Codes of rows -/')
a=s.index('theorem gr_cr'); b=s.index('/-! ### The step -/')
s=s[:a]+'''theorem wt_ct (U : Pat) : Wt (ct U) := by
  induction U with
  | nil => exact .nil
  | cons r U ih => exact .cons ⟨by rw [cr, hd_cons, tl_cons], by rw [cr, hd_cons]; exact ls_cw _⟩ ih

'''+s[b:]
s=s.replace(' (c : Cl B) :',' :').replace('(gd_ct c)','(wt_ct B)').replace(' {c : Cl B}','').replace(' h c)',' h)').replace('(h := h) (c := c)','(h := h)').replace('variable (h) (c) {p q','variable (h) {p q').replace('include h c\n','include h\n')
a=s.index('/-- **`Cl (T j)`'); b=s.index('theorem seg_hd'); s=s[:a]+s[b:]
s=s.replace(' (g : Good T)','').replace(' (g 5 (by decide))','').replace('ofSeg s g','ofSeg s')
a=s.index('/-! ### The families -/'); b=s.index('end LogicUnity.CrossRepo.WeakBase.Bat.Lib')
s=s[:a].rstrip()+'\n'+BAD+s[b:]
wo='''/-- **No sequence of tapes over B descends**, where the tapes are compared by their sources. -/
theorem emit_wo : ¬ ∃ f : ℕ → Pat, ∀ n, ∃ p q : Mixed, p.legal ∧ q.legal ∧ f (n + 1) = emitTape B p ∧ f n = emitTape B q ∧ p.cmp q = .lt := by
  rintro ⟨f, d⟩
  have g : IsFun (𝔐 := standard) (relSet fun x y => y = ct (f x)) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : ℕ) : g.val n = ct (f n) := mem_relSet (𝔐 := standard) (R := fun x y => y = ct (f x)).mp (g.pair_val n)
  refine tp_wo Uni.kt_nat (stB B h) ⟨_, g, fun n => ?_⟩
  obtain ⟨p, q, l, m, e, e', k⟩ := d n
  have := (tLt_stB h l m).mpr k
  rw [← e, ← e', ← v, ← v] at this; exact this
'''
s=sub(s,'end\n\n/-! ### The case of a segment -/',wo+'end\n\n/-! ### The case of a segment -/')
for x in ['good_large','good_ptr','bad_seg']: s=s.replace('#print axioms '+x+'\n','')
s=s.replace('#print axioms seg_can','#print axioms seg_can\n#print axioms badT_seg')
s=s.replace('#print axioms ofSeg_T','#print axioms emit_wo\n#print axioms ofSeg_T')
a=s.index('/-!\n# WEAK'); b=s.index('namespace LogicUnity')
s=s[:a]+'''/-!
# WEAK BASE, tapes over any base step, part 6: the base steps of the library, on ℕ

* `stB B`: the step of the model ℕ with the rows B at the place 5, for any tape B whose first row begins with 3. `ofSeg`: the case B = T(5) for a `Segment` T of the library; `ofSeg_T`: its rows at j are T(j), for j > 4.
* **`RR_stB`, `prt_stB`**: over this step the rows and the print are those of the library: `prt (stB B) (cm p)` is the code of `emitTape B p`. `tp_stB`, `tLt_stB`: the canonical tapes and their order.
* **`emit_can`, `emit_iff`**: for legal p, q: `emitTape B p = emitTape B q` iff p and q have the same canonical source. `seg_can`: the same for the tapes over a segment T. **`emit_wo`**: no sequence of tapes over B descends.

B is any tape with a first row (3,…). No normal function and no rank is attached to it (`Jumps` is not used); so this covers each `Segment` of the library, and more. `badT_seg`: a segment with a row (0,·,·,3,…), which the condition (S3) of `RoadWeakBaseBasRow` excludes.
-/

'''+s[b:]
open('RoadWeakBaseBatStd.lean','w').write(s)
