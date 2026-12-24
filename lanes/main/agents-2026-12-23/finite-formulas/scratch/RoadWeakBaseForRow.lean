import LogicUnity.CrossRepo.RoadWeakBaseFosCan
import LogicUnity.CrossRepo.RoadWeakBaseTapLegal

/-!
# WEAK BASE: rows, bases and the rows of a source by one formula in all models of RCA₀

For each function of `RoadWeakBaseTapRow` a formula of the pure language that defines its graph in every model (`DfF`, module `RoadWeakBaseLinDfn`). The functions given by recursion there satisfy a clause F = T F; the formula says "y is the value at x of the only set that is a function with this clause".
`dfRR`: the rows R_k(p). `dfTb`: the bases T_k(j). `dfWr`: the rows of a word.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false

section
variable {n k : ℕ}
/-- The standard numbers. -/
def dfNu : ∀ i : ℕ, DfF (n := n) (k := k) fun 𝔐 _ _ _ => (nu i : 𝔐.N)
  | 0 => .zero
  | i+1 => (dfNu i).add .one
/-- The first value ≠ 0. -/
def DfF.fir {B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : DfF B) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N}
    (hg : DfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) : DfF fun 𝔐 _ v V => WeakBase.fir (B 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v y V => IsFir (B 𝔐 v V) (g 𝔐 v V) y) (fun _ _ _ _ _ _ h k => h.uniq k)
    (.or (.ex (R := fun 𝔐 _ w i V => i < B 𝔐 (fun j => w j.succ) V ∧ (g 𝔐 (fun j => w j.succ) V i = w 0 ∧ w 0 ≠ 0 ∧ ∀ j, j < i → g 𝔐 (fun j => w j.succ) V j = 0))
        (.and (.ltF (.var 0) h.up.up) (.and (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ (.var 1)) (.and (.neF (.var 1) .zero)
          (.all (R := fun 𝔐 _ w j V => j < w 0 → g 𝔐 (fun j => w j.succ.succ) V j = 0) (.imp (.ltF (.var 0) (.var 1)) (.eqF ⟨hg.d.ren (m := n+4) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ.succ)) id⟩ .zero)))))))
      (.and (.eqF (.var 0) .zero) (.all (R := fun 𝔐 _ w i V => i < B 𝔐 (fun j => w j.succ) V → g 𝔐 (fun j => w j.succ) V i = 0)
        (.imp (.ltF (.var 0) h.up.up) (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ .zero)))))
end

/-! ### Lists -/

noncomputable def dfTak : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (tak (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X l i => if l = 0 ∨ i = 0 then 0 else cons (hd l) (X (tl l) (pd i))) (by dff) (fun _ _ l _ => l) (fun _ _ => .var 0) (fun _ _ => fn_tak) (fun _ _ => tak_ex.choose_spec.2) fun _ _ _ _ l i e => by
    split_ifs with h
    · rfl
    · rw [e _ _ (tl_lt (not_or.mp h).1)]
noncomputable def dfDrp : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (drp (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X l i => if l = 0 ∨ i = 0 then l else X (tl l) (pd i)) (by dff) (fun _ _ l _ => l) (fun _ _ => .var 0) (fun _ _ => fn_drp) (fun _ _ => drp_ex.choose_spec.2) fun _ _ _ _ l i e => by
    split_ifs with h
    · rfl
    · exact e _ _ (tl_lt (not_or.mp h).1)
noncomputable def dfTot : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (tot (v 0) : 𝔐.N) := by
  classical
  exact .rec1 (fun 𝔐 _ X l => if l = 0 then 0 else hd l + X (tl l)) (by dff) (fun _ _ l => l) (fun _ _ => .var 0) (fun _ _ => fn_tot) (fun _ _ => tot_ex.choose_spec.2) fun _ _ _ _ l e => by
    split_ifs with h
    · rfl
    · rw [e _ (tl_lt h)]
attribute [local irreducible] nu app nth leng mns tak drp tot
noncomputable def dfSnc : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (snc (v 0) (v 1) : 𝔐.N) := by unfold snc; dff [dapp.app2]

/-! ### Maps on the entries -/

noncomputable def dfEact : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (eact (v 0) (v 1) : 𝔐.N) := by unfold eact thr; dff [dmns.app2]
noncomputable def dfRact : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (ract (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X p w => if w = 0 then 0 else cons (eact p (hd w)) (X p (tl w))) (by dff [dfEact.app2]) (fun _ _ _ w => w) (fun _ _ => .var 1) (fun _ _ => fn_ract)
    (fun _ _ p w => by split_ifs with h; exacts [h ▸ ract_nil p, ract_ex.choose_spec.2.2 p w h]) fun _ _ _ _ p w e => by
      split_ifs with h
      · rfl
      · rw [e _ _ (tl_lt h)]
noncomputable def dfRrow : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (rrow (v 0) (v 1) : 𝔐.N) := by unfold rrow; dff [dfRact.app2]
noncomputable def dfAct : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (act (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X p w => if w = 0 then 0 else cons (rrow p (hd w)) (X p (tl w))) (by dff [dfRrow.app2]) (fun _ _ _ w => w) (fun _ _ => .var 1) (fun _ _ => fn_act)
    (fun _ _ p w => by split_ifs with h; exacts [h ▸ act_nil p, act_ne p h]) fun _ _ _ _ p w e => by
      split_ifs with h
      · rfl
      · rw [e _ _ (tl_lt h)]
noncomputable def dfTrel : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (trel (v 0) (v 1) (v 2) : 𝔐.N) := by unfold trel; dff [dfAct.app2]
noncomputable def dfTunr : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (tunr (v 0) (v 1) : 𝔐.N) := by unfold tunr; dff [dfAct.app2]
noncomputable def dfTup : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (tup (v 0) (v 1) (v 2) : 𝔐.N) := by unfold tup; dff [dfAct.app2]
noncomputable def dfTdn : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (tdn (v 0) (v 1) (v 2) : 𝔐.N) := by unfold tdn; dff [dfAct.app2]
attribute [local irreducible] trel tunr tup tdn snc

/-! ### Fixed rows, bases -/

noncomputable def dfNod : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (nod (v 0) (v 1) : 𝔐.N) := by unfold nod; simp only [row, li]; dff [dfNu]
attribute [local irreducible] nod
noncomputable def dfStm {n k : ℕ} : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (stm : 𝔐.N) := by unfold stm; simp only [row, li]; dff [dfNu]
noncomputable def dfFac {n k : ℕ} : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (fac : 𝔐.N) := by unfold fac; simp only [row, li]; dff [dfNu]
attribute [local irreducible] stm fac
noncomputable def dfSlo : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (slo (v 0) : 𝔐.N) := by unfold slo; dff [dfNu, dleng.app1]
attribute [local irreducible] slo
noncomputable def dfBl : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (Bl (v 0) (v 1) (v 2) : 𝔐.N) := by unfold Bl; simp only [row, li]; dff [dfNu, dapp.app2, dfNod.app2, dfTrel.app3, dmns.app2]
attribute [local irreducible] Bl
noncomputable def dfDbl : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (dbl (v 0) (v 1) (v 2) : 𝔐.N) := by unfold dbl; dff [dfNu, dapp.app2, dfTrel.app3, dmns.app2, dleng.app1]
attribute [local irreducible] dbl
noncomputable def dfT0 : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => (T0 (v 0) : 𝔐.N) := by unfold T0; simp only [row, li]; dff [dfNu, dfTup.app3, dmns.app2, dfNod.app2]
noncomputable def dfTn : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (Tn (v 0) (v 1) : 𝔐.N) := by unfold Tn; simp only [row, li]; dff [dfNu, dapp.app2, dfNod.app2, dfBl.app3, dleng.app1]
attribute [local irreducible] T0 Tn
/-- **The bases T_k(j).** -/
noncomputable def dfTb : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (Tb (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X k j => if k = 0 then T0 j else Tn j (X (pd k) j)) (by dff [dfT0.app1, dfTn.app2]) (fun _ _ k _ => k) (fun _ _ => .var 0) (fun _ _ => fn_Tb) (fun _ _ k j => Tb_ex.choose_spec.2 j k) fun _ _ _ _ k j e => by
    split_ifs with h
    · rfl
    · rw [e _ _ (pd_lt h)]
noncomputable def dfLb : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (Lb (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold Lb; dff [dapp.app2, dfTb.app2, dfDbl.app3, dfBl.app3, dleng.app1]
attribute [local irreducible] Lb

/-! ### The rows of a word and of a source -/

noncomputable def dfDat : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => (dat (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold dat; dff
attribute [local irreducible] dat
noncomputable def dfPce : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pce (v 0) (v 1) (v 2) : 𝔐.N) := by unfold pce; dff [dfTup.app3, dfTot.app1, dfDbl.app3, dnth.app2, dfNod.app2, dfTak.app2, dmns.app2]
attribute [local irreducible] pce
/-- **The rows of the word w.** -/
noncomputable def dfWr : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (wr (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  exact .rec3 (fun 𝔐 _ X c xs w => if w = 0 then 0 else app (pce c xs (hd w)) (X c (snc xs (leng (pce c xs (hd w)))) (tl w))) (by dff [dapp.app2, dfPce.app3, dfSnc.app2, dleng.app1])
    (fun _ _ _ _ w => w) (fun _ _ => .var 2) (fun _ _ => fn_wr) (fun _ _ => wr_ex.choose_spec.2) fun _ _ _ _ c xs w e => by
      split_ifs with h
      · rfl
      · rw [e _ _ _ (tl_lt h)]
noncomputable def dfFrs : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => (frs (v 0) (v 1) (v 2) : 𝔐.N) := by unfold frs; dff [dapp.app2, dfLb.app4, dfSlo.app1]
attribute [local irreducible] frs
noncomputable def dfMvR : DfF (n := 6) (k := 0) fun 𝔐 _ v _ => (mvR (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) : 𝔐.N) := by unfold mvR; dff [dapp.app2, dfFrs.app3, dfWr.app3, dfDat.app4, dfLb.app4, dfSlo.app1]
attribute [local irreducible] mvR

/-- The rows of a source and the list of the rows of a list, in one function. -/
noncomputable def dfRP : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (RCA0.pair (RR (v 0) (v 1)) (Rl (v 0) (v 1)) : 𝔐.N) := by
  classical
  refine .rec2 (F := fun 𝔐 _ k x => RCA0.pair (RR k x) (Rl k x)) (fun 𝔐 _ X k x => RCA0.pair
      (src x fac (fst (X (k + 1) (tl x))) (mvR k (fst (X k (mp1 x))) (fst (X k (mp2 x))) (leng (mpk x)) (snd (X k (mpk x))) (mpw x)))
      (if x = 0 then 0 else cons (fst (X k (hd x))) (snd (X k (tl x)))))
    (.pair (dsrc.app4 (.var 1) dfFac (.fst (.vl2 (.add (.var 0) .one) (.tl (.var 1)) 0))
        (dfMvR.app6 (.var 0) (.fst (.vl2 (.var 0) (dmp1.app1 (.var 1)) 0)) (.fst (.vl2 (.var 0) (dmp2.app1 (.var 1)) 0)) (dleng.app1 (dmpk.app1 (.var 1))) (.snd (.vl2 (.var 0) (dmpk.app1 (.var 1)) 0)) (dmpw.app1 (.var 1))))
      (.ite (.eqF (.var 1) .zero) .zero (.cons (.fst (.vl2 (.var 0) (.hd (.var 1)) 0)) (.snd (.vl2 (.var 0) (.tl (.var 1)) 0)))))
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ => .pair fn_RR fn_Rl) (fun _ _ k x => ?_) fun _ _ G G' k x e => ?_
  · simp only [fst_pair, snd_pair]
    exact congrArg₂ _ (RR_ex.choose_spec.choose_spec.2.2.1 k x) (RR_ex.choose_spec.choose_spec.2.2.2 k x)
  · refine congrArg₂ _ (src_congr (fun h => by rw [e _ _ (tl_lt h)]) fun h => ?_) ?_
    · obtain ⟨a, b, c, -⟩ := mp_lt h
      rw [e _ _ a, e _ _ b, e _ _ c]
    · split_ifs with h
      · rfl
      · rw [e _ _ (hd_lt h), e _ _ (tl_lt h)]
/-- **The rows R_k(p).** -/
noncomputable def dfRR : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => (RR (v 0) (v 1) : 𝔐.N) := (DfF.fst dfRP).cast fun _ _ _ _ => fst_pair _ _

end LogicUnity.CrossRepo.WeakBase.Uni
