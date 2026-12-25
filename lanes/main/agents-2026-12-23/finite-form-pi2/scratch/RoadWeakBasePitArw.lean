import LogicUnity.CrossRepo.RoadWeakBasePitArl
import LogicUnity.CrossRepo.RoadWeakBaseFnfArw

/-!
# WEAK BASE: decidable relations: rows, bases, the rows of a source

The definitions of `RoadWeakBaseFnfArw` in the class `Pf` of `RoadWeakBasePitArr`: the same clauses, now with one formula ∃x θ, θ bounded, for the relation and one for its negation. The names are the same, in the namespace `Fnf.Pit`. The file was made from that one by a change of names; the size and the bound of each recursion are now given by `PfF`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
def drai : PfF (n := 1) (k := 0) fun _ _ v _ => rai (v 0) := by unfold rai; pfr
def dmov : PfF (n := 4) (k := 0) fun _ _ v _ => mov (v 0) (v 1) (v 2) (v 3) := by unfold mov; pfr
end

section
variable {n k : ℕ}
/-- The standard numbers. -/
def dfNu : ∀ i : ℕ, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (nu i : 𝔐.N)
  | 0 => .zero
  | i+1 => (dfNu i).add .one
/-- The first value ≠ 0. -/
def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.PfF.fir {B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF B) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N}
    (hg : PfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) : PfF fun 𝔐 _ v V => WeakBase.fir (B 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v y V => IsFir (B 𝔐 v V) (g 𝔐 v V) y) (fun _ _ _ _ _ _ h k => h.uniq k)
    (fun 𝔐 _ v V => ⟨_, fir_spec (g := g 𝔐 v V) (Fn.comp (hg.fn 𝔐 V) (σ := Fin.cons (fun w => w 0) fun i _ => v i) fun i => Fin.cases (.var 0) (fun _ => .const _) i) (B 𝔐 v V)⟩)
    (.or (.bex (B := fun 𝔐 _ w V => B 𝔐 (fun j => w j.succ) V) (R := fun 𝔐 _ w i V => g 𝔐 (fun j => w j.succ) V i = w 0 ∧ w 0 ≠ 0 ∧ ∀ j, j < i → g 𝔐 (fun j => w j.succ) V j = 0) h.up
        (.and (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ (.var 1)) (.and (.neF (.var 1) .zero)
          (.ball (B := fun 𝔐 _ w V => w 0) (R := fun 𝔐 _ w j V => g 𝔐 (fun j => w j.succ.succ) V j = 0) (.var 0) (.eqF ⟨hg.d.ren (m := n+4) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ.succ)) id⟩ .zero)))))
      (.and (.eqF (.var 0) .zero) (.ball (B := fun 𝔐 _ w V => B 𝔐 (fun j => w j.succ) V) (R := fun 𝔐 _ w i V => g 𝔐 (fun j => w j.succ) V i = 0) h.up
        (.eqF ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩ .zero))))
end

/-! ### Lists -/

noncomputable def dfTak : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (tak (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X l i => if l = 0 ∨ i = 0 then 0 else cons (hd l) (X (tl l) (pd i))) (by pfr) (fun _ _ l _ => l) (fun _ _ l k => l + k) (.var 0) (.add (.var 0) (.var 1)) (fun _ _ => fn_tak) (fun _ _ => tak_ex.choose_spec.2) fun _ _ _ _ l i e => by
    split_ifs with h
    · rfl
    · rw [e (tl l) (pd i) (tl_lt (not_or.mp h).1) (by bde) (by bde)]
noncomputable def dfDrp : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (drp (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X l i => if l = 0 ∨ i = 0 then l else X (tl l) (pd i)) (by pfr) (fun _ _ l _ => l) (fun _ _ l k => l + k) (.var 0) (.add (.var 0) (.var 1)) (fun _ _ => fn_drp) (fun _ _ => drp_ex.choose_spec.2) fun _ _ _ _ l i e => by
    split_ifs with h
    · rfl
    · exact e (tl l) (pd i) (tl_lt (not_or.mp h).1) (by bde) (by bde)
noncomputable def dfTot : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (tot (v 0) : 𝔐.N) := by
  classical
  exact .reco (fun 𝔐 _ X l => if l = 0 then 0 else hd l + X (tl l)) (by pfr) (fun _ _ => fn_tot) (fun _ _ => tot_ex.choose_spec.2) fun _ _ _ _ l e => by
    split_ifs with h
    · rfl
    · rw [e _ (tl_lt h)]
attribute [local irreducible] nu app nth leng mns tak drp tot
noncomputable def dfSnc : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (snc (v 0) (v 1) : 𝔐.N) := by unfold snc; pfr [dapp.app2]

/-! ### Maps on the entries -/

noncomputable def dfEact : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (eact (v 0) (v 1) : 𝔐.N) := by unfold eact thr; pfr [dmns.app2]
noncomputable def dfRact : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (ract (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .recq (fun 𝔐 _ X p w => if w = 0 then 0 else cons (eact p (hd w)) (X p (tl w))) (by pfr [dfEact.app2]) (fun _ _ => fn_ract)
    (fun _ _ p w => by split_ifs with h; exacts [h ▸ ract_nil p, ract_ex.choose_spec.2.2 p w h]) fun _ _ _ _ p w e => by
      split_ifs with h
      · rfl
      · rw [e _ (tl_lt h)]
noncomputable def dfRrow : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (rrow (v 0) (v 1) : 𝔐.N) := by unfold rrow; pfr [dfRact.app2]
noncomputable def dfAct : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (act (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .recq (fun 𝔐 _ X p w => if w = 0 then 0 else cons (rrow p (hd w)) (X p (tl w))) (by pfr [dfRrow.app2]) (fun _ _ => fn_act)
    (fun _ _ p w => by split_ifs with h; exacts [h ▸ act_nil p, act_ne p h]) fun _ _ _ _ p w e => by
      split_ifs with h
      · rfl
      · rw [e _ (tl_lt h)]
noncomputable def dfTrel : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (trel (v 0) (v 1) (v 2) : 𝔐.N) := by unfold trel; pfr [dfAct.app2]
noncomputable def dfTunr : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (tunr (v 0) (v 1) : 𝔐.N) := by unfold tunr; pfr [dfAct.app2]
noncomputable def dfTup : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (tup (v 0) (v 1) (v 2) : 𝔐.N) := by unfold tup; pfr [dfAct.app2]
noncomputable def dfTdn : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (tdn (v 0) (v 1) (v 2) : 𝔐.N) := by unfold tdn; pfr [dfAct.app2]
attribute [local irreducible] trel tunr tup tdn snc

/-! ### Fixed rows, bases -/

noncomputable def dfNod : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (nod (v 0) (v 1) : 𝔐.N) := by unfold nod; simp only [row, li]; pfr [dfNu]
attribute [local irreducible] nod
noncomputable def dfStm {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (stm : 𝔐.N) := by unfold stm; simp only [row, li]; pfr [dfNu]
noncomputable def dfFac {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (fac : 𝔐.N) := by unfold fac; simp only [row, li]; pfr [dfNu]
attribute [local irreducible] stm fac
noncomputable def dfSlo : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (slo (v 0) : 𝔐.N) := by unfold slo; pfr [dfNu, dleng.app1]
attribute [local irreducible] slo
noncomputable def dfBl : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (Bl (v 0) (v 1) (v 2) : 𝔐.N) := by unfold Bl; simp only [row, li]; pfr [dfNu, dapp.app2, dfNod.app2, dfTrel.app3, dmns.app2]
attribute [local irreducible] Bl
noncomputable def dfDbl : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (dbl (v 0) (v 1) (v 2) : 𝔐.N) := by unfold dbl; pfr [dfNu, dapp.app2, dfTrel.app3, dmns.app2, dleng.app1]
attribute [local irreducible] dbl
noncomputable def dfT0 : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (T0 (v 0) : 𝔐.N) := by unfold T0; simp only [row, li]; pfr [dfNu, dfTup.app3, dmns.app2, dfNod.app2]
noncomputable def dfTn : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (Tn (v 0) (v 1) : 𝔐.N) := by unfold Tn; simp only [row, li]; pfr [dfNu, dapp.app2, dfNod.app2, dfBl.app3, dleng.app1]
attribute [local irreducible] T0 Tn
/-- **The bases T_k(j).** -/
noncomputable def dfTb : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (Tb (v 0) (v 1) : 𝔐.N) := by
  classical
  exact .rec2 (fun 𝔐 _ X k j => if k = 0 then T0 j else Tn j (X (pd k) j)) (by pfr [dfT0.app1, dfTn.app2]) (fun _ _ k _ => k) (fun _ _ k j => k + j) (.var 0) (.add (.var 0) (.var 1)) (fun _ _ => fn_Tb) (fun _ _ k j => Tb_ex.choose_spec.2 j k) fun _ _ _ _ k j e => by
    split_ifs with h
    · rfl
    · rw [e (pd k) j (pd_lt h) (by bde) (by bde)]
noncomputable def dfLb : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (Lb (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold Lb; pfr [dapp.app2, dfTb.app2, dfDbl.app3, dfBl.app3, dleng.app1]
attribute [local irreducible] Lb

/-! ### The rows of a word and of a source -/

noncomputable def dfDat : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => (dat (v 0) (v 1) (v 2) (v 3) : 𝔐.N) := by unfold dat; pfr
attribute [local irreducible] dat
noncomputable def dfPce : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (pce (v 0) (v 1) (v 2) : 𝔐.N) := by unfold pce; pfr [dfTup.app3, dfTot.app1, dfDbl.app3, dnth.app2, dfNod.app2, dfTak.app2, dmns.app2]
attribute [local irreducible] pce
/-- **The rows of the word w.** -/
noncomputable def dfWr : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (wr (v 0) (v 1) (v 2) : 𝔐.N) := by
  classical
  exact .rec3 (fun 𝔐 _ X c xs w => if w = 0 then 0 else app (pce c xs (hd w)) (X c (snc xs (leng (pce c xs (hd w)))) (tl w))) (by pfr [dapp.app2, dfPce.app3, dfSnc.app2, dleng.app1])
    (fun _ _ _ _ w => w) (fun _ _ c xs w => c + snc xs (leng (pce c xs (hd w))) + w) (.var 2) (by pfr [dfSnc.app2, dleng.app1, dfPce.app3]) (fun _ _ => fn_wr) (fun _ _ => wr_ex.choose_spec.2) fun _ _ _ _ c xs w e => by
      split_ifs with h
      · rfl
      · rw [e _ _ _ (tl_lt h) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bde)]
noncomputable def dfFrs : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => (frs (v 0) (v 1) (v 2) : 𝔐.N) := by unfold frs; pfr [dapp.app2, dfLb.app4, dfSlo.app1]
attribute [local irreducible] frs
noncomputable def dfMvR : PfF (n := 6) (k := 0) fun 𝔐 _ v _ => (mvR (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) : 𝔐.N) := by unfold mvR; pfr [dapp.app2, dfFrs.app3, dfWr.app3, dfDat.app4, dfLb.app4, dfSlo.app1]
attribute [local irreducible] mvR

/-- The rows of a source and the list of the rows of a list, in one function. -/
noncomputable def dfRP : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (RCA0.pair (RR (v 0) (v 1)) (Rl (v 0) (v 1)) : 𝔐.N) := by
  classical
  refine .recp (F := fun 𝔐 _ k x => RCA0.pair (RR k x) (Rl k x)) (fun 𝔐 _ X k x => RCA0.pair
      (src x fac (fst (X (k + 1) (tl x))) (mvR k (fst (X k (mp1 x))) (fst (X k (mp2 x))) (leng (mpk x)) (snd (X k (mpk x))) (mpw x)))
      (if x = 0 then 0 else cons (fst (X k (hd x))) (snd (X k (tl x)))))
    (.pair (dsrc.app4 (.var 1) dfFac (.fst (.tv2 (.var 2) (.add (.var 0) .one) (.tl (.var 1))))
        (dfMvR.app6 (.var 0) (.fst (.tv2 (.var 2) (.var 0) (dmp1.app1 (.var 1)))) (.fst (.tv2 (.var 2) (.var 0) (dmp2.app1 (.var 1)))) (dleng.app1 (dmpk.app1 (.var 1))) (.snd (.tv2 (.var 2) (.var 0) (dmpk.app1 (.var 1)))) (dmpw.app1 (.var 1))))
      (.ite (.eqF (.var 1) .zero) .zero (.cons (.fst (.tv2 (.var 2) (.var 0) (.hd (.var 1)))) (.snd (.tv2 (.var 2) (.var 0) (.tl (.var 1)))))))
    (fun _ _ k _ => k + 1) (.add (.var 0) (.one)) (fun _ _ => .pair fn_RR fn_Rl) (fun _ _ k x => ?_) fun _ _ G G' k x e => ?_
  · simp only [fst_pair, snd_pair]
    exact congrArg₂ _ (RR_ex.choose_spec.choose_spec.2.2.1 k x) (RR_ex.choose_spec.choose_spec.2.2.2 k x)
  · refine congrArg₂ _ (src_congr (fun h => by rw [e _ _ (tl_lt h) le_rfl]) fun h => ?_) ?_
    · obtain ⟨a, b, c, -⟩ := mp_lt h
      rw [e _ _ a le_self_add, e _ _ b le_self_add, e _ _ c le_self_add]
    · split_ifs with h
      · rfl
      · rw [e _ _ (hd_lt h) le_self_add, e _ _ (tl_lt h) le_self_add]
/-- **The rows R_k(p).** -/
noncomputable def dfRR : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => (RR (v 0) (v 1) : 𝔐.N) := (PfF.fst dfRP).cast fun _ _ _ _ => fst_pair _ _
end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
