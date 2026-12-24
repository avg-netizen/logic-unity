import LogicUnity.CrossRepo.RoadWeakBaseFosNot

/-!
# WEAK BASE: one formula for all models: scripts, read, sources, the order of sources

Members of the classes `Df`, `DfF` for the functions of `RoadWeakBaseFin{Script,Source}`: `dlv`, `dsl`, `dsn`, `dcf`, `ditems`, `dstp`, `dfold`, `dproc`, `drd`, `dsm`, `dsA`, `dcp`, `dcpl`, `dsh`, `dshl`, and **`dsLt`**, the order of sources.
`DfF.recS`: recursion on scripts, with a parameter. For two functions defined together (`cp`, `cpl`; `sh`, `shl`) the formula is for the pair of the values.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false

noncomputable section

/-! ### Scripts -/

section
variable {n k : ℕ} {F G H K L : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dsay : DfF (n := 1) (k := 0) fun _ _ v _ => say (v 0) := by unfold say; dfr
def dseq : DfF (n := 2) (k := 0) fun _ _ v _ => seq (v 0) (v 1) := by unfold seq; dfr
def dloop : DfF (n := 2) (k := 0) fun _ _ v _ => loop (v 0) (v 1) := by unfold loop; dfr
def dpa : DfF (n := 1) (k := 0) fun _ _ v _ => pa (v 0) := by unfold pa; dfr
def dpb : DfF (n := 1) (k := 0) fun _ _ v _ => pb (v 0) := by unfold pb; dfr
def dscr : DfF (n := 5) (k := 0) fun _ _ v _ => scr (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold scr; dfr
end

/-- **Recursion on scripts**, with a parameter. -/
def DfF.recS {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} {z a : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} {b c : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
    (hz : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => z 𝔐 (v 0) (v 1)) (ha : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => a 𝔐 (v 0) (v 1))
    (hb : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1) (v 2) (v 3)) (hc : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => c 𝔐 (v 0) (v 1) (v 2) (v 3))
    (hF : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1))
    (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] i t, F 𝔐 i t = WeakBase.scr t (z 𝔐 i t) (a 𝔐 i t) (b 𝔐 i t (F 𝔐 i (WeakBase.pa t)) (F 𝔐 i (WeakBase.pb t))) (c 𝔐 i t (F 𝔐 i (WeakBase.pa t)) (F 𝔐 i (WeakBase.pb t)))) :
    DfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .recp (fun 𝔐 _ G i t => WeakBase.scr t (z 𝔐 i t) (a 𝔐 i t) (b 𝔐 i t (G i (WeakBase.pa t)) (G i (WeakBase.pb t))) (c 𝔐 i t (G i (WeakBase.pa t)) (G i (WeakBase.pb t))))
    (dscr.app5 (.var 1) (hz.app2 (.var 0) (.var 1)) (ha.app2 (.var 0) (.var 1))
      (hb.app4 (.var 0) (.var 1) (.vl2 (.var 0) (dpa.app1 (.var 1)) 0) (.vl2 (.var 0) (dpb.app1 (.var 1)) 0))
      (hc.app4 (.var 0) (.var 1) (.vl2 (.var 0) (dpa.app1 (.var 1)) 0) (.vl2 (.var 0) (dpb.app1 (.var 1)) 0)))
    hF cl fun _ _ G G' i t h => scr_congr (fun e => by rw [h _ _ (pa_lt e), h _ _ (pb_lt e)]) fun e => by rw [h _ _ (pa_lt e), h _ _ (pb_lt e)]

open Classical in
def dlv : DfF (n := 1) (k := 0) fun _ _ v _ => lv (v 0) :=
  (DfF.recS (F := fun 𝔐 _ _ t => lv t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ _ => 1) (b := fun _ _ _ _ x y => if x = 0 then y else x) (c := fun _ _ _ _ x _ => x) (by dfr) (by dfr) (by dfr) (by dfr)
    (fun 𝔐 _ => fn_lv.app1 (.var 1)) fun 𝔐 _ _ t => lv_def t).app2 (F := fun 𝔐 _ _ t => lv t) .zero (.var 0)
open Classical in
theorem sl_def {𝔐 : Model.{0}} [RCA0 𝔐] (i t : 𝔐.N) : sl i t = scr t 0 (if tl t = i then t else 0) (seq (sl i (pa t)) (sl i (pb t))) (loop (sl i (pa t)) (pb t)) := by
  rw [sl, sl_ex.choose_spec.2]; simp only [tl_cons, hd_cons, iff_true]; rfl
open Classical in
theorem sn_def {𝔐 : Model.{0}} [RCA0 𝔐] (i t : 𝔐.N) : sn i t = scr t 0 (if tl t = i then 0 else t) (seq (sn i (pa t)) (sn i (pb t))) (loop (sn i (pa t)) (pb t)) := by
  rw [sn, sl_ex.choose_spec.2]
  have e : (if tl t = tl (cons 1 i) ↔ hd (cons 1 i) = 0 then t else 0) = if tl t = i then 0 else t := by by_cases h : tl t = i <;> simp [h, one_ne]
  rw [e]; rfl
open Classical in
def dsl : DfF (n := 2) (k := 0) fun _ _ v _ => sl (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ i t => if tl t = i then t else 0) (b := fun _ _ _ _ x y => seq x y) (c := fun _ _ _ t x _ => loop x (pb t)) (by dfr) (by dfr) (by dfr [dseq.app2]) (by dfr [dloop.app2, dpb.app1])
    (fun 𝔐 _ => fn_sl) fun 𝔐 _ => sl_def
open Classical in
def dsn : DfF (n := 2) (k := 0) fun _ _ v _ => sn (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ i t => if tl t = i then 0 else t) (b := fun _ _ _ _ x y => seq x y) (c := fun _ _ _ t x _ => loop x (pb t)) (by dfr) (by dfr) (by dfr [dseq.app2]) (by dfr [dloop.app2, dpb.app1])
    (fun 𝔐 _ => fn_sn) fun 𝔐 _ => sn_def
def dcf : DfF (n := 1) (k := 0) fun _ _ v _ => cf (v 0) :=
  (DfF.recS (F := fun 𝔐 _ _ t => cf t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ _ => om 0 0 0) (b := fun _ _ _ _ x y => ad x y) (c := fun _ _ _ _ x y => mp x y) (by dfr) (by dfr [DfF.om]) (by dfr [dad.app2]) (by dfr [dmp.app2])
    (fun 𝔐 _ => fn_cf.app1 (.var 1)) fun 𝔐 _ _ t => cf_def t).app2 (F := fun 𝔐 _ _ t => cf t) .zero (.var 0)
open Classical in
def ditems : DfF (n := 1) (k := 0) fun _ _ v _ => items (v 0) :=
  (DfF.recS (F := fun 𝔐 _ _ t => items t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ t => cons t 0) (b := fun _ _ _ _ x y => app y x) (c := fun _ _ _ t x _ => if lv (pb t) = 0 then x else cons t 0)
    (by dfr) (by dfr) (by dfr [dapp.app2]) (by dfr [dlv.app1, dpb.app1]) (fun 𝔐 _ => fn_items.app1 (.var 1)) fun 𝔐 _ _ t => items_ex.choose_spec.2 0 t).app2 (F := fun 𝔐 _ _ t => items t) .zero (.var 0)
def dstp : DfF (n := 3) (k := 0) fun _ _ v _ => stp (v 0) (v 1) (v 2) := by
  unfold stp; dfr [dscr.app5, dseq.app2, dloop.app2, dsay.app1, dpa.app1, dpb.app1, dlv.app1, dsl.app2, dsn.app2]
open Classical in
def dfold : DfF (n := 3) (k := 0) fun _ _ v _ => fold (v 0) (v 1) (v 2) :=
  .rec3 (fun _ _ G i x l => if l = 0 then x else stp i (G i x (tl l)) (hd l)) (by dfr [dstp.app3]) (fun _ _ _ _ l => l) (fun _ _ => .var 2) (fun _ _ => fn_fold)
    (fun _ _ i x l => by rw [fold, fold_ex.choose_spec.2, fst_pair, snd_pair]; rfl) fun _ _ G G' i x l h => by
      split_ifs with e
      · rfl
      · rw [h _ _ _ (tl_lt e)]
/-- **process.** -/
def dproc : DfF (n := 3) (k := 0) fun _ _ v _ => proc (v 0) (v 1) (v 2) := by unfold proc; dfr [dfold.app3, ditems.app1]
open Classical in
/-- **read.** -/
def drd : DfF (n := 2) (k := 0) fun _ _ v _ => rd (v 0) (v 1) :=
  .recp (fun _ _ G i w => if w = 0 then 0 else proc i (say (hd w)) (G (i + 1) (tl w))) (by dfr [dproc.app3, dsay.app1]) (fun _ _ => fn_rd) (fun _ _ i w => rd_ex.choose_spec.2 i w) fun _ _ G G' i w h => by
    split_ifs with e
    · rfl
    · rw [h _ _ (tl_lt e)]

/-! ### Sources -/

open Classical in
/-- **The sum of a script**, over a list of expressions. -/
def dsm : DfF (n := 2) (k := 0) fun _ _ v _ => sm (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ E t => if tl t < leng E then tm (nth E (tl t) + 1) 0 0 else tm 0 0 0) (b := fun _ _ _ _ x y => sadd x y) (c := fun _ _ _ t x _ => smul x (cf (pb t)))
    (by dfr) (by dfr [dleng.app1, dnth.app2]) (by dfr [dsadd.app2]) (by dfr [dsmul.app2, dcf.app1, dpb.app1]) (fun 𝔐 _ => fn_sm) fun 𝔐 _ => sm_def
def dmp1 : DfF (n := 1) (k := 0) fun _ _ v _ => mp1 (v 0) := by unfold mp1; dfr
def dmp2 : DfF (n := 1) (k := 0) fun _ _ v _ => mp2 (v 0) := by unfold mp2; dfr
def dmpk : DfF (n := 1) (k := 0) fun _ _ v _ => mpk (v 0) := by unfold mpk; dfr
def dmpw : DfF (n := 1) (k := 0) fun _ _ v _ => mpw (v 0) := by unfold mpw; dfr
open Classical in
/-- `cp` and `cpl` together. -/
def dcpp : DfF (n := 2) (k := 0) fun _ _ v _ => pair (cp (v 0) (v 1)) (cpl (v 0) (v 1)) :=
  .recp (F := fun 𝔐 _ n x => pair (cp n x) (cpl n x))
    (fun _ _ G n x => pair (src x 0 (fst (G (n + 1) (tl x))) (mv n (fst (G n (mp1 x))) (fst (G n (mp2 x))) (sm (snd (G n (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (G n (hd x))) (snd (G n (tl x)))))
    (by dfr [dsrc.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1, dsm.app2, drd.app2, dleng.app1]) (fun 𝔐 _ => .pair fn_cp fn_cpl)
    (fun 𝔐 _ n x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (cp_ex.choose_spec.choose_spec.2.2.1 n x) (cp_ex.choose_spec.choose_spec.2.2.2 n x))
    fun _ _ G G' n x h => by
      refine congrArg₂ pair (src_congr (fun e => by rw [h _ _ (tl_lt e)]) fun e => ?_) ?_
      · obtain ⟨a, b, c, -⟩ := mp_lt e
        rw [h _ _ a, h _ _ b, h _ _ c]
      · split_ifs with e
        · rfl
        · rw [h _ _ (hd_lt e), h _ _ (tl_lt e)]
/-- **The expression of a source.** -/
def dcp : DfF (n := 2) (k := 0) fun _ _ v _ => cp (v 0) (v 1) := dcpp.fst.cast fun _ _ _ _ => fst_pair _ _
def dcpl : DfF (n := 2) (k := 0) fun _ _ v _ => cpl (v 0) (v 1) := dcpp.snd.cast fun _ _ _ _ => snd_pair _ _
/-- **The order of sources.** -/
def dsLt : Df (n := 2) (k := 0) fun _ _ v _ => sLt (v 0) (v 1) := by unfold sLt; dfr [dcE.app2, dcp.app2]


/-! ### The tree of a source -/

open Classical in
def dsA : DfF (n := 2) (k := 0) fun _ _ v _ => sA (v 0) (v 1) :=
  .recp (fun _ _ G T t => scr t (atom 0) (if tl t < leng T then nth T (tl t) else atom 1) (node 0 (G T (pa t)) (G T (pb t)) (atom 0)) (if lv (pa t) = 0 then atom 0 else node 1 (G T (pa t)) (G 0 (pb t)) (atom 0)))
    (by dfr [dscr.app5, dpa.app1, dpb.app1, dlv.app1, dleng.app1, dnth.app2]) (fun _ _ => fn_sA) (fun _ _ T t => sA_ex.choose_spec.2 T t) fun _ _ G G' T t h =>
      scr_congr (fun e => by rw [h _ _ (pa_lt e), h _ _ (pb_lt e)]) fun e => by rw [h _ _ (pa_lt e), h _ _ (pb_lt e)]
open Classical in
/-- `sh` and `shl` together. -/
def dshp : DfF (n := 1) (k := 0) fun _ _ v _ => pair (sh (v 0)) (shl (v 0)) :=
  .rec1 (F := fun 𝔐 _ x => pair (sh x) (shl x))
    (fun _ _ G x => pair (src x (atom (1 + 1)) (node (1 + 1 + 1) (atom 0) (atom 0) (fst (G (tl x)))) (node (1 + 1) (fst (G (mp1 x))) (fst (G (mp2 x))) (sA (snd (G (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (G (hd x))) (snd (G (tl x)))))
    (by dfr [dsrc.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1, dsA.app2, drd.app2, dleng.app1]) (fun _ _ x => x) (fun _ _ => .var 0) (fun 𝔐 _ => .pair fn_sh fn_shl)
    (fun 𝔐 _ x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (sh_ex.choose_spec.choose_spec.2.2.1 x) (sh_ex.choose_spec.choose_spec.2.2.2 x))
    fun _ _ G G' x h => by
      refine congrArg₂ pair (src_congr (fun e => by rw [h _ (tl_lt e)]) fun e => ?_) ?_
      · obtain ⟨a, b, c, -⟩ := mp_lt e
        rw [h _ a, h _ b, h _ c]
      · split_ifs with e
        · rfl
        · rw [h _ (hd_lt e), h _ (tl_lt e)]
/-- **The tree of a source.** -/
def dsh : DfF (n := 1) (k := 0) fun _ _ v _ => sh (v 0) := dshp.fst.cast fun _ _ _ _ => fst_pair _ _
def dshl : DfF (n := 1) (k := 0) fun _ _ v _ => shl (v 0) := dshp.snd.cast fun _ _ _ _ => snd_pair _ _

end
end LogicUnity.CrossRepo.WeakBase.Uni
