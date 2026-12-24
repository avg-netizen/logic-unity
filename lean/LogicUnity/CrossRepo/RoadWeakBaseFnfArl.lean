import LogicUnity.CrossRepo.RoadWeakBaseFnfArr
import LogicUnity.CrossRepo.RoadWeakBaseFnfPow
import LogicUnity.CrossRepo.RoadWeakBaseFosScr

/-!
# WEAK BASE: formulas without set variables: lists, scripts, sources, the tree of a source, the embedding

The definitions of `RoadWeakBaseFosList`, `RoadWeakBaseFosScr`, `RoadWeakBaseLinTree` (`dEmb`), `RoadWeakBaseSocSrc` (`dLs`), as far as covering needs them, in the class `Af` of `RoadWeakBaseFnfArr`: the same clauses, now with tables that are numbers. The names are the same, in the namespace `Fnf.Num`. New are the bounds for the calls, and `dpw`, the power of `RoadWeakBaseFnfPow`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Num
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

/-- Bounds a ≤ b + c for a call. -/
syntax "bd" : tactic
macro_rules
  | `(tactic| bd) => `(tactic| first
      | exact le_rfl | exact le_self_add | exact le_add_self
      | exact (tl_le _).trans le_self_add | exact (tl_le _).trans le_add_self
      | exact (hd_le _).trans le_self_add | exact (hd_le _).trans le_add_self
      | exact (pd_le _).trans le_self_add | exact (pd_le _).trans le_add_self)

noncomputable section
/-! ### Lists -/

open Classical in
def dapp : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => app (v 0) (v 1) :=
  .rec2 (fun _ _ G l k => if l = 0 then k else cons (hd l) (G (tl l) k)) (by aff) (fun _ _ l _ => l) (fun _ _ l k => l + k) (fun _ _ => .var 0) (fun _ _ => .add (.var 0) (.var 1)) (fun _ _ => fn_app)
    (fun _ _ l k => app_ex.choose_spec.2 l k) fun _ _ G G' l k h => by
      split_ifs with e
      · rfl
      · rw [h (tl l) k (tl_lt e) (by bd) (by bd)]
open Classical in
def dnth : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => nth (v 0) (v 1) :=
  .rec2 (fun _ _ G l i => if l = 0 then 0 else if i = 0 then hd l else G (tl l) (pd i)) (by aff) (fun _ _ l _ => l) (fun _ _ l k => l + k) (fun _ _ => .var 0) (fun _ _ => .add (.var 0) (.var 1)) (fun _ _ => fn_nth)
    (fun _ _ l i => nth_ex.choose_spec.2 l i) fun _ _ G G' l i h => by
      split_ifs with e
      · rfl
      · rfl
      · rw [h (tl l) (pd i) (tl_lt e) (by bd) (by bd)]
open Classical in
def dleng : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => leng (v 0) :=
  .reco (fun _ _ G l => if l = 0 then 0 else G (tl l) + 1) (by aff) (fun _ _ => fn_leng)
    (fun _ _ l => leng_ex.choose_spec.2 l) fun _ _ G G' l h => by
      split_ifs with e
      · rfl
      · rw [h _ (tl_lt e)]
def dmns : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => mns (v 0) (v 1) :=
  ⟨(show Af (n := 3) (k := 0) fun 𝔐 _ w _ => (w 2 ≤ w 1 ∧ w 2 + w 0 = w 1) ∨ (w 1 < w 2 ∧ w 0 = 0) by aff).cast fun 𝔐 _ w _ => by
    change _ ↔ w 0 = mns (w 1) (w 2)
    rcases le_or_gt (w 2) (w 1) with h | h
    · refine ⟨?_, fun e => .inl ⟨h, by rw [e]; exact mns_add h⟩⟩
      rintro (⟨-, e⟩ | ⟨l, -⟩)
      · exact RCA0.cancel _ _ _ (e.trans (mns_add h).symm)
      · exact absurd h (not_le.mpr l)
    · rw [mns_lt h]
      exact ⟨fun e => e.elim (fun e => absurd e.1 (not_le.mpr h)) fun e => e.2, fun e => .inr ⟨h, e⟩⟩⟩
/-- Cases on the last constructor of a source. -/
def dsrc : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => src (v 0) (v 1) (v 2) (v 3) := by unfold src; aff
open Classical in
/-- "l is a list." -/
def dLs : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Ls (v 0 : 𝔐.N) :=
  (Af.eqF (AfF.reco (F := fun 𝔐 _ l => if Ls l then 1 else 0) (fun 𝔐 _ G l => if l = 0 ∨ l = cons (hd l) (tl l) ∧ G (tl l) = 1 then 1 else 0) (by afr) (fun 𝔐 _ => .ite sig_ls (.const _) (.const _))
    (fun 𝔐 _ l => by
      have e (x : 𝔐.N) : ((if Ls x then (1 : 𝔐.N) else 0) = 1) = Ls x := by by_cases c : Ls x <;> simp [c, one_ne.symm]
      simp only [e, ← ls_iff]) fun 𝔐 _ G G' l h => by
        by_cases e : l = 0
        · simp [e]
        · simp only [h _ (tl_lt e)]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : Ls (v 0 : 𝔐.N) <;> simp [c, one_ne.symm]
open Classical in
/-- **The power.** -/
def dpw : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => pw (v 0) (v 1) :=
  .recq (fun _ _ G M t => if t = 0 then 1 else G M (pd t) * M) (by afr) (fun _ _ => fn_pw) (fun _ _ M t => pw_ex.choose_spec.2 M t) fun _ _ G G' M t h => by
    by_cases e : t = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]

/-! ### Scripts -/

def dsay : AfF (n := 1) (k := 0) fun _ _ v _ => say (v 0) := by unfold say; afr
def dseq : AfF (n := 2) (k := 0) fun _ _ v _ => seq (v 0) (v 1) := by unfold seq; afr
def dloop : AfF (n := 2) (k := 0) fun _ _ v _ => loop (v 0) (v 1) := by unfold loop; afr
def dpa : AfF (n := 1) (k := 0) fun _ _ v _ => pa (v 0) := by unfold pa; afr
def dpb : AfF (n := 1) (k := 0) fun _ _ v _ => pb (v 0) := by unfold pb; afr
def dscr : AfF (n := 5) (k := 0) fun _ _ v _ => scr (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold scr; afr
/-- **Recursion on scripts**, with a parameter. -/
def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.AfF.recS {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} {z a : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} {b c : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
    (hz : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => z 𝔐 (v 0) (v 1)) (ha : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => a 𝔐 (v 0) (v 1))
    (hb : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1) (v 2) (v 3)) (hc : AfF (n := 4) (k := 0) fun 𝔐 _ v _ => c 𝔐 (v 0) (v 1) (v 2) (v 3))
    (hF : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1))
    (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] i t, F 𝔐 i t = WeakBase.scr t (z 𝔐 i t) (a 𝔐 i t) (b 𝔐 i t (F 𝔐 i (WeakBase.pa t)) (F 𝔐 i (WeakBase.pb t))) (c 𝔐 i t (F 𝔐 i (WeakBase.pa t)) (F 𝔐 i (WeakBase.pb t)))) :
    AfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .recq (fun 𝔐 _ G i t => WeakBase.scr t (z 𝔐 i t) (a 𝔐 i t) (b 𝔐 i t (G i (WeakBase.pa t)) (G i (WeakBase.pb t))) (c 𝔐 i t (G i (WeakBase.pa t)) (G i (WeakBase.pb t))))
    (dscr.app5 (.var 1) (hz.app2 (.var 0) (.var 1)) (ha.app2 (.var 0) (.var 1))
      (hb.app4 (.var 0) (.var 1) (.tv2 (.var 2) (.var 0) (dpa.app1 (.var 1))) (.tv2 (.var 2) (.var 0) (dpb.app1 (.var 1))))
      (hc.app4 (.var 0) (.var 1) (.tv2 (.var 2) (.var 0) (dpa.app1 (.var 1))) (.tv2 (.var 2) (.var 0) (dpb.app1 (.var 1)))))
    hF cl fun _ _ G G' i t h => scr_congr (fun e => by rw [h _ (pa_lt e), h _ (pb_lt e)]) fun e => by rw [h _ (pa_lt e), h _ (pb_lt e)]

open Classical in
def dlv : AfF (n := 1) (k := 0) fun _ _ v _ => lv (v 0) :=
  (AfF.recS (F := fun 𝔐 _ _ t => lv t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ _ => 1) (b := fun _ _ _ _ x y => if x = 0 then y else x) (c := fun _ _ _ _ x _ => x) (by afr) (by afr) (by afr) (by afr)
    (fun 𝔐 _ => fn_lv.app1 (.var 1)) fun 𝔐 _ _ t => lv_def t).app2 (F := fun 𝔐 _ _ t => lv t) .zero (.var 0)
open Classical in
def dsl : AfF (n := 2) (k := 0) fun _ _ v _ => sl (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ i t => if tl t = i then t else 0) (b := fun _ _ _ _ x y => seq x y) (c := fun _ _ _ t x _ => loop x (pb t)) (by afr) (by afr) (by afr [dseq.app2]) (by afr [dloop.app2, dpb.app1])
    (fun 𝔐 _ => fn_sl) fun 𝔐 _ => Uni.sl_def
open Classical in
def dsn : AfF (n := 2) (k := 0) fun _ _ v _ => sn (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ i t => if tl t = i then 0 else t) (b := fun _ _ _ _ x y => seq x y) (c := fun _ _ _ t x _ => loop x (pb t)) (by afr) (by afr) (by afr [dseq.app2]) (by afr [dloop.app2, dpb.app1])
    (fun 𝔐 _ => fn_sn) fun 𝔐 _ => Uni.sn_def
open Classical in
def ditems : AfF (n := 1) (k := 0) fun _ _ v _ => items (v 0) :=
  (AfF.recS (F := fun 𝔐 _ _ t => items t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ t => cons t 0) (b := fun _ _ _ _ x y => app y x) (c := fun _ _ _ t x _ => if lv (pb t) = 0 then x else cons t 0)
    (by afr) (by afr) (by afr [dapp.app2]) (by afr [dlv.app1, dpb.app1]) (fun 𝔐 _ => fn_items.app1 (.var 1)) fun 𝔐 _ _ t => items_ex.choose_spec.2 0 t).app2 (F := fun 𝔐 _ _ t => items t) .zero (.var 0)
def dstp : AfF (n := 3) (k := 0) fun _ _ v _ => stp (v 0) (v 1) (v 2) := by
  unfold stp; afr [dscr.app5, dseq.app2, dloop.app2, dsay.app1, dpa.app1, dpb.app1, dlv.app1, dsl.app2, dsn.app2]
open Classical in
def dfold : AfF (n := 3) (k := 0) fun _ _ v _ => fold (v 0) (v 1) (v 2) :=
  .rec3 (fun _ _ G i x l => if l = 0 then x else stp i (G i x (tl l)) (hd l)) (by afr [dstp.app3]) (fun _ _ _ _ l => l) (fun _ _ i x l => i + x + l) (fun _ _ => .var 2) (fun _ _ => .add (.add (.var 0) (.var 1)) (.var 2)) (fun _ _ => fn_fold)
    (fun _ _ i x l => by rw [fold, fold_ex.choose_spec.2, fst_pair, snd_pair]; rfl) fun _ _ G G' i x l h => by
      split_ifs with e
      · rfl
      · rw [h i x (tl l) (tl_lt e) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)]
/-- **process.** -/
def dproc : AfF (n := 3) (k := 0) fun _ _ v _ => proc (v 0) (v 1) (v 2) := by unfold proc; afr [dfold.app3, ditems.app1]
open Classical in
/-- **read.** -/
def drd : AfF (n := 2) (k := 0) fun _ _ v _ => rd (v 0) (v 1) :=
  .recp (fun _ _ G i w => if w = 0 then 0 else proc i (say (hd w)) (G (i + 1) (tl w))) (by afr [dproc.app3, dsay.app1]) (fun _ _ i _ => i + 1) (fun _ _ => .add (.var 0) (.const _)) (fun _ _ => fn_rd) (fun _ _ i w => rd_ex.choose_spec.2 i w) fun _ _ G G' i w h => by
    split_ifs with e
    · rfl
    · rw [h _ _ (tl_lt e) le_rfl]

/-! ### Sources and trees -/

def dmp1 : AfF (n := 1) (k := 0) fun _ _ v _ => mp1 (v 0) := by unfold mp1; afr
def dmp2 : AfF (n := 1) (k := 0) fun _ _ v _ => mp2 (v 0) := by unfold mp2; afr
def dmpk : AfF (n := 1) (k := 0) fun _ _ v _ => mpk (v 0) := by unfold mpk; afr
def dmpw : AfF (n := 1) (k := 0) fun _ _ v _ => mpw (v 0) := by unfold mpw; afr
open Classical in
def dsA : AfF (n := 2) (k := 0) fun _ _ v _ => sA (v 0) (v 1) :=
  .recp (fun _ _ G T t => scr t (atom 0) (if tl t < leng T then nth T (tl t) else atom 1) (node 0 (G T (pa t)) (G T (pb t)) (atom 0)) (if lv (pa t) = 0 then atom 0 else node 1 (G T (pa t)) (G 0 (pb t)) (atom 0)))
    (by afr [dscr.app5, dpa.app1, dpb.app1, dlv.app1, dleng.app1, dnth.app2]) (fun _ _ T _ => T) (fun _ _ => .var 0) (fun _ _ => fn_sA) (fun _ _ T t => sA_ex.choose_spec.2 T t) fun _ _ G G' T t h =>
      scr_congr (fun e => by rw [h _ _ (pa_lt e) le_rfl, h _ _ (pb_lt e) le_rfl]) fun e => by rw [h _ _ (pa_lt e) le_rfl, h _ _ (pb_lt e) _root_.zero_le]
open Classical in
/-- `sh` and `shl` together. -/
def dshp : AfF (n := 1) (k := 0) fun _ _ v _ => pair (sh (v 0)) (shl (v 0)) :=
  .reco (F := fun 𝔐 _ x => pair (sh x) (shl x))
    (fun _ _ G x => pair (src x (atom (1 + 1)) (node (1 + 1 + 1) (atom 0) (atom 0) (fst (G (tl x)))) (node (1 + 1) (fst (G (mp1 x))) (fst (G (mp2 x))) (sA (snd (G (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (G (hd x))) (snd (G (tl x)))))
    (by afr [dsrc.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1, dsA.app2, drd.app2, dleng.app1]) (fun 𝔐 _ => .pair fn_sh fn_shl)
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
def dsh : AfF (n := 1) (k := 0) fun _ _ v _ => sh (v 0) := dshp.fst.cast fun _ _ _ _ => fst_pair _ _
/-- **s embeds in t.** -/
def dEmb : Af (n := 2) (k := 0) fun 𝔐 _ v _ => Emb (v 0) (v 1) :=
  .rec2 (P := fun _ _ s t => Emb s t) (fun 𝔐 _ R s t => (t = atom (tl t) ∧ s = t) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧
      (R s (t1 t) ∨ R s (t2 t) ∨ R s (t3 t) ∨ (s = node (lb t) (t1 s) (t2 s) (t3 s) ∧ R (t1 s) (t1 t) ∧ R (t2 s) (t2 t) ∧ R (t3 s) (t3 t))))) (by afr)
    (fun _ _ _ t => t) (fun _ _ s t => s + t) (fun _ _ => .var 1) (fun _ _ => .add (.var 0) (.var 1)) (fun _ _ => sig_emb) (fun _ _ _ _ => emb_iff) fun 𝔐 _ R R' s t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · have a1 : t1 s ≤ s := (hd_le _).trans (tl_le _)
        have a2 : t2 s ≤ s := (hd_le _).trans ((tl_le _).trans (tl_le _))
        have a3 : t3 s ≤ s := (tl_le _).trans ((tl_le _).trans (tl_le _))
        have b1 := (t1_lt e).le
        have b2 := (t2_lt e).le
        have b3 := (t3_lt e).le
        have k {q y : 𝔐.N} (l : y < t) (u : q ≤ s) : R q y ↔ R' q y := h q y l (u.trans le_self_add) (l.le.trans le_add_self)
        rw [k (t1_lt e) le_rfl, k (t2_lt e) le_rfl, k (t3_lt e) le_rfl, k (t1_lt e) a1, k (t2_lt e) a2, k (t3_lt e) a3]
end
end LogicUnity.CrossRepo.WeakBase.Fnf.Num
