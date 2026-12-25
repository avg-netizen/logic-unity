import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFosCan
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsSen
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons

/-!
# WEAK BASE, the separation: the order of N₀ as ∃z θ with θ bounded

* `dcE`, `dcp`, `dcan`, **`dCod`**: the comparison of notations, the expression of a source, the canonical source, "U is a canonical code", in the class `Pf` of `RoadWeakBasePitArr`: in all models of RCA₀ one formula ∃z θ, θ bounded, and one for the negation. Made from `RoadWeakBaseFiniteEqArith` by a script (`port.py`).
* `pcW`, `pNFW`: the comparison of the notations of `RoadWeakBaseNextEpsNot`, and "a is a notation in normal form".
* **`Lm`**: the formula "y and x are in N₀ and y is before x", y the variable 0, x the variable 1. It has the form ∃z θ, θ bounded, and no set variable (`Lm_shape`, `ar_Lm`). **`sat_Lm`**: what it says in every model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.SepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### Notations -/

open Classical in
def dcO : PfO (n := 2) (k := 0) fun _ _ v _ => cO (v 0) (v 1) := by unfold cO; pfr
open Classical in
def dcN : PfO (n := 2) (k := 0) fun _ _ v _ => cN (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cN a b)) (fun _ _ G a b => onum (if a = 0 then (if b = 0 then .eq else .lt) else if b = 0 then .gt else
      sel (ofnum (G (hd a) (hd b))) .lt (sel (cO (hd (tl a)) (hd (tl b))) .lt (ofnum (G (tl (tl a)) (tl (tl b)))) .gt) .gt))
    (by pfr [PfO.app2 dcO]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cN.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cN_def])
    (fun _ _ G G' a b h => by
      split_ifs with a0 b0 b0
      · rfl
      · rfl
      · rfl
      · rw [h _ _ (add_lt_add (hd_lt a0) (hd_lt b0)) (by bd) (by bd), h _ _ (add_lt_add ((tl_le _).trans_lt (tl_lt a0)) ((tl_le _).trans_lt (tl_lt b0))) (((tl_le _).trans (tl_le _)).trans le_self_add) (((tl_le _).trans (tl_le _)).trans le_add_self)]))

def pfOm {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => WeakBase.om (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  .cons h (.cons (.add l .one) m)
def pfEx {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.ex (F 𝔐 v V) := h.hd
def pfCo {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.co (F 𝔐 v V) := h.tl.hd.pd
def pfRe {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.re (F 𝔐 v V) := h.tl.tl

open Classical in
def dins : PfF (n := 3) (k := 0) fun _ _ v _ => ins (v 0) (v 1) (v 2) := by unfold ins; pfr [pfOm, pfEx, pfCo, pfRe, PfO.app2 dcN]
open Classical in
def dad : PfF (n := 2) (k := 0) fun _ _ v _ => ad (v 0) (v 1) :=
  .rec2 (F := fun _ _ a b => ad a b) (fun _ _ G a b => if a = 0 then b else ins (ex a) (co a) (G (re a) b)) (by pfr [PfF.app3 dins, pfEx, pfCo, pfRe]) (fun _ _ a _ => a) (fun _ _ a b => a + b) (.var 0) (.add (.var 0) (.var 1)) (fun _ _ => fn_ad)
    (fun _ _ => ad_ex.choose_spec.2) fun _ _ G G' a b h => by
      split_ifs with a0
      · rfl
      · rw [h _ _ (re_lt a0) ((re_lt a0).le.trans le_self_add) (by bd)]
open Classical in
def dmp : PfF (n := 2) (k := 0) fun _ _ v _ => mp (v 0) (v 1) := by unfold mp; pfr [pfOm, pfEx, PfF.app2 dad]

/-! ### The comparator -/

open Classical in
/-- Both comparisons as one function. -/
def dcEC : PfF (n := 2) (k := 0) fun _ _ v _ => pair (onum (cE (v 0) (v 1))) (onum (cC (v 0) (v 1))) :=
  .rec2 (F := fun _ _ u v => pair (onum (cE u v)) (onum (cC u v)))
    (fun _ _ G u v => pair (onum (SE (fun a b => ofnum (fst (G a b))) (fun a b => ofnum (snd (G a b))) u v)) (onum (SC (fun a b => ofnum (fst (G a b))) (fun a b => ofnum (snd (G a b))) u v)))
    (by simp only [SE, SC, ST, S1, S2, S3]; pfr [PfO.app2 dcN]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cE.app2, ofn_cC.app2])
    (fun _ _ u v => by simp only [fst_pair, snd_pair, ofnum_onum]; rw [← cE_def, ← cC_def])
    fun _ _ G G' u v h => by
      have := S_congr (E := fun a b => ofnum (fst (G a b))) (E' := fun a b => ofnum (fst (G' a b))) (C := fun a b => ofnum (snd (G a b))) (C' := fun a b => ofnum (snd (G' a b))) (u := u) (v := v)
        (fun a b l => by simp only [h a b l (le_self_add.trans l.le) (le_add_self.trans l.le)]) (fun a b l => by simp only [h a b l (le_self_add.trans l.le) (le_add_self.trans l.le)])
      rw [this.1, this.2]
open Classical in
def dcE : PfO (n := 2) (k := 0) fun _ _ v _ => cE (v 0) (v 1) := .ofF (dcEC.fst.cast fun _ _ _ _ => fst_pair _ _)
open Classical in
def dcC : PfO (n := 2) (k := 0) fun _ _ v _ => cC (v 0) (v 1) := .ofF (dcEC.snd.cast fun _ _ _ _ => snd_pair _ _)

/-! ### The operations on sums -/

open Classical in
def dST : PfO (n := 2) (k := 0) fun _ _ v _ => ST cE (v 0) (v 1) := by unfold ST; pfr [PfO.app2 dcE, PfO.app2 dcN]
open Classical in
def dson : PfF (n := 2) (k := 0) fun _ _ v _ => son (v 0) (v 1) :=
  .rec2 (F := fun _ _ x y => son x y) (fun _ _ G x y => if x = 0 then y else sel (ST cE x y) y (cons (hd x) (G (tl x) y)) (cons (hd x) (G (tl x) y))) (by pfr [PfO.app2 dST]) (fun _ _ x _ => x) (fun _ _ x y => x + y) (.var 0) (.add (.var 0) (.var 1)) (fun _ _ => fn_son)
    (fun _ _ => son_ex.choose_spec.2) fun _ _ G G' l k h => by
    split_ifs with l0
    · rfl
    · rw [h _ _ (tl_lt l0) (by bd) (by bd)]
open Classical in
def dsadd : PfF (n := 2) (k := 0) fun _ _ v _ => sadd (v 0) (v 1) := by unfold sadd; pfr [PfF.app2 dson]
open Classical in
def dsmul : PfF (n := 2) (k := 0) fun _ _ v _ => smul (v 0) (v 1) := by unfold smul; pfr [PfF.app2 dad]

/-! ### The expression of a source -/

def dcf : PfF (n := 1) (k := 0) fun _ _ v _ => cf (v 0) :=
  (PfF.recS (F := fun 𝔐 _ _ t => cf t) (z := fun _ _ _ _ => 0) (a := fun _ _ _ _ => om 0 0 0) (b := fun _ _ _ _ x y => ad x y) (c := fun _ _ _ _ x y => mp x y) (by pfr) (by pfr [pfOm]) (by pfr [dad.app2]) (by pfr [dmp.app2])
    (fun 𝔐 _ => fn_cf.app1 (.var 1)) fun 𝔐 _ _ t => cf_def t).app2 (F := fun 𝔐 _ _ t => cf t) .zero (.var 0)
open Classical in
/-- **The sum of a script**, over a list of expressions. -/
def dsm : PfF (n := 2) (k := 0) fun _ _ v _ => sm (v 0) (v 1) :=
  .recS (z := fun _ _ _ _ => 0) (a := fun _ _ E t => if tl t < leng E then tm (nth E (tl t) + 1) 0 0 else tm 0 0 0) (b := fun _ _ _ _ x y => sadd x y) (c := fun _ _ _ t x _ => smul x (cf (pb t)))
    (by pfr) (by pfr [dleng.app1, dnth.app2]) (by pfr [dsadd.app2]) (by pfr [dsmul.app2, dcf.app1, dpb.app1]) (fun 𝔐 _ => fn_sm) fun 𝔐 _ => sm_def
open Classical in
/-- `cp` and `cpl` together. -/
def dcpp : PfF (n := 2) (k := 0) fun _ _ v _ => pair (cp (v 0) (v 1)) (cpl (v 0) (v 1)) :=
  .recp (F := fun 𝔐 _ n x => pair (cp n x) (cpl n x))
    (fun _ _ G n x => pair (src x 0 (fst (G (n + 1) (tl x))) (mv n (fst (G n (mp1 x))) (fst (G n (mp2 x))) (sm (snd (G n (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (G n (hd x))) (snd (G n (tl x)))))
    (by pfr [dsrc.app4, dmp1.app1, dmp2.app1, dmpk.app1, dmpw.app1, dsm.app2, drd.app2, dleng.app1]) (fun _ _ n _ => n + 1) (.add (.var 0) .one) (fun 𝔐 _ => .pair fn_cp fn_cpl)
    (fun 𝔐 _ n x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (cp_ex.choose_spec.choose_spec.2.2.1 n x) (cp_ex.choose_spec.choose_spec.2.2.2 n x))
    fun _ _ G G' n x h => by
      refine congrArg₂ pair (src_congr (fun e => by rw [h _ _ (tl_lt e) le_rfl]) fun e => ?_) ?_
      · obtain ⟨a, b, c, -⟩ := mp_lt e
        rw [h _ _ a le_self_add, h _ _ b le_self_add, h _ _ c le_self_add]
      · split_ifs with e
        · rfl
        · rw [h _ _ (hd_lt e) le_self_add, h _ _ (tl_lt e) le_self_add]
/-- **The expression of a source.** -/
def dcp : PfF (n := 2) (k := 0) fun _ _ v _ => cp (v 0) (v 1) := dcpp.fst.cast fun _ _ _ _ => fst_pair _ _
def dcpl : PfF (n := 2) (k := 0) fun _ _ v _ => cpl (v 0) (v 1) := dcpp.snd.cast fun _ _ _ _ => snd_pair _ _

/-! ### Words, tidy, real, the canonical source -/

/-- The number 3. -/
def dthr {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; pfr
open Classical in
/-- A function on the letters, applied to the list `app w 0`, with a parameter. -/
def dmap {A f : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (hf : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => f 𝔐 (v 0) (v 1)) (hA : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => A 𝔐 (v 0) (v 1))
    (h0 : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p, A 𝔐 p 0 = 0) (h1 : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p a w, A 𝔐 p (cons a w) = cons (f 𝔐 p a) (A 𝔐 p w)) : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0) (app (v 1) 0) :=
  .recq (F := fun 𝔐 _ p w => A 𝔐 p (app w 0)) (fun 𝔐 _ G p w => if w = 0 then 0 else cons (f 𝔐 p (hd w)) (G p (tl w))) (by pfr [hf.app2]) (fun 𝔐 _ => (hA 𝔐).app2 (.var 0) (fn_app.app2 (.var 1) (.const 0)))
    (fun 𝔐 _ p w => by
      split_ifs with e
      · rw [e, app_nil, h0]
      · rw [Skl.app_ne e, h1]) fun _ _ G G' p w h => by
    split_ifs with e
    · rfl
    · rw [h _ (tl_lt e)]
open Classical in
def dwsh0 : PfF (n := 3) (k := 0) fun _ _ v _ => wsh (v 0) (v 1) (app (v 2) 0) :=
  (dmap (A := fun 𝔐 _ p w => wsh (fst p) (snd p) w) (f := fun 𝔐 _ p a => if a < fst p then a else a + snd p) (by pfr) (fun 𝔐 _ => by rdd [fn_wsh.app3]) (fun 𝔐 _ _ => wsh_nil _ _) (fun 𝔐 _ _ _ _ => wsh_cons _ _ _ _)).app2
    (F := fun 𝔐 _ p w => wsh (fst p) (snd p) (app w 0)) (.pair (.var 0) (.var 1)) (.var 2) |>.cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
open Classical in
def dwhi0 : PfF (n := 1) (k := 0) fun _ _ v _ => whi (app (v 0) 0) :=
  (dmap (A := fun _ _ _ w => whi w) (f := fun _ _ _ a => if a = 0 then thr else thr + 1 + mns a thr) (by pfr [dthr, dmns.app2]) (fun 𝔐 _ => fn_whi.app1 (.var 1)) (fun 𝔐 _ _ => whi_nil) (fun 𝔐 _ _ _ _ => whi_cons _ _)).app2
    (F := fun _ _ _ w => whi (app w 0)) .zero (.var 0)
open Classical in
def dwtg0 : PfF (n := 2) (k := 0) fun _ _ v _ => wtg (v 0) (app (v 1) 0) :=
  dmap (A := fun 𝔐 _ d w => wtg d w) (f := fun 𝔐 _ d a => if a < thr then d else d + 1 + mns a thr) (by pfr [dthr, dmns.app2]) (fun 𝔐 _ => fn_wtg) (fun 𝔐 _ _ => wtg_nil _) (fun 𝔐 _ _ _ _ => wtg_cons _ _ _)
def djn0 : PfF (n := 3) (k := 0) fun _ _ v _ => wjoin (v 0) (v 1) (app (v 2) 0) :=
  dapp.app2 (F := fun 𝔐 _ l k => app l k) (.var 1) (dwsh0.app3 (F := fun 𝔐 _ d n w => wsh d n (app w 0)) (.var 0) (dleng.app1 (F := fun 𝔐 _ l => leng l) (.var 1)) (.var 2))
open Classical in
def dcps0 : PfF (n := 2) (k := 0) fun _ _ v _ => cps (app (v 0) 0) (v 1) :=
  .recq (F := fun 𝔐 _ w k => cps (app w 0) k) (fun _ _ G w k => if k = 0 then 0 else wjoin thr (G w (pd k)) (app w 0)) (by pfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), dthr])
    (fun 𝔐 _ => fn_cps.app2 (fn_app.app2 (.var 0) (.const 0)) (.var 1)) (fun 𝔐 _ w k => cps_ex.choose_spec.2 (app w 0) k) fun _ _ G G' w k h => by
      split_ifs with e
      · rfl
      · rw [h _ (pd_lt e)]
open Classical in
/-- **The word of a notation.** -/
def dpwW : PfF (n := 1) (k := 0) fun _ _ v _ => pwW (v 0) :=
  .rec1 (F := fun 𝔐 _ x => pwW x) (fun _ _ G x => if x = 0 then 0 else wjoin thr (cps (app (cons 0 (whi (app (G (ex x)) 0))) 0) (co x + 1)) (app (G (re x)) 0))
    (by pfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), dcps0.app2 (F := fun 𝔐 _ w k => cps (app w 0) k), dwhi0.app1 (F := fun 𝔐 _ w => whi (app w 0)), dthr, pfEx, pfCo, pfRe])
    (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) (fun 𝔐 _ => fn_pwW)
    (fun 𝔐 _ x => by
      rw [show app (pwW (re x)) 0 = pwW (re x) from Uni.wl_pwW _, show app (pwW (ex x)) 0 = pwW (ex x) from Uni.wl_pwW _, show app (cons 0 (whi (pwW (ex x)))) 0 = _ from wl_cons.mpr (whi_spec (Uni.wl_pwW _)).1]
      exact pwW_ex.choose_spec.2 x)
    fun _ _ G G' x h => by
      split_ifs with e
      · rfl
      · rw [h _ (ex_lt e) (ex_lt e), h _ (re_lt e) (re_lt e)]
def ddig : PfF (n := 3) (k := 0) fun _ _ v _ => dig (v 0) (v 1) (v 2) :=
  (PfF.cons (.var 1) (dwtg0.app2 (F := fun 𝔐 _ d w => wtg d (app w 0)) (.var 0) (dpwW.app1 (F := fun 𝔐 _ x => pwW x) (.var 2)))).cast fun 𝔐 _ v _ => by rw [show app (pwW (v 2)) 0 = pwW (v 2) from Uni.wl_pwW _]; rfl
open Classical in
/-- **The word of a sum.** -/
def ddigs : PfF (n := 3) (k := 0) fun _ _ v _ => digs (v 0) (v 1) (v 2) :=
  .rec3 (F := fun 𝔐 _ d i s => digs d i s) (fun _ _ G d i s => if s = 0 then 0 else wjoin d (dig d i (xp s)) (app (G d (i + 1) (tl s)) 0))
    (by pfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), ddig.app3]) (fun _ _ _ _ s => s) (fun _ _ d i s => d + (i + 1) + s) (.var 2) (.add (.add (.var 0) (.add (.var 1) .one)) (.var 2)) (fun 𝔐 _ => fn_digs)
    (fun 𝔐 _ d i s => by rw [show app (digs d (i + 1) (tl s)) 0 = digs d (i + 1) (tl s) from Uni.wl_digs _ _ _]; exact digs_ex.choose_spec.2 d i s)
    fun _ _ G G' d i s h => by
      split_ifs with e
      · rfl
      · rw [h _ _ _ (tl_lt e) (le_self_add.trans le_self_add) (le_add_self.trans le_self_add) (by bd)]

/-! ### tidy -/

def dldg : PfF (n := 1) (k := 0) fun _ _ v _ => ldg (v 0) := by unfold ldg; pfr
def dclp : PfF (n := 4) (k := 0) fun _ _ v _ => clp (v 0) (v 1) (v 2) (v 3) := by unfold clp; pfr [dcE.app2, dldg.app1]
open Classical in
/-- `tid` and `tidl` together. -/
def dtidp : PfF (n := 1) (k := 0) fun _ _ v _ => pair (tid (v 0)) (tidl (v 0)) :=
  .rec1 (F := fun 𝔐 _ x => pair (tid x) (tidl x))
    (fun _ _ G x => pair (if x = 0 then 0 else clp (hd x) (fst (G (t1 x))) (fst (G (t2 x))) (snd (G (t3 x)))) (if x = 0 then 0 else tm (if op x = 0 then 0 else fst (G (ato x)) + 1) (xp x) (snd (G (tl x)))))
    (by pfr [dclp.app4]) (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) (fun 𝔐 _ => .pair fn_tid fn_tidl)
    (fun 𝔐 _ x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (tid_ex.choose_spec.choose_spec.2.2.1 x) (tid_ex.choose_spec.choose_spec.2.2.2 x))
    fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp only [if_pos e]
      · simp only [if_neg e, h _ (t1_lt e) (t1_lt e), h _ (t2_lt e) (t2_lt e), h _ (t3_lt e) (t3_lt e), h _ (ato_lt e) (ato_lt e), h _ (tl_lt e) (tl_lt e)]
def dtid : PfF (n := 1) (k := 0) fun _ _ v _ => tid (v 0) := dtidp.fst.cast fun _ _ _ _ => fst_pair _ _
def dtidl : PfF (n := 1) (k := 0) fun _ _ v _ => tidl (v 0) := dtidp.snd.cast fun _ _ _ _ => snd_pair _ _

/-! ### real, and the canonical source -/

open Classical in
def drais : PfF (n := 2) (k := 0) fun _ _ v _ => rais (v 0) (v 1) :=
  .recq (fun _ _ G p k => if k = 0 then p else rai (G p (pd k))) (by pfr [drai.app1]) (fun 𝔐 _ => fn_rais) (fun 𝔐 _ p k => rais_ex.choose_spec.2 p k) fun _ _ G G' p k h => by
    split_ifs with e
    · rfl
    · rw [h _ (pd_lt e)]
open Classical in
/-- `rea` and `real` together. -/
def dreap : PfF (n := 2) (k := 0) fun _ _ v _ => pair (rea (v 0) (v 1)) (real (v 0) (v 1)) :=
  .recp (F := fun 𝔐 _ i u => pair (rea i u) (real i u))
    (fun _ _ G i u => pair (if u = 0 then 0 else rais (mov (fst (G (hd u) (t1 u))) (fst (G (hd u) (t2 u))) (snd (G (hd u) (t3 u))) (digs (leng (t3 u)) 0 (t3 u))) (mns (hd u) i))
      (if u = 0 then 0 else cons (if op u = 0 then 0 else fst (G i (ato u))) (snd (G i (tl u)))))
    (by pfr [drais.app2, dmov.app4, ddigs.app3, dleng.app1, dmns.app2]) (fun _ _ i u => i + u) (.add (.var 0) (.var 1)) (fun 𝔐 _ => .pair fn_rea fn_real)
    (fun 𝔐 _ i u => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (rea_ex.choose_spec.choose_spec.2.2.1 i u) (rea_ex.choose_spec.choose_spec.2.2.2 i u))
    fun _ _ G G' i u h => by
      by_cases e : u = 0
      · simp only [if_pos e]
      · simp only [if_neg e, h _ _ (t1_lt e) ((hd_le u).trans le_add_self), h _ _ (t2_lt e) ((hd_le u).trans le_add_self), h _ _ (t3_lt e) ((hd_le u).trans le_add_self), h _ _ (ato_lt e) (le_self_add : i ≤ i + u), h _ _ (tl_lt e) (le_self_add : i ≤ i + u)]
def drea : PfF (n := 2) (k := 0) fun _ _ v _ => rea (v 0) (v 1) := dreap.fst.cast fun _ _ _ _ => fst_pair _ _
def dreal : PfF (n := 2) (k := 0) fun _ _ v _ => real (v 0) (v 1) := dreap.snd.cast fun _ _ _ _ => snd_pair _ _
/-- **The canonical source.** -/
def dcan : PfF (n := 1) (k := 0) fun _ _ v _ => can (v 0) := by unfold can; pfr [drea.app2, dtid.app1, dcp.app2]

/-! ### Canonical codes -/

def dsLt : Pf (n := 2) (k := 0) fun _ _ v _ => sLt (v 0) (v 1) := by unfold sLt; pfr [dcE.app2, dcp.app2]
def dfPrt : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => (prt (v 0) : 𝔐.N) := by unfold prt; pfr [dfStm, dapp.app2, dfRR.app2, dcan.app1]
/-- **"U is a canonical code"**, without a set variable. -/
def dCod : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Cod (v 0 : 𝔐.N) := by unfold Cod; pfr [dfPrs.app1, dfPrt.app1, dfSrcT.app1]

/-! ### The notations with K -/

section
open LogicUnity.CrossRepo.WeakBase.NxE
open Classical in
def pfEe : PfF (n := 1) (k := 0) fun _ _ v _ => ee (v 0) := by unfold ee; pfr
open Classical in
def pfRr : PfF (n := 1) (k := 0) fun _ _ v _ => rr (v 0) := by unfold rr; pfr
def pfVA : PfF (n := 1) (k := 0) fun _ _ v _ => vA (v 0) := by unfold vA; exact dcp.app2 .zero (dfSrcT.app1 (.pd (.var 0)))
open Classical in
def pcAt : PfO (n := 2) (k := 0) fun _ _ v _ => cAt (v 0) (v 1) := by unfold cAt; pfr [PfO.app2 dcE, pfVA.app1]
/-- **The comparison of notations**, by its clauses. -/
def pcW : PfO (n := 2) (k := 0) fun _ _ v _ => cW (v 0) (v 1) :=
  .ofF (.rec2 (F := fun _ _ a b => onum (cW a b)) (fun _ _ G a b => onum (CW (fun a b => ofnum (G a b)) a b))
    (by simp only [CW]; pfr [PfO.app2 pcAt, pfEe.app1, pfRr.app1]) (fun _ _ a b => a + b) (fun _ _ a b => a + b) (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd [ofn_cW.app2])
    (fun _ _ a b => by simp only [ofnum_onum]; rw [cW_def])
    (fun _ _ G G' a b h => congrArg onum (CW_congr fun x y l => by rw [h _ _ l (le_self_add.trans l.le) (le_add_self.trans l.le)])))
/-- "a is before b." -/
def pwLt : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => NxE.nLt (v 0 : 𝔐.N) (v 1) := by unfold NxE.nLt; pfr [PfO.app2 pcW]
/-- **"a is a notation in normal form."** -/
def pNFW : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => NFW (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R a => a = 0 ∨ (hd a = 0 ∧ a = aA (tl a) ∧ (tl a = 0 ∨ Cod (pd (tl a)))) ∨
      (hd a ≠ 0 ∧ a = NxE.sm (ee a) (rr a) ∧ (R (ee a) ∧ R (rr a)) ∧ (rr a = 0 → ee a = 0 ∨ hd (ee a) ≠ 0) ∧ (rr a = 0 ∨ ¬ cW (ee (rr a)) (ee a) = .gt)))
    (by simp only [aA, NxE.sm, ne_eq]; pfr [PfO.app2 pcW, pfEe.app1, pfRr.app1, dCod.ap1])
    (fun _ _ => sig_nfw) (fun _ _ _ => nfw_def) fun 𝔐 _ R R' x h => by
      by_cases e : x = 0
      · simp [e]
      by_cases k : hd x = 0
      · simp [k]
      · rw [h _ (ee_lt e k), h _ (rr_lt e)]
/-- "a is a notation below K." -/
def pN0 : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => N0 (v 0 : 𝔐.N) := by unfold N0 aA; pfr [pNFW.ap1, pwLt.ap2]
/-- "y and x are in N₀ and y is before x." -/
def Bef {𝔐 : Model.{0}} [RCA0 𝔐] (y x : 𝔐.N) : Prop := (N0 y ∧ N0 x) ∧ NxE.nLt y x
def pBef : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Bef (v 0 : 𝔐.N) (v 1) := by unfold Bef; pfr [pN0.ap1, pwLt.ap2]
end
/-- **The order of N₀ as a formula**: y, the variable 0, and x, the variable 1, are in N₀, and y is before x. -/
def Lm : Fml Tm 2 0 := pBef.pos.θ.ex
theorem Lm_shape : ∃ θ : Fml Tm 3 0, Bdd θ ∧ Lm = θ.ex := ⟨_, pBef.pos.b, rfl⟩
theorem ar_Lm : Gtz.Ar Lm = true := show Gtz.Ar pBef.pos.θ = true from ar_bdd pBef.pos.b rfl
/-- **What it says in every model of RCA₀.** -/
theorem sat_Lm (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets) : Sat Lm v V ↔ Bef (v 0) (v 1) := sat_ex.trans (pBef.pos.sat 𝔐 v V).symm
end
end LogicUnity.CrossRepo.WeakBase.SepG
#print axioms LogicUnity.CrossRepo.WeakBase.SepG.sat_Lm
