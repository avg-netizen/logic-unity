import LogicUnity.CrossRepo.RoadWeakBaseFosScr
import LogicUnity.CrossRepo.RoadWeakBaseSklWord

/-!
# WEAK BASE: one formula for all models: words, tidy, real, the canonical source

Members of the class `DfF` for the functions of `RoadWeakBaseFinCanon`, up to **`dcan`**.

**The values that are not fixed.** `wsh`, `whi`, `wtg` are chosen from an existence theorem whose clauses speak only of 0 and of `cons a w`. A number that is neither has no clause, so there the value is not fixed, and no formula can be
expected for these three functions on all numbers; the same holds for `wjoin` and `cps`, which use them. All other functions are fixed by their clauses. The words that occur are lists (`Skl.Wl`), and `app w 0` is a list for every w.
So the formulas are for `wsh a n (app w 0)` and so on (`dwsh0`, `dwhi0`, `dwtg0`, `djn0`, `dcps0`), and `pwW`, `dig`, `digs` are expressed by them: `pwW x` and `digs d i s` are lists for all numbers (`wl_pwW`, `wl_digs`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl

set_option autoImplicit false

noncomputable section

/-! ### Words -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a n d w z x k i s : 𝔐.N}
theorem wl_app0 (w : 𝔐.N) : Wl (app w 0) := wl_app wl_nil w
theorem wl_pwW (x : 𝔐.N) : Wl (pwW x) := by
  refine strong1 (R := fun x => Wl (pwW x)) (by rdd [sig_wl.ap1, fn_pwW.app1]) (fun x ih => ?_) x
  rw [pwW, pwW_ex.choose_spec.2]; split_ifs with h
  · exact wl_nil
  · exact wl_join (ih _ (re_lt h)) _ _
theorem wl_digs (d i s : 𝔐.N) : Wl (digs d i s) := by
  refine strong2 (R := fun s i => Wl (digs d i s)) (by rdd [sig_wl.ap1, fn_digs.app3]) (fun s ih i => ?_) s i
  rw [digs, digs_ex.choose_spec.2]; split_ifs with h
  · exact wl_nil
  · exact wl_join (ih _ (tl_lt h) _) _ _
end

/-- The number 3. -/
def dthr {n k : ℕ} : DfF (n := n) (k := k) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; dfr
open Classical in
/-- A function on the letters, applied to the list `app w 0`, with a parameter. -/
def dmap {A f : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (hf : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => f 𝔐 (v 0) (v 1)) (hA : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => A 𝔐 (v 0) (v 1))
    (h0 : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p, A 𝔐 p 0 = 0) (h1 : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p a w, A 𝔐 p (cons a w) = cons (f 𝔐 p a) (A 𝔐 p w)) : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0) (app (v 1) 0) :=
  .recp (F := fun 𝔐 _ p w => A 𝔐 p (app w 0)) (fun 𝔐 _ G p w => if w = 0 then 0 else cons (f 𝔐 p (hd w)) (G p (tl w))) (by dfr [hf.app2]) (fun 𝔐 _ => (hA 𝔐).app2 (.var 0) (fn_app.app2 (.var 1) (.const 0)))
    (fun 𝔐 _ p w => by
      split_ifs with e
      · rw [e, app_nil, h0]
      · rw [app_ne e, h1]) fun _ _ G G' p w h => by
    split_ifs with e
    · rfl
    · rw [h _ _ (tl_lt e)]
open Classical in
def dwsh0 : DfF (n := 3) (k := 0) fun _ _ v _ => wsh (v 0) (v 1) (app (v 2) 0) :=
  (dmap (A := fun 𝔐 _ p w => wsh (fst p) (snd p) w) (f := fun 𝔐 _ p a => if a < fst p then a else a + snd p) (by dfr) (fun 𝔐 _ => by rdd [fn_wsh.app3]) (fun 𝔐 _ _ => wsh_nil _ _) (fun 𝔐 _ _ _ _ => wsh_cons _ _ _ _)).app2
    (F := fun 𝔐 _ p w => wsh (fst p) (snd p) (app w 0)) (.pair (.var 0) (.var 1)) (.var 2) |>.cast fun _ _ _ _ => by rw [fst_pair, snd_pair]
open Classical in
def dwhi0 : DfF (n := 1) (k := 0) fun _ _ v _ => whi (app (v 0) 0) :=
  (dmap (A := fun _ _ _ w => whi w) (f := fun _ _ _ a => if a = 0 then thr else thr + 1 + mns a thr) (by dfr [dthr, dmns.app2]) (fun 𝔐 _ => fn_whi.app1 (.var 1)) (fun 𝔐 _ _ => whi_nil) (fun 𝔐 _ _ _ _ => whi_cons _ _)).app2
    (F := fun _ _ _ w => whi (app w 0)) .zero (.var 0)
open Classical in
def dwtg0 : DfF (n := 2) (k := 0) fun _ _ v _ => wtg (v 0) (app (v 1) 0) :=
  dmap (A := fun 𝔐 _ d w => wtg d w) (f := fun 𝔐 _ d a => if a < thr then d else d + 1 + mns a thr) (by dfr [dthr, dmns.app2]) (fun 𝔐 _ => fn_wtg) (fun 𝔐 _ _ => wtg_nil _) (fun 𝔐 _ _ _ _ => wtg_cons _ _ _)
def djn0 : DfF (n := 3) (k := 0) fun _ _ v _ => wjoin (v 0) (v 1) (app (v 2) 0) :=
  dapp.app2 (F := fun 𝔐 _ l k => app l k) (.var 1) (dwsh0.app3 (F := fun 𝔐 _ d n w => wsh d n (app w 0)) (.var 0) (dleng.app1 (F := fun 𝔐 _ l => leng l) (.var 1)) (.var 2))
open Classical in
def dcps0 : DfF (n := 2) (k := 0) fun _ _ v _ => cps (app (v 0) 0) (v 1) :=
  .recp (F := fun 𝔐 _ w k => cps (app w 0) k) (fun _ _ G w k => if k = 0 then 0 else wjoin thr (G w (pd k)) (app w 0)) (by dfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), dthr])
    (fun 𝔐 _ => fn_cps.app2 (fn_app.app2 (.var 0) (.const 0)) (.var 1)) (fun 𝔐 _ w k => cps_ex.choose_spec.2 (app w 0) k) fun _ _ G G' w k h => by
      split_ifs with e
      · rfl
      · rw [h _ _ (pd_lt e)]
open Classical in
/-- **The word of a notation.** -/
def dpwW : DfF (n := 1) (k := 0) fun _ _ v _ => pwW (v 0) :=
  .rec1 (F := fun 𝔐 _ x => pwW x) (fun _ _ G x => if x = 0 then 0 else wjoin thr (cps (app (cons 0 (whi (app (G (ex x)) 0))) 0) (co x + 1)) (app (G (re x)) 0))
    (by dfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), dcps0.app2 (F := fun 𝔐 _ w k => cps (app w 0) k), dwhi0.app1 (F := fun 𝔐 _ w => whi (app w 0)), dthr, DfF.ex', DfF.co, DfF.re])
    (fun _ _ x => x) (fun _ _ => .var 0) (fun 𝔐 _ => fn_pwW)
    (fun 𝔐 _ x => by
      rw [show app (pwW (re x)) 0 = pwW (re x) from wl_pwW _, show app (pwW (ex x)) 0 = pwW (ex x) from wl_pwW _, show app (cons 0 (whi (pwW (ex x)))) 0 = _ from wl_cons.mpr (whi_spec (wl_pwW _)).1]
      exact pwW_ex.choose_spec.2 x)
    fun _ _ G G' x h => by
      split_ifs with e
      · rfl
      · rw [h _ (ex_lt e), h _ (re_lt e)]
def ddig : DfF (n := 3) (k := 0) fun _ _ v _ => dig (v 0) (v 1) (v 2) :=
  (DfF.cons (.var 1) (dwtg0.app2 (F := fun 𝔐 _ d w => wtg d (app w 0)) (.var 0) (dpwW.app1 (F := fun 𝔐 _ x => pwW x) (.var 2)))).cast fun 𝔐 _ v _ => by rw [show app (pwW (v 2)) 0 = pwW (v 2) from wl_pwW _]; rfl
open Classical in
/-- **The word of a sum.** -/
def ddigs : DfF (n := 3) (k := 0) fun _ _ v _ => digs (v 0) (v 1) (v 2) :=
  .rec3 (F := fun 𝔐 _ d i s => digs d i s) (fun _ _ G d i s => if s = 0 then 0 else wjoin d (dig d i (xp s)) (app (G d (i + 1) (tl s)) 0))
    (by dfr [djn0.app3 (F := fun 𝔐 _ d n w => wjoin d n (app w 0)), ddig.app3]) (fun _ _ _ _ s => s) (fun _ _ => .var 2) (fun 𝔐 _ => fn_digs)
    (fun 𝔐 _ d i s => by rw [show app (digs d (i + 1) (tl s)) 0 = digs d (i + 1) (tl s) from wl_digs _ _ _]; exact digs_ex.choose_spec.2 d i s)
    fun _ _ G G' d i s h => by
      split_ifs with e
      · rfl
      · rw [h _ _ _ (tl_lt e)]

/-! ### tidy -/

def dldg : DfF (n := 1) (k := 0) fun _ _ v _ => ldg (v 0) := by unfold ldg; dfr
def dclp : DfF (n := 4) (k := 0) fun _ _ v _ => clp (v 0) (v 1) (v 2) (v 3) := by unfold clp; dfr [dcE.app2, dldg.app1]
open Classical in
/-- `tid` and `tidl` together. -/
def dtidp : DfF (n := 1) (k := 0) fun _ _ v _ => pair (tid (v 0)) (tidl (v 0)) :=
  .rec1 (F := fun 𝔐 _ x => pair (tid x) (tidl x))
    (fun _ _ G x => pair (if x = 0 then 0 else clp (hd x) (fst (G (t1 x))) (fst (G (t2 x))) (snd (G (t3 x)))) (if x = 0 then 0 else tm (if op x = 0 then 0 else fst (G (ato x)) + 1) (xp x) (snd (G (tl x)))))
    (by dfr [dclp.app4]) (fun _ _ x => x) (fun _ _ => .var 0) (fun 𝔐 _ => .pair fn_tid fn_tidl)
    (fun 𝔐 _ x => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (tid_ex.choose_spec.choose_spec.2.2.1 x) (tid_ex.choose_spec.choose_spec.2.2.2 x))
    fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp only [if_pos e]
      · simp only [if_neg e, h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e), h _ (ato_lt e), h _ (tl_lt e)]
def dtid : DfF (n := 1) (k := 0) fun _ _ v _ => tid (v 0) := dtidp.fst.cast fun _ _ _ _ => fst_pair _ _
def dtidl : DfF (n := 1) (k := 0) fun _ _ v _ => tidl (v 0) := dtidp.snd.cast fun _ _ _ _ => snd_pair _ _

/-! ### real, and the canonical source -/

def drai : DfF (n := 1) (k := 0) fun _ _ v _ => rai (v 0) := by unfold rai; dfr
def dmov : DfF (n := 4) (k := 0) fun _ _ v _ => mov (v 0) (v 1) (v 2) (v 3) := by unfold mov; dfr
open Classical in
def drais : DfF (n := 2) (k := 0) fun _ _ v _ => rais (v 0) (v 1) :=
  .recp (fun _ _ G p k => if k = 0 then p else rai (G p (pd k))) (by dfr [drai.app1]) (fun 𝔐 _ => fn_rais) (fun 𝔐 _ p k => rais_ex.choose_spec.2 p k) fun _ _ G G' p k h => by
    split_ifs with e
    · rfl
    · rw [h _ _ (pd_lt e)]
open Classical in
/-- `rea` and `real` together. -/
def dreap : DfF (n := 2) (k := 0) fun _ _ v _ => pair (rea (v 0) (v 1)) (real (v 0) (v 1)) :=
  .recp (F := fun 𝔐 _ i u => pair (rea i u) (real i u))
    (fun _ _ G i u => pair (if u = 0 then 0 else rais (mov (fst (G (hd u) (t1 u))) (fst (G (hd u) (t2 u))) (snd (G (hd u) (t3 u))) (digs (leng (t3 u)) 0 (t3 u))) (mns (hd u) i))
      (if u = 0 then 0 else cons (if op u = 0 then 0 else fst (G i (ato u))) (snd (G i (tl u)))))
    (by dfr [drais.app2, dmov.app4, ddigs.app3, dleng.app1, dmns.app2]) (fun 𝔐 _ => .pair fn_rea fn_real)
    (fun 𝔐 _ i u => by
      simp only [fst_pair, snd_pair]
      exact congrArg₂ pair (rea_ex.choose_spec.choose_spec.2.2.1 i u) (rea_ex.choose_spec.choose_spec.2.2.2 i u))
    fun _ _ G G' i u h => by
      by_cases e : u = 0
      · simp only [if_pos e]
      · simp only [if_neg e, h _ _ (t1_lt e), h _ _ (t2_lt e), h _ _ (t3_lt e), h _ _ (ato_lt e), h _ _ (tl_lt e)]
def drea : DfF (n := 2) (k := 0) fun _ _ v _ => rea (v 0) (v 1) := dreap.fst.cast fun _ _ _ _ => fst_pair _ _
def dreal : DfF (n := 2) (k := 0) fun _ _ v _ => real (v 0) (v 1) := dreap.snd.cast fun _ _ _ _ => snd_pair _ _
/-- **The canonical source.** -/
def dcan : DfF (n := 1) (k := 0) fun _ _ v _ => can (v 0) := by unfold can; dfr [drea.app2, dtid.app1, dcp.app2]
end
end LogicUnity.CrossRepo.WeakBase.Uni
