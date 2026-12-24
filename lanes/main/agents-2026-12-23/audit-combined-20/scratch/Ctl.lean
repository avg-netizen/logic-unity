import LogicUnity.CrossRepo.RoadWeakBaseBatSen
import LogicUnity.CrossRepo.RoadWeakBaseBatStd
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Bat LogicUnity.CrossRepo.WeakBase.Uni LogicUnity.CrossRepo.WeakBase.Urd RCA0
universe u
-- 1. A set that is no step gives the step ε; the sentences ask IsStp first, so they say nothing about it.
example {𝔐 : Model.{0}} [RCA0 𝔐] (X : 𝔐.sets) (h : ¬ IsStp X.1) : st X = eps 𝔐 := by rw [st, dif_neg h]
-- 2. Two sets give the same step iff they are the same function.
example {𝔐 : Model.{0}} [RCA0 𝔐] (X Y : 𝔐.sets) (h : IsStp X.1) (k : IsStp Y.1) (e : st X = st Y) (j : 𝔐.N) : Uni.vl X.1 j = Uni.vl Y.1 j := by rw [← st_T h, ← st_T k, e]
-- 3. A step need not be a shift of one tape: one row (3, j·j; 0) at the place j.
noncomputable example {𝔐 : Model.{u}} [RCA0 𝔐] : Base 𝔐 where
  T j := cons (cons (cons (nu 3) (cons (j * j) 0)) 0) 0
  fn := by rdd
  len j := by rw [leng_cons, leng_cons]
  ne := by rw [leng_cons]; exact succ_ne_zero _
  fst j := by rw [nth_zero, fe, hd_cons, hd_cons, thr_nu]
  wt j _ := .cons ⟨by rw [hd_cons, tl_cons], by rw [hd_cons]; exact ls_cons.mpr (ls_cons.mpr ls_nil)⟩ .nil
-- 4. Conditions at the places j ≥ 5 only are enough: such a function agrees there with a step.
open Classical in
example {𝔐 : Model.{u}} [RCA0 𝔐] (T : 𝔐.N → 𝔐.N) (f : Fn fun v : Fin 1 → 𝔐.N => T (v 0)) (l : ∀ j, nu 5 ≤ j → leng (T j) = leng (T (nu 5))) (n : leng (T (nu 5)) ≠ 0)
    (t : ∀ j, nu 5 ≤ j → fe (nth (T j) 0) = thr) (w : ∀ j, nu 5 ≤ j → Wt (T j)) : ∃ S : Base 𝔐, ∀ j, nu 5 ≤ j → S.T j = T j := by
  have g {j : 𝔐.N} : nu 5 ≤ (if nu 5 ≤ j then j else nu 5) := by split_ifs with h; exacts [h, le_rfl]
  have e (j : 𝔐.N) := l _ (g (j := j))
  let S : Base 𝔐 := { T := fun j => T (if nu 5 ≤ j then j else nu 5), fn := f.app1 (.ite (by rdd) (.var 0) (.const _)), len := fun j => (e j).trans (e 0).symm, ne := by rw [e 0]; exact n, fst := fun j => t _ g, wt := fun j _ => w _ g }
  exact ⟨S, fun j h => congrArg T (if_pos h)⟩
#check @nb_all
#check @Bat.unique_reading
#check @can_le
#check @tp_WO
#check @change
#check @tru_stpWO
#check @Lib.prt_stB
#check @Lib.seg_can
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse LogicUnity.CrossRepo.PointerCover.Stack in
#check @emit_out
#print axioms kt_stpWO_prv
#print axioms Lib.seg_can
#print axioms Lib.badT_seg
