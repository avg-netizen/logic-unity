import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseRstCov
open LogicUnity.CrossRepo.WeakBase RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-! audit-finite-2 -/
/-- In every model the seed has a canonical code: the set of codes in `cod_lin` and `kt_wo` is not empty. -/
theorem cod_seed : Cod (prt (0 : 𝔐.N)) := by
  have cz : can (0 : 𝔐.N) = 0 := by rw [can, cp_seed, tid_seed, rea_seed]
  have e : prt (0 : 𝔐.N) = app stm fac := by rw [prt, cz, RR_seed]
  have l3 : leng (stm : 𝔐.N) = nu 3 := by simp [stm, li, nu]
  have tk (l k : 𝔐.N) : tak (app l k) (leng l) = tak l (leng l) ∧ drp (app l k) (leng l) = k := by
    refine strong1 (R := fun l => tak (app l k) (leng l) = tak l (leng l) ∧ drp (app l k) (leng l) = k) (by rdd [fn_tak.app2, fn_drp.app2, fn_app.app2, fn_leng.app1]) (fun l ih => ?_) l
    by_cases h : l = 0
    · subst h; rw [leng_nil, app_nil]
      exact ⟨by rw [tak, tak_ex.choose_spec.2, if_pos (.inr rfl), tak, tak_ex.choose_spec.2, if_pos (.inr rfl)], by rw [drp, drp_ex.choose_spec.2, if_pos (.inr rfl)]⟩
    · have a := Skl.app_ne h k
      rw [leng_ne h, a, tak_ne (cons_ne _ _), drp_ne (cons_ne _ _), hd_cons, tl_cons, tak_ne h, (ih _ (tl_lt h)).1, (ih _ (tl_lt h)).2]; exact ⟨rfl, rfl⟩
  have ts : tak (stm : 𝔐.N) (leng stm) = stm := by
    simp only [stm, li, leng_cons, leng_nil]
    rw [tak_ne (cons_ne _ _), hd_cons, tl_cons, tak_ne (cons_ne _ _), hd_cons, tl_cons, tak_ne (cons_ne _ _), hd_cons, tl_cons, tak, tak_ex.choose_spec.2, if_pos (.inl rfl)]
  have p : prs (prt (0 : 𝔐.N)) = 1 := by
    rw [prs, e, ← l3, (tk stm fac).1, (tk stm fac).2, ts, if_pos rfl, DD_def, dst, if_pos rfl]
  have s : srcT (prt (0 : 𝔐.N)) = 0 := by rw [srcT, p]; have := pd_succ (0 : 𝔐.N); rwa [_root_.zero_add] at this
  exact ⟨by rw [p]; exact one_ne, by rw [s]⟩
/-- The theorem of the paper proof, both halves. -/
example : Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) ∧ (KT 𝔐 sig4 sig4 → NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V)) := ⟨cod_lin, fun w => (kt_wo w).nd⟩
#print axioms cod_seed
#print axioms cod_lin
#print axioms kt_wo
#print axioms can_eq
#print axioms cLt_iff
#print axioms cov_clash
#print axioms can_unique
#print axioms rd_unique
#print axioms tidy_eq
#print axioms Skl.sm_digs
#print axioms Skl.pwW_spec
#print axioms Skl.oc_rd_lt
#print axioms Std.no_descent_nat
