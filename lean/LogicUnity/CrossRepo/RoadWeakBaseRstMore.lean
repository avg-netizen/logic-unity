import LogicUnity.CrossRepo.RoadWeakBaseRstCov

/-!
# WEAK BASE, finite objects: two additions to section 10

* `cod_seed`: print(seed) is a canonical code in every model of RCA₀. So the set of canonical codes is not empty, and `cod_lin`, `kt_wo` do not speak about an empty order.
* `no_descent_of_good`: the covering principle for canonical codes ("in each sequence there are i < j such that U_i is covered by U_j") implies that no sequence of canonical codes descends. No KT(Σ).
  With `cov_good` (KT(Σ) implies the principle, for all recognized tapes): `good_cod`, the principle for canonical codes.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false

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

/-- **Good pairs under covering exclude descent**, in every model of RCA₀: if each sequence of canonical codes has i < j with U_i covered by U_j, there is no descending sequence of them. No KT(Σ). -/
theorem no_descent_of_good (g : GoodPairs {U : 𝔐.N | Cod U} Cov) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨i, j, l, h⟩ := g F f dom
  obtain ⟨n, -, -, c⟩ := break_cov f l h
  exact c (less_cod.mp (d n))

/-- KT(Σ) implies the covering principle for canonical codes. -/
theorem good_cod (w : KT 𝔐 sig4 sig4) : GoodPairs {U : 𝔐.N | Cod U} Cov := fun F f dom => cov_good w F f fun n => rcg_of_cod (dom n)

end LogicUnity.CrossRepo.WeakBase
