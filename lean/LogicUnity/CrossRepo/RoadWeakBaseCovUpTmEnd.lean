import LogicUnity.CrossRepo.RoadWeakBaseCovUpTmCan

/-!
# WEAK BASE, the well-order for the covering, upper side: from good pairs of terms to good pairs of canonical codes

After `cover-order/PROOF.md`, section 2, last sentence. In every model of RCA₀.
* **`covc_of_cp`**: if each sequence of terms in `Cp` has i < j with t_i embedded in t_j, then each sequence of canonical codes has i < j with U_i covered by U_j.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
variable {𝔐 : Model.{0}} [RCA0 𝔐]
open RCA0 Ktc Skl

set_option autoImplicit false

/-- **The term behind a canonical code.** -/
noncomputable def tmU (U : 𝔐.N) : 𝔐.N := Rco.ts (can (srcT U))
theorem fn_tmU : Fn fun v : Fin 1 → 𝔐.N => tmU (v 0) := by unfold tmU; rdd [Rco.fn_ts.app1, fn_can.app1, fn_srcT.app1]
theorem cp_tmU (U : 𝔐.N) : Cp (tmU U) := cp_can (srcT_leg U)
theorem ls_prt' {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
theorem rows_prt {p : 𝔐.N} (h : Leg p) : RR 0 (can p) = RR 0 (srcT (prt p)) := (Urd.prs_rows (Urd.leg_can h)).2.symm
theorem cov_prt {p q : 𝔐.N} (h : Leg p) (k : Leg q) (e : Emb (Rco.ts (can p)) (Rco.ts (can q))) : Cov (prt p) (prt q) :=
  (Rco.cov_rows (Urd.leg_can h) (Urd.leg_can k) (rows_prt h) (rows_prt k) (ls_prt' h) (ls_prt' k) (rcg_of_cod (Urd.cod_print h)) (rcg_of_cod (Urd.cod_print k))).mpr e
/-- **If the terms embed, then the codes are covered.** -/
theorem cov_tmU {U V : 𝔐.N} (hU : Cod U) (hV : Cod V) (e : Emb (tmU U) (tmU V)) : Cov U V := by
  have a := cov_prt (srcT_leg U) (srcT_leg V) e
  have b : prt (srcT U) = U := hU.2
  have c : prt (srcT V) = V := hV.2
  generalize prt (srcT U) = U' at a b
  generalize prt (srcT V) = V' at a c
  subst b; subst c; exact a
/-- **Good pairs of terms give good pairs of canonical codes.** -/
theorem covc_of_cp (w : GoodPairs {t : 𝔐.N | Cp t} Emb) : GoodPairs {U : 𝔐.N | Cod U} Cov := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) fn_tmU
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {U : 𝔐.N | Cod U}) (fun U _ => by rw [v]; exact cp_tmU U) F f dom
  rw [v, v] at e
  exact ⟨i, j, l, cov_tmU (dom i) (dom j) e⟩

end LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
