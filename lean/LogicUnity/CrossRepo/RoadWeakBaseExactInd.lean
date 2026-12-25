import LogicUnity.CrossRepo.RoadWeakBaseExactSen

/-!
# WEAK BASE, the exact strength, part 6: from transfinite induction to "no sequence of codes below c descends", inside S

A(x) is `ndF` itself: no sequence of canonical codes below x descends. o is any formula that says in all models of RCA₀ "y is a canonical code and y < x" (`OrdF o`; y is the number variable 0, x number 1).
* `oE`, `oU`: two such formulas. `oE` is ∃z θ with θ bounded; `oU` is made of `Uni.dCod` and `Uni.dcLt`.
* **`prog_seq`**: S derives ¬∀y(o(y,x) → A(y)), A(x), for each closed code x of a term: a free variable, a numeral. This is the premise of the rule of transfinite induction for A, and with x the numeral of c also the step from ∀y(o(y,c) → A(y)) to `Nd c`.
* **`prog_at`**: S derives `progF o` at the numeral of c: ∀x (o(x,c) ∧ ∀y(o(y,x) → A(y)) → A(x)). **`ti_nd_at`**: S derives `tiF o ⟹ ndF` there, where `tiF o` is the instance of transfinite induction along c for A.
* `bel_code`, `bel_ins`, `nd_ins`: the shape of these codes, for the rule.
* `inst1`: what `SOx` derives as ∀x φ, S derives at each closed code of a term.

Every model of RCA₀, and every number c; `Cod c` is not needed.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Gts.Unp RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd)
open LogicUnity.CrossRepo.WeakBase.Unprov (nm cd_nm cd_cons SOx)

set_option autoImplicit false
set_option linter.unusedVariables false

/-- **A(x) follows from A(y) for all codes y below x.** -/
theorem nd_prog {𝔐 : Model.{0}} [RCA0 𝔐] {x : 𝔐.N} (h : ∀ y, Cod y ∧ cLt y x → Nd y) : Nd x := by
  intro F f k
  by_contra bad
  push Not at bad
  have hf := Kpi.fun_fn f
  obtain ⟨G, g, e⟩ := Kpi.fn_fun (g := fun i => f.val (i + 1)) (by rdd [hf.app1])
  have low : ∀ i, cLt (f.val (i + 1)) (f.val 0) := by
    refine strong1 (R := fun i => cLt (f.val (i + 1)) (f.val 0)) (by rdd [sig_clt.ap2, hf.app1]) fun i ih => ?_
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · have := bad 0; rwa [_root_.zero_add] at this ⊢
    · exact cLt_trans (bad (i + 1)) (ih i (lt_succ_self i))
  obtain ⟨i, a⟩ := h _ (k 0) G g fun i => by rw [e]; exact ⟨(k _).1, low i⟩
  rw [e, e] at a
  exact a (bad (i + 1))

/-- o says "y is a canonical code below x", in all models of RCA₀. -/
def OrdF (o : Fml Tm 2 0) : Prop := ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 2 → 𝔐.N) (V : Fin 0 → 𝔐.sets), Sat o v V ↔ Cod (v 0) ∧ cLt (v 0) (v 1)

noncomputable section
def pOrd : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Cod (v 0) ∧ cLt (v 0) (v 1) := .and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 0)) (.ap2 (P := fun _ _ U V => cLt U V) Feq.Dec.pcLt (.var 0) (.var 1))
def dOrd : Uni.Df (n := 2) (k := 0) fun 𝔐 _ v _ => Cod (v 0) ∧ cLt (v 0) (v 1) := .and (.ap1 (P := fun _ _ U => Cod U) Uni.dCod (.var 0)) (.ap2 (P := fun _ _ U V => cLt U V) Uni.dcLt (.var 0) (.var 1))
/-- The order as ∃z θ with θ bounded. -/
def oE : Fml Tm 2 0 := pOrd.pos.θ.ex
/-- The order from `Uni.dCod` and `Uni.dcLt`. -/
def oU : Fml Tm 2 0 := dOrd.φ
theorem oE_shape : ∃ θ : Fml Tm 3 0, Bdd θ ∧ oE = θ.ex := ⟨_, pOrd.pos.b, rfl⟩
theorem oE_ord : OrdF oE := fun 𝔐 _ v V => sat_ex.trans (pOrd.pos.sat 𝔐 v V).symm
theorem oU_ord : OrdF oU := fun 𝔐 _ v V => dOrd.sat 𝔐 v V
attribute [irreducible] oE oU

/-- A(y) with one more number variable behind y. -/
def ndY : Fml Tm 2 0 := ndF.sub (fun _ => .var 0) id
/-- ∀y (o(y,x) → A(y)), x the number variable 0. -/
def belF (o : Fml Tm 2 0) : Fml Tm 1 0 := (o ⟹ ndY).all
/-- ∀x (o(x,c) ∧ ∀y(o(y,x) → A(y)) → A(x)), c the number variable 0. -/
def progF (o : Fml Tm 2 0) : Fml Tm 1 0 := ((o ⋏ (belF o).sub (fun _ => .var 0) id) ⟹ ndY).all
/-- **Transfinite induction along c for A.** -/
def tiF (o : Fml Tm 2 0) : Fml Tm 1 0 := progF o ⟹ belF o

section
variable {o : Fml Tm 2 0} (ho : OrdF o) (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin 1 → 𝔐.N) (V : Fin 0 → 𝔐.sets)
include ho
theorem sat_belF : Sat (belF o) v V ↔ ∀ y, Cod y ∧ cLt y (v 0) → Nd y := by
  refine sat_all.trans (forall_congr' fun y => sat_imp.trans (imp_congr (ho 𝔐 _ _) ?_))
  rw [ndY, sat_sub]; exact sat_ndF 𝔐 _ _
theorem sat_progF : Sat (progF o) v V ↔ ∀ x, (Cod x ∧ cLt x (v 0)) ∧ (∀ y, Cod y ∧ cLt y x → Nd y) → Nd x := by
  refine sat_all.trans (forall_congr' fun x => sat_imp.trans (imp_congr (sat_and.trans (and_congr (ho 𝔐 _ _) ?_)) ?_))
  · rw [sat_sub]; exact sat_belF ho 𝔐 _ _
  · rw [ndY, sat_sub]; exact sat_ndF 𝔐 _ _
end

/-- **RCA₀ derives the three statements.** -/
theorem prog_prv {o : Fml Tm 2 0} (ho : OrdF o) : Prv RCA (belF o ⟹ ndF).all := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  exact sat_all.mpr fun x => sat_imp.mpr fun h => (sat_ndF 𝔐 _ _).mpr (nd_prog ((sat_belF ho 𝔐 _ _).mp h))
theorem progF_prv {o : Fml Tm 2 0} (ho : OrdF o) : Prv RCA (progF o).all := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  exact sat_all.mpr fun c => (sat_progF ho 𝔐 _ _).mpr fun x h => nd_prog h.2
theorem ti_nd_prv {o : Fml Tm 2 0} (ho : OrdF o) : Prv RCA (tiF o ⟹ ndF).all := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  exact sat_all.mpr fun c => sat_imp.mpr fun h => (sat_ndF 𝔐 _ _).mpr (nd_prog ((sat_belF ho 𝔐 _ _).mp (sat_imp.mp h ((sat_progF ho 𝔐 _ _).mpr fun x h => nd_prog h.2))))

/-! ### On codes -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x : 𝔐.N}
theorem cdn : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
theorem inst1 {φ : Fml Tm 1 0} (p : Prv SOx φ.all) (hx : Cd x) : Dv {gC (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) φ} :=
  (Dv.inst (Γ := ∅) cdn cdx0 φ hx ((dv_of_prv p).mono (by rintro X rfl; exact .inl rfl))).mono (by rintro X (rfl | h); exacts [rfl, h.elim])
theorem at1_eq (φ : Fml Tm 1 0) (c : 𝔐.N) : at1 φ c = gC (nil : Fin 0 → 𝔐.N) (Fin.cons (nm c) nil) φ := by
  rw [at1]; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl
/-- **¬∀y(o(y,x) → A(y)), A(x)**, for each closed code x of a term. -/
theorem prog_seq {o : Fml Tm 2 0} (ho : OrdF o) (hx : Cd x) :
    Dv {Gts.ng (gC (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) (belF o)), gC (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ndF} := by
  have a := inst1 (of_rca (prog_prv ho)) hx
  rw [gC_imp] at a
  have f := fun φ => fm_gC (cd_cons cdn hx) cdx0 φ
  exact (Dv.impE (Γ := ∅) (a.mono (by rintro X rfl; exact .inl rfl)) (f _) (f _)).mono (by rintro X (h | h | h); exacts [.inl h, .inr h, h.elim])
/-- The code of ∀y(o(y,x) → A(y)) begins with ∀. -/
theorem bel_code (o : Fml Tm 2 0) (x : 𝔐.N) : gC (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) (belF o) = Gtz.Al (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) (o ⟹ ndY)) := gC_all _
/-- **Its instance at y**: ¬o(y,x) ∨ A(y). -/
theorem bel_ins (o : Fml Tm 2 0) (hx : Cd x) (y : 𝔐.N) : Gts.ins false y 0 (gn (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) (o ⟹ ndY)) =
    Gtz.Or' (Gts.ng (gC (nil : Fin 0 → 𝔐.N) (Fin.cons y (Fin.cons x nil)) o)) (gC (nil : Fin 0 → 𝔐.N) (Fin.cons y nil) ndF) := by
  rw [(ins_gn (cd_cons cdn hx) cdx0 _ y).1, gC_imp, ndY, gC_sub]
  congr 2; funext i; rw [Fin.fin_one_eq_zero i]; rfl
/-- A(x) from the open code of A. -/
theorem nd_ins (x : 𝔐.N) : Gts.ins false x 0 (gn (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) ndF) = gC (nil : Fin 0 → 𝔐.N) (Fin.cons x nil) ndF := (ins_gn cdn cdx0 _ x).1
/-- The same at the numeral of c. -/
theorem prog_seq_nm {o : Fml Tm 2 0} (ho : OrdF o) (c : 𝔐.N) : Dv {Gts.ng (at1 (belF o) c), at1 ndF c} := by
  rw [at1_eq, at1_eq]; exact prog_seq ho (cd_nm c)
/-- **S derives that A is progressive below c.** -/
theorem prog_at {o : Fml Tm 2 0} (ho : OrdF o) (c : 𝔐.N) : Dv {at1 (progF o) c} := by rw [at1_eq]; exact inst1 (of_rca (progF_prv ho)) (cd_nm c)
/-- **S derives: transfinite induction along c for A implies that no sequence of codes below c descends.** -/
theorem ti_nd_at {o : Fml Tm 2 0} (ho : OrdF o) (c : 𝔐.N) : Dv {at1 (tiF o ⟹ ndF) c} := by rw [at1_eq]; exact inst1 (of_rca (ti_nd_prv ho)) (cd_nm c)
end
end
end LogicUnity.CrossRepo.WeakBase.Exact
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.prog_seq
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.ti_nd_at
