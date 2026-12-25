import RoadWeakBaseSepFDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovNum
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetPi

/-!
# WEAK BASE: the derivations of S with the rule TI along the canonical codes as ∃z θ, and the consistency as ∀z θ

`RoadWeakBaseSepGPi` for S in place of PAT.
* `LC_num`: the code of the formula Λ with both places open is in every model the value of one natural number.
* `nee`: the end sequent, with a fixed value at the number 0. **`pDer`**, `pnee`: "d is a derivation of S with TI" (`Gts.SepF.Der d`) and `nee d` in the class `Pf` of `RoadWeakBasePitArr`: one formula ∃z θ, θ bounded, for all models of RCA₀, and one for the negation.
* **`tcPi1`**: "no derivation has the empty end sequent" as a sentence ∀z θ, θ bounded, without set variables (`tcPi1_shape`, `ar_tcPi1`). `tru_tcPi1`: what it says in a model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (hL hnd)
open LogicUnity.CrossRepo.WeakBase.Gts.Pit (sfins sfng sfFm sfSt sFresh)
open LogicUnity.CrossRepo.WeakBase.Unprov (V𝔐 v_cF v_nd v_L v_zero bnd cF)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **One natural number for the code of Λ.** -/
theorem LC_num : (LC : 𝔐.N) = V𝔐 𝔐 (LC : standard.N) := by
  rw [LC, LC]
  refine ((v_cF (𝔐 := 𝔐) lam _ _).1.trans (congrArg (cF · 2 lam) (funext fun i => funext fun j => ?_))).symm
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i <;> simp [bnd, v_nd, v_L, v_zero]

open Classical in
theorem nee_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else needT (fun y => ent s y) x) (by unfold needT xsl; ddd [Fn.axl, Gtz.fn_rem.app2, fn_app.app2, (fn_ins _).app3, fn_ng.app1, fn_hyp.app2])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  rw [if_neg x0, if_neg x0]; unfold needT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- The end sequent with a fixed value at the number 0. -/
def nee (d : 𝔐.N) : 𝔐.N := nee_ex.choose d
theorem fn_nee : Fn fun v : Fin 1 → 𝔐.N => nee (v 0) := nee_ex.choose_spec.1
open Classical in
theorem nee_def (x : 𝔐.N) : nee x = if x = 0 then 0 else needT nee x := nee_ex.choose_spec.2 x

/-- One step of a derivation, with N for the end sequents of the premises: a step of S, or the rule TI. -/
def StepT (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  Gts.StepT Fresh Fresh N D x ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q4 x) ∧ Fm 1 0 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧
    Fresh (fv (q2 x)) (q1 x) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (ins false (fv (q2 x)) 0 (q1 x)) (N (q4 x)))))
theorem stepT_der (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT need D x ↔ DerT D x := by unfold StepT Gts.StepT DerT; simp only [or_assoc]
theorem stepT_congr {N N' : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT N D x ↔ StepT N' D x :=
  or_congr (Gts.stepT_congr h x) (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d])
theorem stepT_loc {N : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop} {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT N D x ↔ StepT N D' x := by
  by_cases e : x = 0
  · subst e; refine or_congr (Gts.stepT_loc h) (iff_of_false ?_ ?_) <;> simp
  · unfold StepT; rw [Gts.stepT_loc h, h _ (q4_lt e)]
/-- **On derivations the two end sequents agree.** -/
theorem der_nee (d : 𝔐.N) : Der d → need d = nee d := by
  refine strong1 (R := fun d => Der d → need d = nee d) (by gdd [sig_der.ap1, fn_need.app1, fn_nee.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rw [need_def d0, nee_def, if_neg d0]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5 <;> unfold needT
  · simp
  · simp [i4 (der_or.mp h).2.2]
  · simp [i4 (der_and.mp h).2.1, i5 (der_and.mp h).2.2]
  · simp [i4 (der_ex.mp h).2.2]
  · simp [i4 (der_all.mp h).2.1]
  · simp [i4 (der_ind.mp h).2.2.1, i5 (der_ind.mp h).2.2.2.1]
  · simp [i4 (der_cut.mp h).2.1, i5 (der_cut.mp h).2.2]
  · simp
  · simp [i4 (der_me.mp h).2]
  · simp [i4 (der_nm.mp h).2]
  · simp [i4 (der_es.mp h).2.2]
  · simp [i4 (der_as.mp h).2.1]
  · simp [i4 (der_ti.mp h).2.2.1]
end

/-! ### The formulas -/

section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def pLC : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (LC : 𝔐.N) := (hL (show ℕ from (LC : standard.N))).cast fun _ _ _ _ => LC_num.symm
def phyp (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => hyp (F 𝔐 v V) (G 𝔐 v V) := by
  refine PfF.cast (F := fun 𝔐 _ v V => Al (Or' (ng (Gtz.ins (G 𝔐 v V) 1 LC)) (F 𝔐 v V))) (hnd 10 (hnd 9 (sfng (Fnf.Pit.afins l .one pLC)) h) .zero) fun _ _ _ _ => ?_
  rw [hyp, lc]
end
open Classical in
def snee : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => nee (v 0) :=
  .reco (fun _ _ R x => if x = 0 then 0 else needT R x) (by unfold needT xsl q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afaxl, Fnf.Pit.afrem, Fnf.Pit.afapp, phyp, sfins, sfng]) (fun _ _ => fn_nee) (fun _ _ x => nee_def x) fun _ _ G G' x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ (q4_lt e), h _ (q5_lt e)]
def pnee {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app1 (F := fun _ _ x => nee x) snee h
/-- **"d is a derivation of S with the rule TI along the canonical codes."** -/
def pDer : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => StepT nee R x)
    (by unfold StepT Gts.StepT Ix dTi dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dn q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afrem, phyp, sfins, sfng, Fnf.Pit.afTm, sfFm, sfSt, pnee, Pf.ap3 sFresh])
    (fun _ _ => sig_der) (fun 𝔐 _ x => der_iff.trans ((stepT_der Der x).symm.trans (stepT_congr (N := need) (N' := nee) (D := Der) (fun y hy => der_nee _ hy) x))) fun _ _ R R' x h => stepT_loc h

/-! ### The consistency -/

/-- "Some derivation has the empty end sequent." -/
def cSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, Der d ∧ need d = 0 :=
  (Sg.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => Der d ∧ nee d = 0) (Pf.and pDer (.eqF (pnee (.var 0)) .zero)).pos).cast fun 𝔐 _ _ _ =>
    exists_congr fun d => and_congr_right fun h => by rw [der_nee _ h]
/-- **"No derivation of S with TI along the canonical codes has the empty end sequent"**, without set variables. -/
def tcPi1 : Sentence := (∼cSg.θ).all
theorem tcPi1_shape : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ tcPi1 = θ.all := ⟨_, .not cSg.b, rfl⟩
theorem tru_tcPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 tcPi1 ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := Fnf.Pit.tru_pi1 cSg 𝔐
theorem ar_tcPi1 : Gtz.Ar tcPi1 = true := (Fnf.Pit.ar_bdd cSg.b rfl :)
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.Pit.tru_tcPi1
