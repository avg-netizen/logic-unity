import RoadWeakBaseSepMDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovNum
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# Over the system M in place of the canonical codes. WEAK BASE, the separation: the derivations of PAT with the rule TI along N₀ as ∃z θ, and the consistency as ∀z θ

Made from `RoadWeakBaseSepGPi` by a change of names (lanes/main/agents-2026-12-23/separation-godel/scratch/portg.py); N, N₀ stand here for N(M), N₀(M).

* `LC_num`: the code of the formula Λ with both places open is in every model the value of one natural number.
* `nee`: the end sequent, with a fixed value at the number 0. **`pDer`**, `pnee`: "d is a derivation of the system with TI" (`MSep.Der d`) and `nee d` in the class `Pf` of `RoadWeakBasePitArr`: one formula ∃z θ, θ bounded, for all models of RCA₀, and one for the negation.
* **`tlPi1`**: "no derivation has the empty end sequent" as a sentence ∀z θ, θ bounded, without set variables (`tlPi1_shape`, `ar_tlPi1`). `tru_tlPi1`: what it says in a model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding need need_ex needT fn_need need_def need_ax need_or need_and need_exi need_all need_ind need_cut Der DerT derT_zero der_ex' sig_der der_iff der_ax der_or der_and der_ex der_all der_ind der_cut der_cases nee nee_ex fn_nee nee_def der_nee need_nee aapp ains ang arem aMem aOc aTm aFm anee aFresh aDer aPat recA relA afBin afQu afLf afinsG afaxl afapp afins afng afrem afMem afOc afTm afFm afnee StepT stepT_congr stepT_loc
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit hiding afnee anee aDer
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
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else needT (fun y => ent s y) x) (by unfold needT; ddd [Fn.axl, fn_rem.app2, fn_app.app2, Gtz.fn_ins.app3, fn_ng.app1, fn_hyp.app2])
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

/-- One step of a derivation, with N for the end sequents of the premises. -/
def StepT (N : 𝔐.N → 𝔐.N) (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Al (q1 x)) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (N (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    Fresh (q2 x) (q1 x) (Gtz.rem (ng (Gtz.ins (fv (q2 x)) 0 (q1 x))) (Gtz.rem (Gtz.ins (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dTi (q1 x) (q2 x) (q3 x) (q4 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (Gtz.rem (ng (hyp (q1 x) (fv (q2 x)))) (Gtz.rem (Gtz.ins (fv (q2 x)) 0 (q1 x)) (N (q4 x)))))
theorem stepT_der (D : 𝔐.N → Prop) (x : 𝔐.N) : StepT need D x ↔ DerT D x := Iff.rfl
theorem stepT_zero {N : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} : ¬ StepT N D 0 := by simp [StepT]
theorem stepT_congr {N N' : 𝔐.N → 𝔐.N} {D : 𝔐.N → Prop} (h : ∀ x, D x → N x = N' x) (x : 𝔐.N) : StepT N D x ↔ StepT N' D x := by
  unfold StepT
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr ?_ (or_congr ?_ (or_congr_right ?_))))))
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d]
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d]
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun d => by rw [h _ d]
theorem stepT_loc {N : 𝔐.N → 𝔐.N} {D D' : 𝔐.N → Prop} {x : 𝔐.N} (h : ∀ y, y < x → (D y ↔ D' y)) : StepT N D x ↔ StepT N D' x := by
  by_cases e : x = 0
  · subst e; exact iff_of_false stepT_zero stepT_zero
  · unfold StepT; rw [h _ (q4_lt e), h _ (q5_lt e)]
/-- **On derivations the two end sequents agree.** -/
theorem der_nee (d : 𝔐.N) : Der d → need d = nee d := by
  refine strong1 (R := fun d => Der d → need d = nee d) (by gdd [sig_der.ap1, fn_need.app1, fn_nee.app1]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rw [need_def d0, nee_def, if_neg d0]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5 <;> unfold needT
  · simp
  · simp [i4 (der_or.mp h).2.2]
  · simp [i4 (der_and.mp h).2.1, i5 (der_and.mp h).2.2]
  · simp [i4 (der_ex.mp h).2.2]
  · simp [i4 (der_all.mp h).2.1]
  · simp [i4 (der_ind.mp h).2.2.1, i5 (der_ind.mp h).2.2.2.1]
  · simp [i4 (der_cut.mp h).2.1, i5 (der_cut.mp h).2.2]
  · simp [i4 (der_ti.mp h).2.2.1]
end

/-! ### The formulas -/

section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def pLC : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (LC : 𝔐.N) := (hL (show ℕ from (LC : standard.N))).cast fun _ _ _ _ => LC_num.symm
def phyp (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => hyp (F 𝔐 v V) (G 𝔐 v V) := by
  refine PfF.cast (F := fun 𝔐 _ v V => Al (Or' (ng (Gtz.ins (G 𝔐 v V) 1 LC)) (F 𝔐 v V))) (hnd 10 (hnd 9 (afng (afins l .one pLC)) h) .zero) fun _ _ _ _ => ?_
  rw [hyp, lc]
end
open Classical in
def anee : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => nee (v 2) :=
  recA (F := fun _ _ _ _ x => nee x) (fun _ _ R _ k x => if x = 0 then 0 else needT (R k) x) (by delta needT q1 q2 q3 q4 q5; pfr [hL, hnd, afaxl, afrem, afapp, phyp, afins, afng]) (fun _ _ => fn_nee.app1 (.var 2)) (fun _ _ _ _ x => nee_def x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ _ (q4_lt e) (le_k (q4_lt e)), h _ _ (q5_lt e) (le_k (q5_lt e))]
def pnee {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} (h : PfF F) : PfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app3 (F := fun _ _ _ _ x => nee x) anee .zero .zero h
def aDer : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => Der (v 2 : 𝔐.N) :=
  relA (P := fun _ _ _ _ x => Der x) (fun 𝔐 _ R _ k x => StepT nee (R k) x) (by delta StepT Ix dAx dOr dAnd dEx dAl dInd dCut dTi dn q1 q2 q3 q4 q5; pfr [hL, hnd, afrem, phyp, afins, afng, afTm, afFm, pnee, Pf.ap3 aFresh])
    (fun _ _ => sig_der.ap1 (.var 2)) (fun 𝔐 _ _ _ x => der_iff.trans (stepT_congr (N := need) (N' := nee) (D := Der) (fun y hy => der_nee _ hy) x)) fun _ _ R R' q k x h => stepT_loc fun y hy => h _ _ hy (le_k hy)
/-- **"d is a derivation of PAT with the rule TI along N₀."** -/
def pDer : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0 : 𝔐.N) := .ap3 (P := fun _ _ _ _ x => Der x) aDer .zero .zero (.var 0)

/-! ### The consistency -/

/-- "Some derivation has the empty end sequent." -/
def cSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, Der d ∧ need d = 0 :=
  (Sg.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => Der d ∧ nee d = 0) (Pf.and (.ap1 (P := fun _ _ x => Der x) pDer (.var 0)) (.eqF (pnee (.var 0)) .zero)).pos).cast fun 𝔐 _ _ _ =>
    exists_congr fun d => and_congr_right fun h => by rw [der_nee _ h]
/-- **"No derivation of PAT with TI along N₀ has the empty end sequent"**, without set variables. -/
def tlPi1 : Sentence := (∼cSg.θ).all
theorem tlPi1_shape : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ tlPi1 = θ.all := ⟨_, .not cSg.b, rfl⟩
theorem tru_tlPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 tlPi1 ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := Fnf.Pit.tru_pi1 cSg 𝔐
theorem ar_tlPi1 : Gtz.Ar tlPi1 = true := (Fnf.Pit.ar_bdd cSg.b rfl :)
end
end LogicUnity.CrossRepo.WeakBase.MSep.Pit
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.Pit.tru_tlPi1
