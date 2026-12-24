import LogicUnity.CrossRepo.RoadWeakBaseUnpSetPi
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPat
import LogicUnity.CrossRepo.RoadWeakBaseFiniteSets

/-!
# WEAK BASE: ACA₀ with induction for all formulas does not derive the finite forms

* `prS`: "c has a derivation in S" in the form ∃z θ, θ bounded. **`Bs φ`**: the sentence "the code of φ has a derivation in S". `tru_Bs`: for φ without set variables it says in every model of RCA₀ `Dv {sC φ}`, with the coding of S; there this coding is that of PAT (`sC_ar`).
* **`condS`**: all the conditions `Cond SOx Bs sPi1`. D1 is `dv_of_prv` of `RoadWeakBaseUnpSetDrv`, D3 comes from PAT (`sig_comp_sent`, `dv_emb`), the fixed point is `diag`.
* **`sox_s`**: so `SOx` = ACA₀ with induction for all formulas does not derive `sPi1`, nor `sSent`. **`sox_not`**: it derives no sentence from which RCA₀ derives `sSent`.
* **`sox_finite`**: it does not derive the finite forms `ftmSent` (terms), `flmArSent`, `ffmArSent`; `sox_nd`: nor `ndSent`, `gamSent`.

"Does not derive" means: there is no derivation in the calculus `Drv` from finitely many of the axioms.
Not claimed: the same for `u2Sent` (the usual system on codes; RCA₀ derives `sSent ⟹ u2Sent`, the converse is not proved), for `ftcSent`, or for systems above `SOx`; that these facts are derivable in RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Mem mem_lt cst Eq' tm_zero Ar L)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd)
open LogicUnity.CrossRepo.WeakBase.Gts.Pit (sDer sfnee sPi1 tru_sPi1 s_pi1_prv)
open LogicUnity.CrossRepo.WeakBase.Unprov (cS L_cN L_oN ar_and nm dnm dD pB tru_pB ar_pB pB_shape diag SOx sox_nat Cond bot gc_at cT_nT ins_go gen sig_comp_sent PAx)

set_option autoImplicit false

noncomputable section

/-- "S derives c." -/
def prS : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => Dv {(v 0 : 𝔐.N)} :=
  (Sg.ex (n := 1) (k := 0) (R := fun 𝔐 _ v d _ => Der d ∧ ∀ X, X < nee d → Mem X (nee d) → X = v 0)
    (Pf.and (.ap1 (P := fun _ _ x => Der x) sDer (.var 0))
      (Pf.ball (B := fun 𝔐 _ w _ => nee (w 0)) (R := fun 𝔐 _ w X _ => Mem X (nee (w 0)) → X = w 1) (sfnee (.var 0))
        (Pf.imp (Fnf.Pit.afMem (.var 0) (sfnee (.var 1))) (.eqF (.var 0) (.var 2))))).pos).cast fun 𝔐 _ v _ =>
    exists_congr fun d => and_congr_right fun hd => by
      rw [der_nee hd]
      exact ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
/-- **"The code of φ has a derivation in S."** -/
def Bs (φ : Sentence) : Sentence := pB (P := fun _ _ x => Dv {x}) prS Unprov.cN φ
/-- Without set variables both codings agree. -/
theorem sC_ar {𝔐 : Model.{0}} [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : (sC φ : 𝔐.N) = cS φ := gC_ar (fun i => i.elim0) φ a
theorem tru_Bs (𝔐 : Model.{0}) [RCA0 𝔐] {φ : Sentence} (a : Ar φ = true) : Syn.Tru 𝔐 (Bs φ) ↔ Dv {(sC φ : 𝔐.N)} := by
  rw [sC_ar a, ← L_cN]; exact tru_pB (P := fun _ _ x => Dv {x}) prS Unprov.cN 𝔐 φ
theorem ar_Bs (φ : Sentence) : Ar (Bs φ) = true := ar_pB (P := fun _ _ x => Dv {x}) prS Unprov.cN φ
theorem Bs_shape (φ : Sentence) : ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ Bs φ = θ.ex := pB_shape (P := fun _ _ x => Dv {x}) prS Unprov.cN φ

/-- `SOx` derives what RCA₀ derives. -/
theorem of_rca {φ : Sentence} (h : Prv RCA φ) : Prv SOx φ := Unprov.Prv.mono (fun _ h => .inl (.inl h)) h
theorem Bs_D1 {φ : Sentence} (a : Ar φ = true) (p : Prv SOx φ) : Prv SOx (Bs φ) := of_rca (rca_prv.{0} fun 𝔐 _ => (tru_Bs 𝔐 a).mpr (dv_of_prv p))
theorem Bs_D2 {φ ψ : Sentence} (a : Ar φ = true) (b : Ar ψ = true) : Prv SOx (Bs (φ ⟹ ψ) ⟹ Bs φ ⟹ Bs ψ) := by
  refine of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h => sat_imp.mpr fun g => ?_)
  exact (tru_Bs 𝔐 b).mpr (dv_mp (fun i => i.elim0) (fun i => i.elim0) ((tru_Bs 𝔐 (φ := φ ⟹ ψ) (ar_and.mpr ⟨a, b⟩)).mp h) ((tru_Bs 𝔐 a).mp g))
theorem Bs_D3 (φ : Sentence) : Prv SOx (Bs φ ⟹ Bs (Bs φ)) := of_rca <| Fnf.Pit.prv_impl fun 𝔐 _ h => by
  rw [tru_Bs 𝔐 (ar_Bs φ), sC_ar (ar_Bs φ)]
  obtain ⟨θ, b, e⟩ := Bs_shape φ
  rw [e] at h ⊢
  exact dv_emb (sig_comp_sent gen b h)
/-- A derivation of ⊥ gives a derivation of the empty sequent. -/
theorem dv_bot {𝔐 : Model.{0}} [RCA0 𝔐] (h : Dv {(sC bot : 𝔐.N)}) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  have e : (sC bot : 𝔐.N) = ng (Eq' (cst 0) (cst 0)) := rfl
  have q : Dv (∅ : Set 𝔐.N) := Dv.cut (C := Eq' (cst 0) (cst 0)) (Dv.refl tm_zero (.inl rfl)) (h.mono (by rw [e]; rintro X rfl; exact .inl rfl)) (w_Eq.mpr ⟨tm_zero, tm_zero⟩)
  exact q.empty
theorem Bs_con : Prv SOx (sPi1 ⟹ ∼(Bs bot)) :=
  of_rca (rca_prv.{0} fun 𝔐 _ => sat_imp.mpr fun h b => (tru_sPi1 𝔐).mp h (dv_bot ((tru_Bs 𝔐 rfl).mp b)))
theorem Bs_fix : ∃ G : Sentence, Ar G = true ∧ Prv SOx (G ⟺ ∼(Bs G)) := by
  have hc {𝔐 : Model.{0}} [RCA0 𝔐] : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  obtain ⟨G, a, h⟩ := diag (D := fun _ _ x => Gtz.ins (nm x) 0 x) dD Unprov.cN Unprov.oN (fun ψ _ _ _ => by
    rw [L_cN, cS, gc_at, cT_nT]
    conv_lhs => arg 3; rw [L_oN]
    exact (ins_go hc ψ _).1) prS.θ.ex (show Ar prS.θ = true from Fnf.Pit.ar_bdd prS.b rfl)
  exact ⟨G, a, of_rca h⟩

/-- **All the conditions, for ACA₀ with induction for all formulas, the predicate `Bs` and the consistency sentence `sPi1`.** -/
theorem condS : Cond SOx Bs sPi1 where
  ar φ _ := ar_Bs φ
  D1 _ a p := Bs_D1 a p
  D2 _ _ a b := Bs_D2 a b
  D3 φ _ := Bs_D3 φ
  fix := Bs_fix
  con := Bs_con
end

/-- Modus ponens in `SOx`, with an implication that RCA₀ derives. -/
theorem sox_mp {φ ψ : Sentence} (i : Prv RCA (φ ⟹ ψ)) (p : Prv SOx φ) : Prv SOx ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((of_rca i).sound 𝔐 M) (p.sound 𝔐 M)
/-- **Gödel's second theorem for ACA₀ with induction for all formulas**, with the consistency of the coded system S: as a sentence ∀x θ, and with quantifiers over sets. -/
theorem sox_s : ¬ Prv SOx sPi1 ∧ ¬ Prv SOx sSent :=
  have h := condS.second sox_nat
  ⟨h, fun p => h (sox_mp (Fnf.Pit.prv_impl fun 𝔐 M a => (sat_iff.mp (s_pi1_prv.sound 𝔐 (rca_iff.mpr M))).mp a) p)⟩
/-- **What implies `sSent` over RCA₀ is not derivable from `SOx`.** -/
theorem sox_not {φ : Sentence} (h : Prv RCA (φ ⟹ sSent)) : ¬ Prv SOx φ := fun p => sox_s.2 (sox_mp h p)
/-- **ACA₀ with induction for all formulas does not derive the finite forms.** -/
theorem sox_finite : ¬ Prv SOx Ftm.ftmSent ∧ ¬ Prv SOx Fnl.flmArSent ∧ ¬ Prv SOx Fnf.ffmArSent := ⟨sox_not Ftm.ftm_s_prv, sox_not Fns.flmAr_s_prv, sox_not Fns.ffmAr_s_prv⟩
/-- **Nor `ndSent`, `gamSent`.** -/
theorem sox_nd : ¬ Prv SOx Uni.ndSent ∧ ¬ Prv SOx LogicUnity.CrossRepo.WeakBase.Uni.gamSent := ⟨sox_not nd_s_prv, sox_not gam_s_prv⟩
end LogicUnity.CrossRepo.WeakBase.Gts.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.condS
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_s
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_finite
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_nd
