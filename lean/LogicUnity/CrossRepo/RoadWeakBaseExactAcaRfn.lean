import LogicUnity.CrossRepo.RoadWeakBaseExactAca
import LogicUnity.CrossRepo.RoadWeakBaseExactRfn

/-!
# WEAK BASE, the exact strength, part 8: the scheme for the theory without induction for all formulas

S₀ is S with the induction rule only for formulas without quantifiers over sets (`RoadWeakBaseExactAca`): ACA₀ on codes.
* **`TP₀ x`**: x is derivable from S₀ and the formulas "no sequence of codes below c descends", c a canonical code. `TP₀.tp`: then also from S and these formulas.
* **`RfT₀ θ`**: the sentence ∀y ("∃x θ(x, numeral of y) is derivable from S₀ and these formulas" ⟹ ∃x θ(x, y)), θ bounded. `tru_RfT₀`: what it says in a model of RCA₀; `ar_RfT₀`: it has no set variable.
* **`rft₀_fnd_prv`, `rft₀_ftm_prv`**: RCA₀ derives `RfT₀ dkT ⟹ fndSent` and `RfT₀ dkT ⟹ ftmSent`. `rft₀_iff_prv`: `RfT₀ dkT ⟺ fndSent`.
* `RFN₀`: the scheme. **`rfn₀_fnd`, `rfn₀_ftm`**: RCA₀ with `RFN₀` derives both. **`rft_rft₀_prv`**: RCA₀ derives `RfT θ ⟹ RfT₀ θ` for each θ, so `RFN₀` follows from `RFN`.

Not claimed: that `fndSent` implies `RfT₀ θ` for every bounded θ.
-/

universe u
namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase RCA0
theorem der_nee₀ {𝔐 : Model.{u}} [RCA0 𝔐] {d : 𝔐.N} (h : Der₀ d) : need d = nee d := der_nee h.der
end LogicUnity.CrossRepo.WeakBase.Gts
namespace LogicUnity.CrossRepo.WeakBase.Gts.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf.Pit (hL hnd)
noncomputable section
/-- "d is a derivation of S₀", in the class `Pf`. -/
def sDer₀ : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der₀ (v 0 : 𝔐.N) :=
  .reco (fun 𝔐 _ R x => StepT Fresh Fresh nee R x ∧ (hd x = L 5 → sh (q1 x) = 0))
    (by unfold StepT Ix dAx dOr dAnd dEx dAl dInd dCut dXs dMe dNm dEs dAs dn q1 q2 q3 q4 q5; pfr [hL, hnd, Fnf.Pit.afrem, sfins, sfng, Fnf.Pit.afTm, sfFm, sfSt, sfnee, sfsh, Pf.ap3 sFresh])
    (fun _ _ => sig_der₀) (fun 𝔐 _ x => der₀_iff.trans (and_congr_left fun _ => stepT_congr (S := Fresh) (S' := Fresh) (N := need) (N' := nee) (D := Der₀) (fun y hy => der_nee₀ hy) x)) fun _ _ R R' x h => and_congr_left fun _ => stepT_loc h
end
end LogicUnity.CrossRepo.WeakBase.Gts.Pit

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Gts.Unp RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (Fnd fndSent tru_fndSent ar_fnd ftm_fnd_iff_prv)
open LogicUnity.CrossRepo.WeakBase.Ftm (ftmSent)
open LogicUnity.CrossRepo.WeakBase.Gtz (Or' Mem mem_lt Ar)
open LogicUnity.CrossRepo.WeakBase.Unprov (nm cd_nm cd_cons PAx cons_rca ar_and)
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### Derivable from S₀ and the formulas `Nd c` -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {k c : 𝔐.N}
/-- **x is derivable from S₀ and the formulas `Nd c`, c a canonical code.** -/
def TP₀ (x : 𝔐.N) : Prop := Dv₀ (insert x (Nds 𝔐))
theorem TP₀.tp {x : 𝔐.N} (h : TP₀ x) : TP x := Dv₀.dv h
/-- **S₀ derives the statement `psi` at the numerals of k and c.** -/
theorem psi_at₀ (k c : 𝔐.N) : Dv₀ {gC (nil : Fin 0 → 𝔐.N) (nms k c) psi} := by
  have a : Dv₀ {(sC psiS : 𝔐.N)} := dv_of_prv₀ psi_prv
  have e0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have b := Dv₀.inst (Γ := ∅) e0 cdx0 psi.all (cd_nm k) (a.mono (by rintro X rfl; exact .inl rfl))
  have d := Dv₀.inst (Γ := ∅) (cd_cons e0 (cd_nm k)) cdx0 psi (cd_nm c) b
  have e : (Fin.cons (nm c) (Fin.cons (nm k) nil) : Fin 2 → 𝔐.N) = nms k c := by
    funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
  rw [e] at d
  exact d.mono (by rintro X (rfl | h); exacts [rfl, h.elim])
transport ub_at
theorem tp_mp₀ {A B : 𝔐.N} (a : Gts.Fm 0 0 A) (b : Gts.Fm 0 0 B) (h : TP₀ (Or' (Gts.ng A) B)) (k : TP₀ A) : TP₀ B := by
  refine Dv₀.cut (C := A) (h := k.mono ?_) (Dv₀.impE h a b) a
  rintro X (e | m); exacts [.inl e, .inr (.inr m)]
theorem tp_of₀ {A : 𝔐.N} (h : Dv₀ {A}) : TP₀ A := h.mono (by rintro X rfl; exact .inl rfl)
/-- **For each k, ∃n `Dk k n` is derivable from S₀ and the `Nd c`.** -/
theorem tp_dk₀ (k : 𝔐.N) : TP₀ (at1 dkF k) := by
  obtain ⟨c, h⟩ := ub_ex k
  have a := tp_of₀ (psi_at₀ k c)
  have f := fun φ => fm_gC (cd2 k c) cdx0 φ
  rw [psi, gC_imp] at a
  have b := tp_mp₀ (f _) (f _) a (tp_of₀ (ub_at₀ h))
  rw [gC_imp, gC_sub, gC_sub] at b
  exact tp_mp₀ (fm_at1 ndF c) (fm_at1 dkF k) b (Dv₀.idn (fm_at1 ndF c) (.inl rfl) (.inr ⟨c, h.cod, rfl⟩))
end

/-! ### The sentence -/

noncomputable section
-- "x is derivable from S₀ and the `Nd c`", in the form ∃z θ', θ' bounded; and the same for ∃x θ(x, numeral of y).
transport tpS tpSg
/-- **∀y ("∃x θ(x, numeral of y) is derivable from S₀ and the `Nd c`" ⟹ ∃x θ(x, y)).** -/
def RfT₀ (θ : Fml Tm 2 0) : Sentence := ((tpSg₀ θ).θ.ex ⟹ θ.ex).all
/-- **What it says in a model of RCA₀.** -/
theorem tru_RfT₀ (𝔐 : Model.{0}) [RCA0 𝔐] (θ : Fml Tm 2 0) : Syn.Tru 𝔐 (RfT₀ θ) ↔ ∀ y : 𝔐.N, TP₀ (at1 θ.ex y) → Sat θ.ex (fun _ => y) nil := by
  refine sat_all.trans (forall_congr' fun y => sat_imp.trans ?_)
  have e : (cns y nil : Fin 1 → 𝔐.N) = fun _ => y := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  rw [e]
  exact imp_congr (sat_ex.trans ((tpSg₀ θ).sat 𝔐 (fun _ => y) nil).symm) Iff.rfl
theorem ar_RfT₀ {θ : Fml Tm 2 0} (b : Bdd θ) : Ar (RfT₀ θ) = true := ar_and.mpr ⟨show Ar (tpSg₀ θ).θ = true from Fnf.Pit.ar_bdd (tpSg₀ θ).b rfl, show Ar θ = true from Fnf.Pit.ar_bdd b rfl⟩
end

/-! ### The theorems -/

/-- **For one bounded θ the truth of its derivable instances is equivalent to the finite statement.** -/
theorem rft₀_iff (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 (RfT₀ dkT) ↔ Syn.Tru 𝔐 fndSent := by
  refine ⟨fun h => (tru_fndSent 𝔐).mpr (fnd_iff.mpr fun k => (sat_dkF 𝔐 (fun _ => k) nil).mp ?_), fun h => (tru_RfT₀ 𝔐 dkT).mpr fun y _ => ?_⟩
  · have a := tp_dk₀ k
    rw [dkF_eq] at a ⊢; exact (tru_RfT₀ 𝔐 dkT).mp h k a
  · have a : Sat dkF (fun _ => y) nil := (sat_dkF 𝔐 (fun _ => y) nil).mpr (fnd_iff.mp ((tru_fndSent 𝔐).mp h) y)
    rwa [dkF_eq] at a
theorem rft₀_iff_prv : Prv RCA (RfT₀ dkT ⟺ fndSent) := Fnf.Pit.prv_eqv fun 𝔐 _ => rft₀_iff 𝔐
/-- **RCA₀ derives the finite statement from the truth of the derivable instances of one formula ∃x θ.** -/
theorem rft₀_fnd_prv : Prv RCA (RfT₀ dkT ⟹ fndSent) := Fnf.Pit.prv_impl fun 𝔐 _ h => (rft₀_iff 𝔐).mp h
theorem rft₀_ftm_prv : Prv RCA (RfT₀ dkT ⟹ ftmSent) := Fnf.Pit.prv_impl fun 𝔐 M h =>
  (sat_iff.mp (ftm_fnd_iff_prv.sound 𝔐 (rca_iff.mpr M))).mpr (sat_imp.mp (rft₀_fnd_prv.sound 𝔐 (rca_iff.mpr M)) h)
/-- The derivation in Peano arithmetic. -/
theorem rft₀_fnd_pa : Prv PAx (RfT₀ dkT ⟹ fndSent) := cons_rca rft₀_fnd_prv (ar_and.mpr ⟨ar_RfT₀ dkT_bdd, ar_fnd⟩)
/-- **The sentence for S gives the one for S₀**, for each θ. -/
theorem rft_rft₀_prv (θ : Fml Tm 2 0) : Prv RCA (RfT θ ⟹ RfT₀ θ) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_RfT₀ 𝔐 θ).mpr fun y p => (tru_RfT 𝔐 θ).mp h y p.tp

/-- **The scheme for ACA₀ with the formulas `Nd c`**, one sentence for each bounded θ with one parameter. -/
def RFN₀ : Set Sentence := {χ | ∃ θ : Fml Tm 2 0, Bdd θ ∧ χ = RfT₀ θ}
theorem rfn₀_mp {φ : Sentence} (h : Prv RCA (RfT₀ dkT ⟹ φ)) : Prv (RCA ∪ RFN₀) φ := prv_iff.{0}.mpr fun 𝔐 M =>
  sat_imp.mp (h.sound 𝔐 fun χ m => M χ (.inl m)) (M _ (.inr ⟨dkT, dkT_bdd, rfl⟩))
/-- **RCA₀ with this scheme derives the finite statement on notations.** -/
theorem rfn₀_fnd : Prv (RCA ∪ RFN₀) fndSent := rfn₀_mp rft₀_fnd_prv
/-- **… and the finite form of the tree theorem for terms over c, g, f.** -/
theorem rfn₀_ftm : Prv (RCA ∪ RFN₀) ftmSent := rfn₀_mp rft₀_ftm_prv
/-- The scheme for S gives each sentence of the scheme for S₀. -/
theorem rfn_rfn₀ {χ : Sentence} (h : χ ∈ RFN₀) : Prv (RCA ∪ RFN) χ := by
  obtain ⟨θ, b, rfl⟩ := h
  exact prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp ((rft_rft₀_prv θ).sound 𝔐 fun χ m => M χ (.inl m)) (M _ (.inr ⟨θ, b, rfl⟩))
end LogicUnity.CrossRepo.WeakBase.Exact
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rft₀_fnd_pa
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rfn₀_ftm
#print axioms LogicUnity.CrossRepo.WeakBase.Exact.rfn_rfn₀
