import LogicUnity.CrossRepo.RoadWeakBasePitCov
import LogicUnity.CrossRepo.RoadWeakBasePitPat
import LogicUnity.CrossRepo.RoadWeakBaseKpiNat

/-!
# WEAK BASE: the two consistency sentences as ∀x θ with bounded θ, and the four sentences together

* **`patPi1`**, **`paPi1`**: sentences of the form ∀x θ; **`patPi1_shape`**, `paPi1_shape`: θ is bounded (`Bdd`). **`pat_pi1_prv`**, **`pa_pi1_prv`**: RCA₀ derives that they are equivalent to `patArSent` and `paArSent`.
* **`flmPi2_patPi1_prv`**, **`flmPi2_paPi1_prv`**, `ffmPi2_flmPi2_prv`: the known implications for the sentences with a visible form. **`ar_pi`**: none of the four sentences has a set variable, free or bound.
* `pi_nat`: the four sentences are true on ℕ, by `ffm_true` and `flm_true` of `RoadWeakBaseKpiNat`.
* `not_bdd`: a control. `Bdd` does not hold for a formula with an unbounded quantifier.

Here x bounds the derivation d and a witness for "d is a derivation of the contradiction".
Not claimed: a sentence in which x is the derivation itself; that no simpler form exists.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnl RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar Der need nee der_nee patArSent tru_patArSent)
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil (HDer fml Fa)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- "d is a derivation of the empty sequent in PAT." -/
def patDec : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Der (v 0) ∧ need (v 0) = 0 :=
  (Pf.and (.ap3 (P := fun _ _ _ _ x => Der x) aDer .zero .zero (.var 0)) (.eqF (afnee (.var 0)) .zero)).cast fun 𝔐 _ v _ => and_congr_right fun h => by rw [der_nee h]
/-- "d is a derivation of ⊥ in the usual Peano arithmetic." -/
def paDec : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => HDer (v 0) ∧ fml (v 0) = Fa := .and dHDer (.eqF dfml (gnd (gnd .zero .zero 0) (gnd .zero .zero 0) 7))
def patSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, Der d ∧ need d = 0 := .ex (R := fun _ _ _ d _ => Der d ∧ need d = 0) patDec.pos
def paSg : Sg (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := .ex (R := fun _ _ _ d _ => HDer d ∧ fml d = Fa) paDec.pos

/-- **PAT has no derivation of the empty sequent**, as a sentence ∀x θ. -/
def patPi1 : Sentence := (∼patSg.θ).all
/-- **The usual Peano arithmetic does not derive ⊥**, as a sentence ∀x θ. -/
def paPi1 : Sentence := (∼paSg.θ).all
/-- **The shape**: ∀x θ with a bounded formula θ without set variables. -/
theorem patPi1_shape : ∃ θ : Fml Tm 1 0, Bdd θ ∧ patPi1 = θ.all := ⟨_, .not patSg.b, rfl⟩
theorem paPi1_shape : ∃ θ : Fml Tm 1 0, Bdd θ ∧ paPi1 = θ.all := ⟨_, .not paSg.b, rfl⟩
theorem tru_pi1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin 0 → 𝔐.N) → (Fin 0 → 𝔐.sets) → Prop} (h : Sg P) (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 (∼h.θ).all ↔ ¬ P 𝔐 nil nil :=
  not_exists.symm.trans (not_congr (h.sat 𝔐 _ _).symm)
/-- **What the sentences say in a model of RCA₀.** -/
theorem tru_patPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 patPi1 ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := tru_pi1 patSg 𝔐
theorem tru_paPi1 (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 paPi1 ↔ ¬ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := tru_pi1 paSg 𝔐
/-- **RCA₀ derives: `patArSent` is equivalent to the sentence `patPi1` of the form ∀x θ.** -/
theorem pat_pi1_prv : Prv RCA (patArSent ⟺ patPi1) := prv_eqv fun 𝔐 _ => (tru_patArSent 𝔐).trans (tru_patPi1 𝔐).symm
/-- **RCA₀ derives: `paArSent` is equivalent to the sentence `paPi1` of the form ∀x θ.** -/
theorem pa_pi1_prv : Prv RCA (paArSent ⟺ paPi1) := prv_eqv fun 𝔐 _ => (tru_paArSent 𝔐).trans (tru_paPi1 𝔐).symm

/-! ### The four sentences together -/

/-- An implication that holds in all models of RCA₀ is derived. -/
theorem prv_impl {φ ψ : Sentence} (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Syn.Tru 𝔐 φ → Syn.Tru 𝔐 ψ) : Prv RCA (φ ⟹ ψ) :=
  Uni.Df.prv (K := fun 𝔐 _ => Syn.Tru 𝔐 φ → Syn.Tru 𝔐 ψ) ⟨φ ⟹ ψ, fun 𝔐 _ v V => by rw [sat_imp, Subsingleton.elim v nil, Subsingleton.elim V nil]; rfl⟩ fun 𝔐 _ => h 𝔐
/-- **RCA₀ derives: the finite form with k + i rows implies that PAT has no derivation of the empty sequent**, a sentence ∀∃θ implies a sentence ∀θ. -/
theorem flmPi2_patPi1_prv : Prv RCA (flmPi2 ⟹ patPi1) := prv_impl fun 𝔐 _ h => (tru_patPi1 𝔐).mpr (pat_of_flm ((tru_flmPi2 𝔐).mp h))
/-- **The same for the usual Peano arithmetic.** -/
theorem flmPi2_paPi1_prv : Prv RCA (flmPi2 ⟹ paPi1) := prv_impl fun 𝔐 _ h => (tru_paPi1 𝔐).mpr fun ⟨_, hd, b⟩ => pat_of_flm ((tru_flmPi2 𝔐).mp h) (Gtz.Hil.hder_bot hd b)
theorem ffmPi2_flmPi2_prv : Prv RCA (ffmPi2 ⟹ flmPi2) := prv_impl fun 𝔐 _ h => (tru_flmPi2 𝔐).mpr (flm_of_ffm ((tru_ffmPi2 𝔐).mp h))

/-- A bounded formula without free set variables has no set variable. -/
theorem ar_bdd {n k : ℕ} {θ : Fml Tm n k} (h : Bdd θ) : k = 0 → Ar θ = true := by
  induction h with
  | eq | lt => exact fun _ => rfl
  | mem t X => rintro rfl; exact X.elim0
  | not _ ih => exact fun e => ih e
  | and _ _ ih ih' => exact fun e => Bool.and_eq_true_iff.mpr ⟨ih e, ih' e⟩
  | ball t _ ih => exact fun e => Bool.and_eq_true_iff.mpr ⟨rfl, ih e⟩
/-- **None of the four sentences has a set variable, free or bound.** -/
theorem ar_pi : Ar flmPi2 = true ∧ Ar ffmPi2 = true ∧ Ar patPi1 = true ∧ Ar paPi1 = true := ⟨(ar_bdd flmSg.b rfl :), (ar_bdd ffmSg.b rfl :), (ar_bdd patSg.b rfl :), (ar_bdd paSg.b rfl :)⟩
/-- **The four sentences are true on ℕ.** -/
theorem pi_nat : Syn.Tru standard flmPi2 ∧ Syn.Tru standard ffmPi2 ∧ Syn.Tru standard patPi1 ∧ Syn.Tru standard paPi1 := by
  have f : Flm standard := (tru_flmArSent _).mp Kpi.flm_true
  exact ⟨(tru_flmPi2 _).mpr f, (tru_ffmPi2 _).mpr ((tru_ffmArSent _).mp Kpi.ffm_true), (tru_patPi1 _).mpr (pat_of_flm f), (tru_paPi1 _).mpr fun ⟨_, hd, b⟩ => pat_of_flm f (Gtz.Hil.hder_bot hd b)⟩
/-- Control: `Bdd` does not hold for "∀x, x = x". -/
theorem not_bdd : ¬ Bdd (Fml.all (Fml.eq (Tm.var 0) (Tm.var 0)) : Fml Tm 0 0) := by
  intro h; cases h
end
end LogicUnity.CrossRepo.WeakBase.Fnf.Pit
