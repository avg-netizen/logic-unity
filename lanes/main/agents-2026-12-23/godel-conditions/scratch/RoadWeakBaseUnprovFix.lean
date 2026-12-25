import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE: provability predicates and the fixed point, for any coding by numbers

For any map `num` from sentences to natural numbers; no coded system is fixed here.

* **`pB h num φ`**: for a relation P(x) of the form ∃z θ (`Sg`), the sentence "P(the number of φ)": ∃z θ with the numeral of `num φ` put in. `tru_pB`: what it says in each model; `pB_shape`: it is ∃z θ' with θ' bounded; `ar_pB`: it has no set variable.
* **`diag`**: the fixed point. If a function D of the class `PfF` gives, at the number o(ψ) of the open formula ψ, the number of the sentence ψ(numeral of o(ψ)), then for each β without set variables there is a sentence G without set variables such that RCA₀ derives G ⟺ ¬ β(numeral of the number of G).
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (L Ar ar_sub)

set_option autoImplicit false

section
variable {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (h : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (num : Sentence → ℕ)
/-- **P(the number of φ)**, as a sentence. -/
def pB (φ : Sentence) : Sentence := h.θ.ex.at (nT (num φ))
theorem tru_pB (𝔐 : Model.{0}) [RCA0 𝔐] (φ : Sentence) : Syn.Tru 𝔐 (pB h num φ) ↔ P 𝔐 (L (num φ)) := by
  refine (sat_at _ _).trans (sat_ex.trans ((h.sat 𝔐 _ _).symm.trans ?_))
  exact iff_of_eq (congrArg (P 𝔐) (ev_nT _ _))
theorem pB_shape (φ : Sentence) : ∃ θ : Fml Tm 1 0, Bdd θ ∧ pB h num φ = θ.ex :=
  ⟨h.θ.sub (lft (Fin.cons (nT (num φ)) Tm.var)) id, h.b.sub _ _, rfl⟩
theorem ar_pB (φ : Sentence) : Ar (pB h num φ) = true := (ar_sub _ _ _).trans (show Ar h.θ = true from Pit.ar_bdd h.b rfl)
end

/-- **The fixed point.** -/
theorem diag {D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (hD : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => D 𝔐 (v 0)) (num : Sentence → ℕ) (o : Fml Tm 1 0 → ℕ)
    (h : ∀ (ψ : Fml Tm 1 0), Ar ψ = true → ∀ (𝔐 : Model.{0}) [RCA0 𝔐], D 𝔐 (L (o ψ)) = L (num (ψ.at (nT (o ψ))))) (β : Fml Tm 1 0) (a : Ar β = true) :
    ∃ G : Sentence, Ar G = true ∧ Prv RCA (G ⟺ ∼(β.at (nT (num G)))) := by
  let ψ : Fml Tm 1 0 := ∼(hD.d.pos.θ.ex ⋏ β.sub (fun _ => .var 0) id).ex
  have aψ : Ar ψ = true := ar_and.mpr ⟨show Ar hD.d.pos.θ = true from Pit.ar_bdd hD.d.pos.b rfl, (ar_sub _ _ _).trans a⟩
  refine ⟨ψ.at (nT (o ψ)), (ar_sub _ _ _).trans aψ, Pit.prv_eqv fun 𝔐 _ => ?_⟩
  have e := h ψ aψ 𝔐
  generalize num (ψ.at (nT (o ψ))) = g at e ⊢
  refine (sat_at _ _).trans (not_congr (Iff.trans ?_ (sat_at _ _).symm))
  have s (x y : 𝔐.N) : Sat (hD.d.pos.θ.ex ⋏ β.sub (fun _ => .var 0) id) (cns y (cns x nil)) nil ↔ y = D 𝔐 x ∧ Sat β (cns y nil) nil := by
    refine and_congr (sat_ex.trans (hD.d.pos.sat 𝔐 (cns y (cns x nil)) nil).symm) ((sat_sub _ _ _ _ _).trans (iff_of_eq (congrArg (Sat β · _) (funext fun i => ?_))))
    rw [Fin.fin_one_eq_zero i]; rfl
  refine sat_ex.trans ((exists_congr fun y => s _ y).trans ?_)
  have v (m : ℕ) : ev (nT m) (nil : Fin 0 → 𝔐.N) = L m := ev_nT _ m
  rw [exists_eq_left, v, v, e]
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.diag
