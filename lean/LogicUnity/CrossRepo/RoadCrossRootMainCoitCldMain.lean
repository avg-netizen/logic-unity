import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldMul
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldExample
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldDiag

/-!
# Iterated ultrapowers of (L_δ[V], ∈, V) for closed δ

The main theorems with closed δ, without a condition on limits. δ is closed, V is normal on κ < δ for the sets and functions in L_δ[V], and functions are taken from L_δ[V].

`level_closed`: **a well-founded iterated ultrapower along a well-order is a level (L_δ'[V'], ∈, V') with closed δ' ≥ δ, and V' is normal on κ' at δ'.** `theta_closed`: along a regular θ > |δ|, ℵ₀ it is
(L_δ'[C_θ], ∈, C_θ) with closed δ'. `stage_closed`: the length of each stage is closed.
Comparison is `compare_theta`, stages of stages `stage_add`, `iterOf_add`, `stage_theta`, `stage_compare`, agreement `agree`, `agree_club`; they need only ω·δ = δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

/-- **Theorem.** -/
theorem level_closed (hc : Closed (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (W : Type u) [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}}
    (hN : IterOf (S₀ := levS A V) (kp V c) W N) (wf : WellFounded N.E) :
    ∃ (δ' κ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Closed δ' ∧ typeLT A ≤ δ' ∧ κ' < δ' ∧ NormalAt V' κ' δ' ∧ Nonempty (Iso N (levZ V' δ')) := by
  have hE := omc_of_closed hc
  obtain ⟨δ', κ', V', -, h2, h3, h4, ⟨i⟩⟩ := ultrapower_level hE H W hN wf
  obtain ⟨k⟩ := (iter_iff hE H W N).mp hN
  exact ⟨δ', κ', V', iterate_closed hE H hc (k.trans i), h2, h3, h4, ⟨i⟩⟩

/-- **Theorem.** Along a regular uncountable θ > |δ|. -/
theorem theta_closed (hc : Closed (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) {N : Str.{u+1}}
    (hN : IterOf (S₀ := levS A V) (kp V c) (Stage θ) N) (wf : WellFounded N.E) :
    ∃ δ' : Ordinal.{u}, Closed δ' ∧ typeLT A ≤ δ' ∧ θ.ord < δ' ∧ NormalAt (clubZ θ) θ.ord δ' ∧ Nonempty (Iso N (levZ (clubZ θ) δ')) := by
  have hE := omc_of_closed hc
  obtain ⟨δ', -, h2, h3, h4, ⟨i⟩⟩ := ultrapower_theta hE H r h hA hN wf
  obtain ⟨k⟩ := (iter_iff hE H (Stage θ) N).mp hN
  exact ⟨δ', iterate_closed hE H hc (k.trans i), h2, h3, h4, ⟨i⟩⟩

/-- The length of a stage is closed. -/
theorem stage_closed (hc : Closed (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I] (S : Stg (omc_of_closed hc) H I) : Closed (typeLT S.B) :=
  iterate_closed (omc_of_closed hc) H hc (V' := S.V) (δ' := typeLT S.B) S.i

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
