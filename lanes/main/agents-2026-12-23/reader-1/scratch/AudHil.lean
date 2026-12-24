import LogicUnity.CrossRepo.RoadWeakBaseGtzHilStd
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilSen
/-! Second reading of `gentzen-coded`: the formulas with a coded derivation, by a list of my own, written from `UsualPa.PA`. -/
set_option autoImplicit false
namespace AudHil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Hil RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
def Th (X : 𝔐.N) : Prop := ∃ d : 𝔐.N, HDer d ∧ fml d = X
/-- The axioms, in the order of `UsualPa.PA`. -/
inductive Ax : 𝔐.N → Prop
  | k1a (A B : 𝔐.N) : Hf 0 A → Hf 0 B → Ax (Im A (Im B A))
  | k1b (A B C : 𝔐.N) : Hf 0 A → Hf 0 B → Hf 0 C → Ax (Im (Im A B) (Im (Im A (Im B C)) (Im A C)))
  | k8 (A : 𝔐.N) : Hf 0 A → Ax (Im (Im (Im A Fa) Fa) A)
  | k10 (A t : 𝔐.N) : Hf 1 A → Tm 0 t → Ax (Im (Al A) (Gtz.ins t 0 A))
  | k13 (A : 𝔐.N) : Hf 1 A → Ax (Im (Gtz.ins (cst 0) 0 A) (Im (Al (Im A (nxt 0 A))) (Al A)))
  | k14 (s t : 𝔐.N) : Tm 0 s → Tm 0 t → Ax (Im (Eq' (Sc s) (Sc t)) (Eq' s t))
  | k15 (s : 𝔐.N) : Tm 0 s → Ax (Im (Eq' (Sc s) (cst 0)) Fa)
  | k16 (r s t : 𝔐.N) : Tm 0 r → Tm 0 s → Tm 0 t → Ax (Im (Eq' r s) (Im (Eq' r t) (Eq' s t)))
  | k17 (s t : 𝔐.N) : Tm 0 s → Tm 0 t → Ax (Im (Eq' s t) (Eq' (Sc s) (Sc t)))
  | k18 (s : 𝔐.N) : Tm 0 s → Ax (Eq' (Ad s (cst 0)) s)
  | k19 (s t : 𝔐.N) : Tm 0 s → Tm 0 t → Ax (Eq' (Ad s (Sc t)) (Sc (Ad s t)))
  | k20 (s : 𝔐.N) : Tm 0 s → Ax (Eq' (Mu s (cst 0)) (cst 0))
  | k21 (s t : 𝔐.N) : Tm 0 s → Tm 0 t → Ax (Eq' (Mu s (Sc t)) (Ad (Mu s t) s))
/-- **X has a coded derivation iff X is an axiom, or comes by modus ponens or generalization from formulas that have one.** In every model. -/
theorem th_iff (X : 𝔐.N) : Th X ↔ Ax X ∨ (∃ A, Th A ∧ Th (Im A X)) ∨
    ∃ C A a, X = Im C (Al A) ∧ Hf 0 C ∧ Hf 1 A ∧ ¬ Oc a C ∧ ¬ Oc a A ∧ Th (Im C (Gtz.ins (fv a) 0 A)) := by
  have z := tm_zero (𝔐 := 𝔐) (k := 0)
  constructor
  · rintro ⟨d, h, rfl⟩
    rcases hder_cases h with ⟨i, a, b, c, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨C, A, a, e, rfl⟩
    · left; rw [fml_ax]
      rcases hder_ax.mp h with ⟨rfl, p, q⟩ | ⟨rfl, p, q, r⟩ | ⟨rfl, p⟩ | ⟨rfl, p, q⟩ | ⟨rfl, p⟩ | ⟨h, p, q, r⟩
      · simpa [axf] using Ax.k1a a b p q
      · simpa [axf] using Ax.k1b a b c p q r
      · simpa [axf] using Ax.k8 a p
      · simpa [axf] using Ax.k10 a b p q
      · simpa [axf] using Ax.k13 a p
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [axf] using Ax.k14 a b p q
        · simpa [axf] using Ax.k15 a p
        · simpa [axf] using Ax.k16 a b c p q r
        · simpa [axf] using Ax.k17 a b p q
        · simpa [axf] using Ax.k18 a p
        · simpa [axf] using Ax.k19 a b p q
        · simpa [axf] using Ax.k20 a p
        · simpa [axf] using Ax.k21 a b p q
    · obtain ⟨-, -, ⟨p, q⟩, r, s⟩ := hder_mp.mp h
      rw [fml_mp]; exact .inr (.inl ⟨A, ⟨e, p, q⟩, f, r, s⟩)
    · obtain ⟨p, q, ⟨r, s⟩, t, w⟩ := hder_gen.mp h
      rw [fml_gen]; exact .inr (.inr ⟨C, A, a, rfl, p, q, r, s, e, t, w⟩)
  · rintro (h | ⟨A, ⟨d, p, rfl⟩, e, q, r⟩ | ⟨C, A, a, rfl, p, q, r, s, d, t, w⟩)
    · cases h with
      | k1a A B p q => exact ⟨_, (hder_k1a (c := 0)).1.mpr ⟨p, q⟩, hder_k1a.2⟩
      | k1b A B C p q r => exact ⟨_, hder_k1b.1.mpr ⟨p, q, r⟩, hder_k1b.2⟩
      | k8 A p => exact ⟨_, (hder_k8 (b := 0) (c := 0)).1.mpr p, hder_k8.2⟩
      | k10 A t p q => exact ⟨_, (hder_k10 (c := 0)).1.mpr ⟨p, q⟩, hder_k10.2⟩
      | k13 A p => exact ⟨_, (hder_k13 (b := 0) (c := 0)).1.mpr p, hder_k13.2⟩
      | k14 s t p q => exact ⟨_, hder_k14.1.mpr ⟨p, q, z⟩, hder_k14.2⟩
      | k15 s p => exact ⟨_, hder_k15.1.mpr ⟨p, z, z⟩, hder_k15.2⟩
      | k16 r s t p q w => exact ⟨_, hder_k16.1.mpr ⟨p, q, w⟩, hder_k16.2⟩
      | k17 s t p q => exact ⟨_, hder_k17.1.mpr ⟨p, q, z⟩, hder_k17.2⟩
      | k18 s p => exact ⟨_, hder_k18.1.mpr ⟨p, z, z⟩, hder_k18.2⟩
      | k19 s t p q => exact ⟨_, hder_k19.1.mpr ⟨p, q, z⟩, hder_k19.2⟩
      | k20 s p => exact ⟨_, hder_k20.1.mpr ⟨p, z, z⟩, hder_k20.2⟩
      | k21 s t p q => exact ⟨_, hder_k21.1.mpr ⟨p, q, z⟩, hder_k21.2⟩
    · have f := hder_hf q
      rw [r, hf_im] at f
      exact ⟨_, hder_mp.mpr ⟨f.1, f.2, ⟨p, rfl⟩, q, r⟩, fml_mp⟩
    · exact ⟨_, hder_gen.mpr ⟨p, q, ⟨r, s⟩, t, w⟩, fml_gen⟩
open LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni
/-- `paSent`: no coded derivation of ⊥; and the three derivations have no hypothesis. -/
example (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 paSent ↔ ¬ Th (Fa : 𝔐.N) := tru_paSent 𝔐
example : (∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (patSent ⟹ paSent)) ∧ (∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (epsSent ⟹ paSent)) ∧
    ∃ Γ : List Sentence, (∀ ψ ∈ Γ, ψ ∈ RCA) ∧ Drv Γ (ndSent ⟹ paSent) := ⟨pat_pa_prv, eps_pa_prv, nd_pa_prv⟩
/-- On ℕ ⊥ is the code of mathlib's ⊥: `paSent` speaks of `UsualPa.PA ⊥`. -/
example : Th (Fa : (standard : Model.{0}).N) ↔ LogicUnity.CrossRepo.UsualPa.PA ⊥ := (pa_iff ⊥).symm
end AudHil
#check @LogicUnity.CrossRepo.WeakBase.Gtz.Hil.pa_iff
#check @LogicUnity.CrossRepo.WeakBase.Gtz.Hil.idn_fm
#print axioms AudHil.th_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.pa_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.hder_der
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.eps_pa_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.nd_pa_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.pat_pa_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.k18_prv
