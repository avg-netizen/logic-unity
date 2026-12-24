import LogicUnity.CrossRepo.RoadWeakBaseRebSen

universe u
namespace LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase Res Rea RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]
set_option autoImplicit false

/-- The theorem in the words of `closed_parts`: Φ is a property of m points that depends only on the pattern of a closed set around them and their places in it. -/
theorem reb_words (R : RebB 𝔐) {D L : Set 𝔐.N} (w : WO D L) {B : 𝔐.N} (hB : B ∈ Pw D L) (m : 𝔐.N) (Φ : 𝔐.N → Prop) (inv : InvB D L B m Φ) (hΦ : TypOfB D L B m Φ ∈ 𝔐.sets) :
    ∃ T : 𝔐.N, (∀ a, a < len T → ∀ s, Pts D L m s → TypB D L B s (ent T a) → Φ s) ∧
      (∀ ρ, ((Pts D L m ρ ∧ Φ ρ) ∧ ∀ s, Pts D L m s → Φ s → Abv L m s ρ → s = ρ) ↔ ∃ a, a < len T ∧ LeaT D L B m (ent T a) ρ) ∧
      ∀ s, Pts D L m s → Φ s → ∃ a, a < len T ∧ ∃ ρ, LeaT D L B m (ent T a) ρ ∧ Abv L m ρ s := by
  have l := w.toLin
  have e {s : 𝔐.N} (hs : Pts D L m s) := propB_iff l hB inv hs
  obtain ⟨T, h1, h2, h3⟩ := R D L w B hB m _ hΦ
  refine ⟨T, fun a ha s hs h => (e hs).mpr ⟨_, h1 a ha, h⟩, fun ρ => ?_, fun s hs h => h3 s hs ((e hs).mp h)⟩
  rw [← h2 ρ]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, (e a).mp b⟩, fun s hs k => c s hs ((e hs).mpr k)⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, (e a).mpr b⟩, fun s hs k => c s hs ((e hs).mp k)⟩⟩

/-- `HullB` and `TypB` for β = 0 are those without named maps, also in `RebAt`. -/
example (D L : Set 𝔐.N) (s y : 𝔐.N) : HullB D L 0 s y ↔ Hull D L s y := Iff.rfl
example (D L : Set 𝔐.N) (m t ρ : 𝔐.N) : LeaT D L 0 m t ρ ↔ Lea D L m t ρ := Iff.rfl
example (D L Θ : Set 𝔐.N) (m ρ : 𝔐.N) : MinB D L 0 m Θ ρ ↔ MinP D L m Θ ρ := Iff.rfl
/-- The strict wording of "minimal": no tuple with the property is below at all places and strictly below at one. -/
theorem minB_strict {D L Θ : Set 𝔐.N} (l : Lin D L) {B m ρ : 𝔐.N} : MinB D L B m Θ ρ ↔ (Pts D L m ρ ∧ TypInB D L B Θ ρ) ∧ ¬ ∃ s, Pts D L m s ∧ TypInB D L B Θ s ∧ Abv L m s ρ ∧ ∃ i, i < m ∧ LexS L (ent s i) (ent ρ i) := by
  refine and_congr_right fun ⟨h, _⟩ => ⟨fun k ⟨s, h1, h2, h3, i, hi, q⟩ => ?_, fun k s h1 h2 h3 => ?_⟩
  · rw [k s h1 h2 h3] at q; exact (pw_lin l).irr _ (h.2.2 i hi) (lexL.mpr q)
  · refine abv_anti l h1 h h3 fun i hi q => k ⟨s, h1, h2, h3, i, hi, q⟩

end LogicUnity.CrossRepo.WeakBase.Reb
open LogicUnity.CrossRepo.WeakBase
#print axioms Reb.reb_words
#print axioms Reb.minB_strict
#print axioms Reb.typB_ex
#print axioms Reb.typB_uniq
#print axioms Reb.typB_inv
#print axioms Reb.typB_ren
#print axioms Reb.propB_iff
#print axioms Reb.cano_low
#print axioms Reb.reb_up
#print axioms Reb.lea_of_reb
#print axioms Reb.woq_of_reb
#print axioms Reb.reb_iff
#print axioms Syn.tru_reb
#print axioms Syn.reb_prv
