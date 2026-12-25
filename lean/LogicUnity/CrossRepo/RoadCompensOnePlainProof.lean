import LogicUnity.CrossRepo.RoadCompensOnePlain
import LogicUnity.CrossRepo.RoadStrengthPlainProof
import LogicUnity.CrossRepo.RoadCompensOne
import LogicUnity.CrossRepo.LineagesComparison

/-!
# The plain statements on order 1 with addition: proofs

`compensOne : Results`. Bridges from the definitions of `RoadCompensOnePlain` to the theorems of the project. The core of pure order n in the plain sense is `canonicalCore n false` for
every n (`core_pure`); with addition this is `Strength.core_eq`.
-/

namespace LogicUnity.CompensOne

open OriginalProblems.Patterns hiding Ord
open Ordinal Proofs.N27 Proofs.N61 LogicUnity.OrderThree LogicUnity.Strength LogicUnity.CrossRepo
open Wilken2021 (oneInf stdΩ)

set_option autoImplicit false

local notation "Rw" => fun n => canon (· ≤ n) false

section Core
variable {n m : ℕ} {f g : Fin m → Ord}

lemma diag_pure : signedDiagram (Rw n) n false f = signedDiagram (Rw n) n false g ↔ (∀ i j, f i ≤ f j ↔ g i ≤ g j) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ i j, Le n false k (f i) (f j) ↔ Le n false k (g i) (g j) := by
  have hR := hQ n false
  rw [signedDiagram_exact]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨fun i j => ?_, fun k k1 kn i j => ?_⟩
    · rw [← hR.1, ← hR.1]; exact h1 0 i j
    · rw [le_canon k1 kn, le_canon k1 kn]; exact h1 ⟨k, Nat.lt_succ_of_le kn⟩ i j
  · rintro ⟨h0, h2⟩
    refine ⟨fun k i j => ?_, fun h => (Bool.false_ne_true h).elim⟩
    obtain ⟨k, kn⟩ := k
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · exact (hR.1 _ _).trans ((h0 i j).trans (hR.1 _ _).symm)
    · exact (le_canon k1 (Nat.le_of_lt_succ kn) _ _).symm.trans ((h2 k k1 (Nat.le_of_lt_succ kn) i j).trans (le_canon k1 (Nat.le_of_lt_succ kn) _ _))

/-- The pure core of the plain definition is the canonical core, for every order. -/
theorem core_pure (n : ℕ) : Core n false = canonicalCore n false := by
  have nc : ∀ {p : Prop}, false = true → p := fun h => (Bool.false_ne_true h).elim
  ext x
  constructor
  · rintro ⟨U, ⟨-, h⟩, xU⟩
    obtain ⟨m, f, hf, rf⟩ := exists_enum U
    have mem : ∀ i, f i ∈ U := fun i => Finset.mem_coe.1 (rf ▸ Set.mem_range_self i)
    have sur : ∀ x ∈ U, ∃ i, f i = x := fun x hx => by rw [← Set.mem_range, rf]; exact hx
    refine ⟨m, _, f, ⟨⟨hf, nc, rfl⟩, fun g hg le => ?_⟩, sur x xU⟩
    obtain ⟨g1, -, g3⟩ := hg
    obtain ⟨-, e2⟩ := diag_pure.1 g3
    let F : Ord → Ord := Function.extend f g id
    have eF : ∀ i, F (f i) = g i := fun i => hf.injective.extend_apply g id i
    refine funext fun i => ?_
    rw [← eF]
    refine h F ⟨⟨fun x hx y hy l => ?_, nc, nc⟩, fun x hx y hy k k1 kn => ?_⟩ (fun x hx => ?_) _ (mem i)
    · obtain ⟨i, rfl⟩ := sur x hx
      obtain ⟨j, rfl⟩ := sur y hy
      rw [eF, eF]; exact g1 (hf.lt_iff_lt.1 l)
    · obtain ⟨i, rfl⟩ := sur x hx
      obtain ⟨j, rfl⟩ := sur y hy
      rw [eF, eF]; exact (e2 k k1 kn i j).symm
    · obtain ⟨i, rfl⟩ := sur x hx
      rw [eF]; exact le i
  · rintro ⟨m, d, f, ⟨⟨hf, -, hd⟩, h⟩, i, rfl⟩
    have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
    refine ⟨Finset.univ.image f, ⟨nc, fun F hF le x hx => ?_⟩, mem i⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    have sm : StrictMono (F ∘ f) := fun i j l => hF.mono _ (mem i) _ (mem j) (hf l)
    exact congrFun (h (F ∘ f) ⟨sm, nc, hd ▸ diag_pure.2 ⟨fun i j => by rw [sm.le_iff_le, hf.le_iff_le],
      fun k k1 kn i j => (hF.rel _ (mem i) _ (mem j) k k1 kn).symm⟩⟩ fun i => le _ (mem i)) j

lemma core_pure_type (n : ℕ) : HasType (fun x y : Core n false => x < y) (canonicalCoreType n false) := by
  obtain ⟨e⟩ := canonicalCore_orderIso n false
  rw [core_pure]
  exact ⟨e.toRelIsoLT⟩

end Core

lemma isOneInf : IsOneInf (oneInf stdΩ) := by
  obtain ⟨σ, h1, h2⟩ := twoRows
  rwa [hasType_unique h1 (mat_type 2), RoadTwo.type_two_oneInf] at h2

lemma eq_oneInf {σ : Ord} (h : IsOneInf σ) : σ = oneInf stdΩ :=
  let ⟨ϑ, hϑ⟩ := h.1
  (h.2 ϑ hϑ).unique (isOneInf.2 ϑ hϑ)

theorem oneInfUnique : OneInfUnique := ⟨_, isOneInf, fun _ h => eq_oneInf h⟩

theorem coreIs : CoreIs := fun σ h => by
  rw [eq_oneInf h, core_eq]
  exact RoadCompensOne.core_one (hQ 1 true)

theorem leastUnbounded : LeastUnbounded := fun σ h => by
  rw [eq_oneInf h]
  convert RoadCompensOne.least_unbounded (hQ 1 true) using 1
  ext κ
  exact forall₂_congr fun y _ => le_canon le_rfl le_rfl κ y

theorem sameTypes : SameTypes := fun σ h => by
  have e := eq_oneInf h
  refine ⟨?_, ?_, ?_⟩
  · rw [coreIs σ h]; exact ⟨RelIso.refl _⟩
  · rw [e, ConeWilkenUpper.W_eq_O, ← LogicUnity.CrossRepo.Lineages.two_type]; exact core_pure_type 2
  · rw [e, ← RoadTwo.type_two_oneInf]; exact mat_type 2

theorem compensation : Compensation :=
  let ⟨⟨a⟩, ⟨b⟩, _⟩ := sameTypes _ isOneInf
  ⟨OrderIso.ofRelIsoLT (a.trans b.symm)⟩

/-- **All statements of `RoadCompensOnePlain`.** -/
theorem compensOne : Results := ⟨oneInfUnique, coreIs, leastUnbounded, sameTypes, compensation⟩

end LogicUnity.CompensOne

#print axioms LogicUnity.CompensOne.compensOne
