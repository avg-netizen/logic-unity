import LogicUnity.CrossRepo.Wilken2021BaseAdd

/-!
# Wilken 2021, §2.3: base transformation commutes with τ-localization (Lemma 2.44)

Clean-room, ordinal-only.  `BT Ω Ω'` is `π_{σ,τ}` (`τ = Ω 0`, `σ = Ω' 0`).

* `BT.Omega0` — `π(τ) = σ` (`τ = ϑτ(0) ↦ ϑσ(0) = σ`).
* `BT.isTheta0`, `BT.arg0_comm` — `π` maps `ϑτ`-terms to `ϑσ`-terms and their arguments to arguments.
* `BT.locNext_comm` — `π(locNext α γ) = locNext (π α) (π γ)` (one step of Definition 2.32).
* `BT.loc_comm`, `BT.locLen_comm`, `baseT_loc` — **Lemma 2.44**, localization part: for `α ∈ Tτ[σ] ∩ [τ, Ω₁)
  ∩ P`, the σ-localization of `π(α)` is the `π`-image of the τ-localization of `α`, with the same
  length.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

section Base

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
include L L'

/-- `π(τ) = σ`. -/
theorem BT.Omega0 : BT Ω Ω' 1 (Ω 0) (Ω' 0) := by
  have hd : (0 : Ordinal.{0}) < thetaLimSup Ω (0 + 1) :=
    Omega_lt_thetaLimSup L 0 |>.trans_le' (L.pos 1).le
  have h := BT.theta (k := 0) hd (BT.zero L L')
  rwa [thetaLim_zero L, thetaLim_zero L'] at h

theorem BT.isTheta0 {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') (hα : IsTheta0 Ω α) :
    IsTheta0 Ω' α' := by
  have hf := h.facts L L'
  exact ⟨hf.2.1, hf.2.2.2.2.2.1 hα.2.1, h.ge_Omega0 L L' hα.2.2.1, (hf.2.2.1 1).1 hα.2.2.2⟩

/-- `π` maps the argument of a `ϑτ`-term to the argument of its image. -/
theorem BT.arg0_comm {n : ℕ} {β β' : Ordinal.{0}} (h : BT Ω Ω' n β β') (hβ : IsTheta0 Ω β) :
    ∃ m, BT Ω Ω' m (arg0 Ω β) (arg0 Ω' β') := by
  obtain ⟨hd, -, he⟩ := hβ.spec L
  rw [← he] at h
  obtain ⟨m, ξ', hξ, e⟩ := h.inv_theta L hd
  refine ⟨m, ?_⟩
  rw [e, arg0_thetaLim L' (hξ.dom L L' hd)]
  exact hξ

/-- One localization step commutes with `π`. -/
theorem BT.locNext_comm {n m : ℕ} {α α' γ γ' : Ordinal.{0}} (hα : BT Ω Ω' n α α')
    (hαT : IsTheta0 Ω α) (hγ : BT Ω Ω' m γ γ') (hγα : γ < α) :
    ∃ k, BT Ω Ω' k (locNext Ω α γ) (locNext Ω' α' γ') := by
  have hα'T := hα.isTheta0 L L' hαT
  have hγα' : γ' < α' := (hγ.lt_iff L L' hα).1 hγα
  have s := locNext_spec L hαT hγα
  have s' := locNext_spec L' hα'T hγα'
  obtain ⟨i, -, ν', hν, hν'⟩ := hα.sub_fwd L L' s.1
  refine ⟨i, ?_⟩
  have hγν' : γ' < ν' := (hγ.lt_iff L L' hν).1 s.2.1
  have hνT := IsTheta0.of_PSet L hαT.1 s.1
  have hν'T := IsTheta0.of_PSet L' hα'T.1 hν'
  obtain ⟨ma, harg⟩ := hν.arg0_comm L L' hνT
  have hmax : ∀ β' ∈ PSet Ω' 0 0 α', γ' < β' → arg0 Ω' β' ≤ arg0 Ω' ν' := by
    intro β' hβ' hγβ'
    obtain ⟨j, -, β, hβ, hβP⟩ := hα.sub_bwd L L' hβ'
    have hγβ : γ < β := (hγ.lt_iff L L' hβ).2 hγβ'
    obtain ⟨mb, hargb⟩ := hβ.arg0_comm L L' (IsTheta0.of_PSet L hαT.1 hβP)
    exact (hargb.le_iff L L' harg).1 (s.2.2 β hβP hγβ)
  have h1 := s'.2.2 ν' hν' hγν'
  have h2 := hmax _ s'.1 s'.2.1
  have e := eq_of_arg0_eq L' hν'T (IsTheta0.of_PSet L' hα'T.1 s'.1) (le_antisymm h1 h2)
  rw [← e]; exact hν

/-- **Lemma 2.44**, localization: `π(αᵢ) = α'ᵢ` for every index `i`. -/
theorem BT.loc_comm {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    ∀ i, ∃ k, BT Ω Ω' k (loc Ω α i) (loc Ω' α' i) := by
  intro i
  induction i with
  | zero => rw [loc_zero, loc_zero]; exact ⟨1, BT.Omega0 L L'⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases h : loc Ω α i < α
    · have h' : loc Ω' α' i < α' := (hk.lt_iff L L' hα).1 h
      rw [loc_succ_of_lt h, loc_succ_of_lt h']
      exact hα.locNext_comm L L' hαT hk h
    · have h' : ¬ loc Ω' α' i < α' := fun h' => h ((hk.lt_iff L L' hα).2 h')
      rw [loc_succ_of_not_lt h, loc_succ_of_not_lt h']
      exact ⟨k, hk⟩

/-- **Lemma 2.44**, localization: the localizations of `α` and `π(α)` have the same length. -/
theorem BT.locLen_comm {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    locLen Ω' α' = locLen Ω α := by
  unfold locLen
  congr 1
  ext i
  obtain ⟨k, hk⟩ := hα.loc_comm L L' hαT i
  exact (hk.eq_iff L L' hα).symm

theorem baseT_loc {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α)
    (i : ℕ) : baseT Ω Ω' (loc Ω α i) = loc Ω' (baseT Ω Ω' α) i := by
  obtain ⟨k, hk⟩ := hα.loc_comm L L' hαT i
  rw [baseT_eq L L' hk, baseT_eq L L' hα]

theorem baseT_locLen {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    locLen Ω' (baseT Ω Ω' α) = locLen Ω α := by
  rw [baseT_eq L L' hα]; exact hα.locLen_comm L L' hαT

end Base

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.BT.Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.arg0_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.locNext_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.loc_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.locLen_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_loc
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_locLen
