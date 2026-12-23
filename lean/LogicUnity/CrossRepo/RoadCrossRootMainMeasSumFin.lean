import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumRec

/-!
# Finitely many of the maps x ↦ x·ω^(ω^j) do not recover the shifts

`finite_not_enough`: for each N a map that keeps order, sums, the maps `imul j` for j < N, 1, every seed and the
closed points, and is not a shift. So condition (b) of `recover_plus` cannot be replaced by a finite part of it.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_dec norm_cons ltL ltL_cons ltL_nil_right ltL_nil_cons Nm nf nlt ren)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The exponent ω^k stays for k < N and goes to ω^(k+1) otherwise. -/
def skip (N k : ℕ) : ℕ := if k < N then k else k + 1

theorem skip_strict (N : ℕ) : StrictMono (skip N) := fun a b l => by
  unfold skip; split <;> split <;> omega

theorem norm_map (N : ℕ) : ∀ l : List ℕ, norm (l.map (skip N)) = (norm l).map (skip N)
  | [] => rfl
  | k :: l => by
    rw [List.map_cons, norm_cons, norm_cons, norm_map N l]
    generalize norm l = L
    cases L with
    | nil => simp [MainMeasCalc.put]
    | cons b L =>
      simp only [MainMeasCalc.put, List.map_cons, List.head?_cons, Option.getD_some, (skip_strict N).lt_iff_lt]
      split <;> rfl

theorem ltL_map (N : ℕ) : ∀ l l' : List ℕ, ltL (l.map (skip N)) (l'.map (skip N)) = ltL l l'
  | l, [] => by rw [List.map_nil, ltL_nil_right, ltL_nil_right]
  | [], b :: l' => by rw [List.map_nil, List.map_cons, ltL_nil_cons, ltL_nil_cons]
  | a :: l, b :: l' => by
    rw [Bool.eq_iff_iff, List.map_cons, List.map_cons, ltL_cons, ltL_cons, ltL_map N l l',
      (skip_strict N).lt_iff_lt, (skip_strict N).injective.eq_iff]

/-- The map of the terms. -/
def lift (N : ℕ) (t : Nm I) : Nm I := (t.1, t.2.map (skip N))

theorem lift_nlt (N : ℕ) (a b : Nm I) : nlt (lift N a) (lift N b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [lift, nlt, norm_map, ltL_map]

/-- A form of `tmap_mul` for one j. -/
theorem tmap_mul_at {J : Type v} [LinearOrder J] {τ : Nm I → Nm J} (hτ : ∀ a b, nlt (τ a) (τ b) = nlt a b) (j : ℕ)
    (happ : ∀ o l, τ (o, l ++ [j]) = ((τ (o, l)).1, (τ (o, l)).2 ++ [j])) (p : (plus r h).Iter I) :
    tmap r h τ (imul r h j p) = imul r h j (tmap r h τ p) := by
  obtain ⟨L, rfl⟩ := all_named r h p
  rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm]
  have d := ((nrm_iff _).mp (nrm_idem L)).2
  generalize nrm L = N at d ⊢
  cases N with
  | nil => rw [imul_nil, tmap_pt r h hτ, List.map_nil, imul_nil]
  | cons t N =>
    obtain ⟨o, l⟩ := t
    have d' : Down nlt (((o, l) :: N).map τ) := by
      refine List.pairwise_map.mpr (d.imp fun {a b} hab => ?_)
      rw [hτ]; exact hab
    rw [imul_head r h j o l N d, tmap_pt r h hτ, tmap_pt r h hτ, List.map_cons, List.map_nil, happ]
    rw [List.map_cons] at d' ⊢
    exact (imul_head r h j _ _ _ d').symm

/-- **Finitely many of the maps `imul j` are not enough**, even with the order and all seeds fixed. -/
theorem finite_not_enough (I : Type v) [LinearOrder I] (N : ℕ) : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    StrictMono g ∧ (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧
    (∀ j < N, ∀ p, g (imul r h j p) = imul r h j (g p)) ∧ g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    (∀ i, g ((plus r h).seed i) = (plus r h).seed i) ∧ (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (lift_nlt (I := I) N)
  refine ⟨tmap r h (lift N), tmap_strict r h (lift_nlt N), tmap_add r h (lift_nlt N), fun j hj => ?_, T _,
    fun i => ?_, fun p c => ?_, ?_⟩
  · refine tmap_mul_at r h (lift_nlt N) j fun o l => ?_
    simp [lift, skip, hj]
  · rw [← pt_seed, T]; rfl
  · rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · rw [T]; exact c
    · rw [T]; exact c
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [N])])
    rw [T, ext_name] at e
    have e := (pt_eq_iff r h _ _).mp e
    have e : [((none, norm [skip N N]) : Nm I)] = [(none, norm [N])] := e
    simp [MainMeasCalc.norm, MainMeasCalc.put, skip] at e

end LogicUnity.CrossRepo.MainMeasSum
