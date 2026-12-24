import LogicUnity.CrossRepo.RoadMixedDsePts
import LogicUnity.CrossRepo.RoadMixedDseClo
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainBench.Dse
open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open LogicUnity.TrackA.Raw RawBLPWellFormed RealizeTapeRecognition
open AppDyadicCritical (dyadic dyadic_eval shiftWord shiftWord_eval)

/-- Some word has critical name c and moves each pair of l; names below 8. -/
def mov (c : ℕ) (l : List (ℕ × ℕ)) : Bool := maps.any fun m => m.getD 0 9 == c && l.all fun p => m.getD (p.1 + 1) 9 == p.2

theorem mov_iff {c : ℕ} {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, p.1 < 8) :
    mov c l = true ↔ ∃ w : LTerm, sigN 8 w = c ∧ ∀ p ∈ l, actN 8 w p.1 = p.2 := by
  simp only [mov, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨m, hm, a, b⟩
    obtain ⟨v, hv, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp maps_ok.2 m hm)
    have e := beq_iff_eq.mp e
    have ev : evalL 8 (shiftWord v) = v + 1 := by
      rw [shiftWord_eval, positiveResidue_identity (Nat.succ_pos v) (by have := List.mem_range.mp hv; omega)]
    refine ⟨shiftWord v, by rw [← data_sig, ev, e]; exact a, fun p hp => ?_⟩
    rw [← data_act _ (h p hp), ev, e]; exact b p hp
  · rintro ⟨w, a, b⟩
    obtain ⟨q, l'⟩ := evalL_range 8 w
    have m := List.all_eq_true.mp maps_ok.1 (evalL 8 w - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel q] at m
    exact ⟨_, by simpa using m, by rw [data_sig]; exact a, fun p hp => by rw [data_act w (h p hp)]; exact b p hp⟩

/-- The two sets of `two_copies` have the same diagram, but not the same movements: on 0,2,3,5,6,7 one word has the first point as
critical name, sends the first point to the second and the third to the fourth; on 1,2,3,4,6,7 no word does. -/
theorem differ : SameRows [0, 2, 3, 5, 6, 7] [1, 2, 3, 4, 6, 7] ∧
    (∃ w : LTerm, sigN 8 w = 0 ∧ actN 8 w 0 = 2 ∧ actN 8 w 3 = 5) ∧ ¬ ∃ w : LTerm, sigN 8 w = 1 ∧ actN 8 w 1 = 2 ∧ actN 8 w 3 = 4 := by
  have y : mov 0 [(0, 2), (3, 5)] = true := by decide +kernel
  have n : mov 1 [(1, 2), (3, 4)] = false := by decide +kernel
  refine ⟨two_copies, ?_, ?_⟩
  · obtain ⟨w, a, b⟩ := (mov_iff (by simp)).mp y
    exact ⟨w, a, b (0, 2) (by simp), b (3, 5) (by simp)⟩
  · rintro ⟨w, a, b, c⟩
    have q := (mov_iff (c := 1) (l := [(1, 2), (3, 4)]) (by simp)).mpr ⟨w, a, fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact b
      · exact c⟩
    rw [n] at q; exact Bool.noConfusion q

/-- Steps that are not allowed are not seen either: 0,1,2,3 and 0,2,4,5 have the same diagram, and only the second has a word with x₀ → x₂, x₁ → x₃. -/
theorem other_step : SameRows [0, 1, 2, 3] [0, 2, 4, 5] ∧ (witness [0, 1, 2, 3] 2).isSome ≠ (witness [0, 2, 4, 5] 2).isSome := by
  constructor
  · have h : ∀ r ∈ asks 4, tests [0, 1, 2, 3] r = tests [0, 2, 4, 5] r := by decide +kernel
    exact ⟨rfl, fun s l a => (holds_tst (xs := [0, 1, 2, 3]) (by decide) s a.2.1 l).trans
      ((h _ (asks_mem a)).trans (holds_tst (xs := [0, 2, 4, 5]) (by decide) s a.2.1 l).symm)⟩
  · rw [row8 (by decide), row8 (by decide)]; decide +kernel

theorem four (d : ℕ) (hd : d < 8) (h4 : 4 ≤ d) : Clo [0, 1, 2, d] := by
  refine ⟨by simp; omega, by simp, fun r m => ?_, fun i a b => absurd b (by simp; omega)⟩
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> (unfold test; rw [row8 (by intro i hi; simp [RealizeTapeRecognition.read] at hi; omega)]; interval_cases d <;> decide +kernel)

/-- Closed sets are not closed under union (nor, by length, under intersection). -/
theorem union_no : Clo [0, 1, 2, 4] ∧ Clo [0, 1, 2, 5] ∧ ¬ Clo [0, 1, 2, 4, 5] := by
  refine ⟨four 4 (by omega) le_rfl, four 5 (by omega) (by omega), fun h => ?_⟩
  obtain ⟨r, hr, t⟩ := h.2.2.2 3 le_rfl (by simp)
  have q := asks_mem (asked_of hr (show 3 + 1 < 5 by omega))
  have k : ((asks 5).all fun r => !(decide (fromEnd r.1 2 = 3) && decide (fromEnd r.1 1 = 4)) || !tests [0, 1, 2, 4, 5] r) = true := by decide +kernel
  have s := List.all_eq_true.mp k _ q
  have b : tests [0, 1, 2, 4, 5] r = true := by
    rw [← holds_tst (xs := [0, 1, 2, 4, 5]) (by decide) r.1 (asked_of hr (show 3 + 1 < 5 by omega)).2.1 r.2]; exact t
  simp [hr.own, hr.next, b] at s

/-- `Types` fails as a statement about the level, for every K. -/
theorem no_types (K : Pat → Prop) (E : (ℕ → ℕ) → Prop) : ¬ (charts K E).Types := fun h => by
  obtain ⟨P, e, c, -⟩ := h () 1 (fun i : Fin 1 => (i : ℕ)) one_pos (fun a b l => l)
  exact charts_types_no K E P e c

#print axioms differ
#print axioms other_step
#print axioms union_no
#print axioms no_types
#check @valid_not_least
#print Level.Few
#print Level.copyFam
