import LogicUnity.CrossRepo.MatrixTapeValue
import LogicUnity.CrossRepo.RoadMatrixCovers

/-! Ranks of the tapes of matrices, and the end of all expansions of matrices.
`rankWitness K` is the tape of the matrix with the columns `∅, 0^K, 1^K, 2^K`. All standard matrices have only finite
paths of expansions if and only if each of these tapes has a rank. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers Relation
open LogicUnity.TrackA.Raw hiding sh
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawMacroLeaves

/-- If every valid tape has a rank, no good matrix has an infinite path of expansions. -/
theorem expansionsEnd_of_ranked (all : ∀ T, Valid T → Ranked T) : ExpansionsEnd :=
  expansionsEnd_of_callsEnd (callsEnd_of_ranked all)

/-! ### From calls on the matrix back to ranks -/

theorem Reads.two_le {h : ℕ} {p : Pat} {P : Mat} (r : Reads h p P) : 2 ≤ p.length := by
  rcases r with ⟨V, _, rfl, _⟩ | ⟨W, L, w, _, _, _, _, _, rfl, _⟩ | ⟨W, L, _, _, rfl, _⟩ <;> rw [tape_length] <;> omega

theorem ranked_of_reads {h : ℕ} {P : Mat} (a : Acc Call P) : ∀ {p : Pat}, Reads h p P → Ranked p := by
  induction a with
  | intro P _ ih =>
    intro p
    induction hn : p.length using Nat.strong_induction_on generalizing p with
    | _ n jh =>
      intro r
      cases r.look with
      | nil tag => exact ⟨0, .zero tag⟩
      | del tag s =>
        have pl : p.dropLast.length < n := by
          have := r.two_le
          rw [List.length_dropLast]; omega
        obtain ⟨a, ha⟩ := jh _ pl rfl s
        exact ⟨a, .del tag ha⟩
      | zero tag s =>
        obtain ⟨a, ha⟩ := ih _ (.zero _) s
        exact ⟨a + 1, .succ tag ha⟩
      | one tag s =>
        choose q e s using s
        choose f hf using fun m => ih _ (.one _ _ m) (s (m + 1))
        exact ⟨_, .lim f (fun m => q (m + 1)) tag (fun m => e (m + 1)) hf⟩
      | high tag l2 ctl s =>
        obtain ⟨q, e, s⟩ := s
        obtain ⟨a, ha⟩ := ih _ (.high _ _ _ l2 ctl) s
        exact ⟨a, .trans tag e ha⟩

/-- The tape of a matrix has a rank exactly if no infinite path of calls begins at the matrix. -/
theorem ranked_iff_calls {P : Mat} (left : Leftward P) : Ranked (tape (lay (height P) P)) ↔ Acc Call P :=
  ⟨acc_call_of_ranked left, fun a => ranked_of_reads a (reads_matrix left)⟩

theorem acc_call_of_expands {P : Mat} (a : Acc Expands P) : Acc Call P :=
  Subrelation.accessible (fun h => Call.expands h) a

/-! ### The explicit family -/

/-- The matrix with the columns `∅, 0^K, 1^K, 2^K`. -/
def four (K : ℕ) : Mat := [[], List.replicate K 0, List.replicate K 1, List.replicate K 2]

/-- Its tape, with `K + 1` rows for each column. -/
def rankWitness (K : ℕ) : Pat := tape (lay K (four K))

theorem four_expands {K : ℕ} : four K = expand (seed (K + 1)) 3 := by
  have e : seed (K + 1) = [[]] ++ [List.replicate K 0 ++ [0]] := by simp [seed, List.replicate_succ']
  rw [e, expand_append (c := 0) (by simp)]
  simp [four, expandAt, copyBlock, List.range_succ, sh]

theorem four_standard (K : ℕ) : Standard (four K) :=
  ⟨K + 1, .single ⟨by simp [seed], 3, four_expands⟩⟩

theorem four_good (K : ℕ) : Good (four K) := good_standard (four_standard K)

theorem ok_four {K : ℕ} (hK : 1 ≤ K) : Ok K (lay K (four K)) :=
  ok_lay hK (by simp [four]) (four_good K).left

theorem rankWitness_valid {K : ℕ} (hK : 1 ≤ K) : Valid (rankWitness K) := valid_tape (ok_four hK)

theorem rankWitness_length (K : ℕ) : (rankWitness K).length = 4 * K + 6 := by
  simp [rankWitness, lay, four]; ring

theorem rankWitness_iff {K : ℕ} (hK : 1 ≤ K) : Ranked (rankWitness K) ↔ Acc Call (four K) := by
  refine ⟨fun r => ?_, fun a => ranked_of_reads a (Or.inl ⟨_, ok_four hK, rfl, cols_lay _ _⟩)⟩
  have := acc_call ((ranked_iff_acc (rankWitness_valid hK)).mp r) (ok_four hK) rfl
  rwa [cols_lay] at this

/-- The seed, a zero column, and the new bottom row: covered by the four columns. -/
theorem cover_four (K : ℕ) : Cover id (sigma (seed K ++ [[]])) (four (K + 1)) := by
  have e : sigma (seed K ++ [[]]) = [[], [0], 1 :: List.replicate K 1, [2]] := by simp [sigma, lift, seed]
  rw [e]
  refine ⟨fun _ _ h _ => h, by simp [four], by simp [four], fun k j p h => .single ?_⟩
  match j with
  | 0 => simp [par] at h
  | 1 =>
    cases k with
    | zero => simp [par] at h; rw [← h]; simp [par, four, List.replicate_succ]
    | succ k => simp [par] at h
  | 2 =>
    cases k with
    | zero => simp [par] at h; rw [← h]; simp [par, four, List.replicate_succ]
    | succ k => simp [par, List.getElem?_replicate] at h; simp [par, four, List.getElem?_replicate]; omega
  | 3 =>
    cases k with
    | zero => simp [par] at h; rw [← h]; simp [par, four, List.replicate_succ]
    | succ k => simp [par] at h
  | j + 4 => simp [par] at h

/-- **All standard matrices have only finite paths of expansions exactly if each tape of the family has a rank.** -/
theorem standard_end_iff_ranked :
    (∀ P, Standard P → Acc Expands P) ↔ ∀ K, 1 ≤ K → Ranked (rankWitness K) := by
  constructor
  · intro h K hK
    exact (rankWitness_iff hK).mpr (acc_call_of_expands (h _ (four_standard K)))
  · rintro h P ⟨K, hP⟩
    have a := (rankWitness_iff (K := K + 1) (by omega)).mp (h _ (by omega))
    have s := expands_acc a.transGen (four_good _) (seed K) id (good_seed K) (cover_four K)
    clear a
    induction hP with
    | refl => exact s
    | tail _ e ih => exact ih.inv e

end LogicUnity.CrossRepo.MatrixTape

#print axioms LogicUnity.CrossRepo.MatrixTape.expansionsEnd_of_ranked
#print axioms LogicUnity.CrossRepo.MatrixTape.standard_end_iff_ranked
