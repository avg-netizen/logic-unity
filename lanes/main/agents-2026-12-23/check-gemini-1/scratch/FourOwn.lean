import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RawShortRanked
import LogicUnity.CrossRepo.RoadCrossRootBasesTameFive
/-! Own derivation, without the module of Gemini. -/
namespace CheckFour
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawShortRanked
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot

/-- All rows before the last have at most four entries. -/
def Low (P : Pat) : Prop := ∀ r ∈ P.dropLast, r.1.length ≤ 4
instance (P) : Decidable (Low P) := by unfold Low; infer_instance

/-- The target follows from the module of 12 December in one step. -/
theorem fourRanked_old : Open.FourRanked := fun P m v =>
  short_prefix_ranked P v ((by decide : ∀ P ∈ Count.out4, Low P) P m)

/-- A tape whose rows all have at most four entries is no successor and no limit. -/
theorem case_low {P : Pat} (h : ∀ r ∈ P, r.1.length ≤ 4) : Raw.case P ≠ .successor ∧ Raw.case P ≠ .limit := by
  unfold Raw.case Raw.kind
  rcases e : P.getLast? with _ | ⟨s,l⟩
  · constructor <;> split_ifs <;> simp
  · have b : s.length ≤ 4 := h _ (List.mem_of_getLast? e)
    have n6 : ¬ (s.take 3 = [0,1,2] ∧ s.length = 6 ∧ l = 3) := by omega
    have n5 : ¬ (s.take 3 = [0,1,2] ∧ s.length = 5) := by omega
    simp only [if_neg n6,if_neg n5]
    constructor <;> split_ifs <;> simp

/-- Its rank is 0. -/
theorem zero_low {P : Pat} {a : Ordinal.{0}} (r : HasRankRaw P a) : Valid P → (∀ s ∈ P, s.1.length ≤ 4) → a = 0 := by
  induction r with
  | zero _ => intros; rfl
  | del c _ ih => exact fun v h => ih (raw_call_valid v (show rawStep _ 0 = some _ by simp [rawStep,c])) fun s m => h s (List.mem_of_mem_dropLast m)
  | succ c _ _ => exact fun _ h => absurd c (case_low h).1
  | lim _ _ c _ _ _ => exact fun _ h => absurd c (case_low h).2
  | @trans p q _ c e _ ih =>
    intro v h
    have st : rawStep p 0 = some q := by simp only [rawStep,c]; exact e
    exact ih (raw_call_valid v st) (call_rows v (fun s m => h s (List.mem_of_mem_dropLast m)) st)

/-- **The rank of a tape that is short before its last row**: 1 in the successor case, otherwise 0. -/
theorem rank_low {P : Pat} (v : Valid P) (h : Low P) : HasRankRaw P (if Raw.case P = .successor then 1 else 0) := by
  obtain ⟨a,r⟩ := short_prefix_ranked P v h
  have z : ∀ {Q m b}, rawStep P m = some Q → HasRankRaw Q b → b = 0 := fun st s =>
    zero_low s (raw_call_valid v st) (call_rows v h st)
  suffices a = if Raw.case P = .successor then 1 else 0 from this ▸ r
  cases r with
  | zero c => simp [c]
  | del c s => simp [c, z (m := 0) (by simp [rawStep,c]) s]
  | succ c s => simp [c, z (m := 0) (by simp [rawStep,c]) s]
  | trans c e s => simp [c, z (m := 0) (by simp only [rawStep,c]; exact e) s]
  | lim f q c e s =>
    have : f = fun _ => 0 := funext fun m => z (m := m) (by simp only [rawStep,c]; exact e m) (s m)
    simp [c,this]

theorem out4_zero {P : Pat} (m : P ∈ Count.out4) : HasRankRaw P 0 := by
  have := rank_low (Count.four_out m).1 ((by decide : ∀ P ∈ Count.out4, Low P) P m)
  rwa [if_neg ((by decide : ∀ P ∈ Count.out4, Raw.case P ≠ .successor) P m)] at this

abbrev hF : Pat := base++[([0,1,2,3,4],2),([0,1,3,4,5],2)]
/-- The bound 4 cannot be 5: a valid tape with four rows, all of length at most 5, and rank 4. -/
theorem five_fails : Valid hF ∧ (∀ r ∈ hF, r.1.length ≤ 5) ∧ HasRankRaw hF ((4 : ℕ) : Ordinal.{0}) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),by decide,Unst.runRk_sound 40 (by decide +kernel)⟩
#print axioms fourRanked_old
#print axioms rank_low
#print axioms out4_zero
#print axioms five_fails

end CheckFour
