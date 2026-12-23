import LogicUnity.CrossRepo.DotCrossRootJunkStateEffect
import LogicUnity.CrossRepo.DotCrossRootJunkColorRank
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkState
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open _root_.LogicUnity.CrossRepo.DotCrossRootJunkWord hiding blocks openAt
open scoped Ordinal
abbrev W := List ℕ
local notation "WB" => _root_.LogicUnity.CrossRepo.DotCrossRootJunkWord.blocks
local notation "WO" => _root_.LogicUnity.CrossRepo.DotCrossRootJunkWord.openAt

theorem blocks_eq (a : ℕ) (B : W) (k : ℕ) : blocks a B k=WB a B k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks,ih];rfl

theorem openAt_eq (w : W) (p m : ℕ) : openAt w p m=WO w p m := by
  unfold openAt
  rw [blocks_eq]
  rfl

theorem allowed_read {w : W} (A : Allowed w) (i : ℕ) (H : i<w.length) : readAt w i < i+3 := by
  rw [readAt,List.getElem?_eq_getElem H]
  change w[i] < i+3
  rcases A i H with Z|J|Q <;> omega

/-- Exact denotational semantics of every legal colored word.
The evaluator is a finite traversal at increasing finite types;
its ordinal operations are +1, composition and countable sup of iterates.
There is no recursive invocation of a raw tape expander. -/
theorem rank_value {w : W} {a : O} (R : RankW w a) : Allowed w→value 0 w 0=a := by
  induction R with
  | empty => exact fun _=>rfl
  | @junk w a R IH => intro A;rw [value_junk,IH (allowed_prefix A)]
  | @root w a R IH => intro A;rw [value_root,IH (allowed_prefix A)]
  | @lim w p P Q f R IH =>
    intro A
    rw [value_limit w p P Q (allowed_read (allowed_prefix A))]
    congr 1;funext m
    rw [openAt_eq]
    exact IH m (move_valid A (by rw [step_snoc,if_neg (by omega)]))

theorem actual_rank_value {w : W} (A : Allowed w) : HasRankRaw (tape w) (value 0 w 0) := by
  obtain ⟨a,R⟩:=rank_exists w A
  exact (rank_value R A).symm ▸ rank_sound R A

theorem actual_rank_iff {w : W} (A : Allowed w) (a : O) : HasRankRaw (tape w) a↔a=value 0 w 0 := by
  constructor
  · intro R;exact hasRankRaw_unique R (actual_rank_value A)
  · rintro rfl;exact actual_rank_value A

/-- The finite state-code evaluator covers every valid M-free raw cone,
including arbitrary-width deletion rows, without a deletion-free hypothesis. -/
noncomputable def rawValue (P : Pat) : O := value 0 (colorWord P) 0

theorem raw_exact {P : Pat} (V : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) (C : Clear P) :
    HasRankRaw P (rawValue P) :=
  (color_rank_iff V C _).mpr ((rank_iff (colorWord_allowed V)).mp (actual_rank_value (colorWord_allowed V)))

#print axioms rank_value
#print axioms actual_rank_iff
#print axioms raw_exact
end LogicUnity.CrossRepo.DotCrossRootJunkState
