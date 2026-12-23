import LogicUnity.CrossRepo.PointerCoverCompare
import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible RawNodeProjection
open RawBLPWellFormed RawMacroLeaves
open LogicUnity.Lanes.AstraA2
open PointerCover.Stack

def choices (r : Row×ℕ) : List ℕ :=
  0::r.1.filter (fun p => decide (3≤p ∧ p<fromEnd r.1 2))

def words : Pat → List Word
  | [] => [[]]
  | r::R => (choices r).flatMap (fun p => (words R).map (p::·))

def shadows (P : Pat) : List Word := words (P.drop 2)

private theorem words_length {R : Pat} {w : Word} (M : w∈words R) : w.length=R.length := by
  induction R generalizing w with
  | nil => simpa [words] using M
  | cons r R IH =>
    obtain ⟨p,_,Q⟩ := List.mem_flatMap.mp M
    obtain ⟨v,V,rfl⟩ := List.mem_map.mp Q
    simp [IH V]

private theorem words_entry {R : Pat} {w : Word} (M : w∈words R)
    {j : ℕ} (J : j<w.length) :
    w[j]∈choices (R[j]'(by rw [←words_length M];exact J)) := by
  induction R generalizing w j with
  | nil => have E := words_length M; rw [E] at J; simp at J
  | cons r R IH =>
    obtain ⟨p,P,Q⟩ := List.mem_flatMap.mp M
    obtain ⟨v,V,rfl⟩ := List.mem_map.mp Q
    cases j with
    | zero => exact P
    | succ j =>
      exact IH V (by simpa using J)

theorem shadows_allowed {P : Pat} (V : Valid P) {w : Word} (M : w∈shadows P) : Allowed w := by
  intro j J
  have H := words_entry M J
  have L : 2+j<P.length := by
    have B := words_length M
    change w.length=(P.drop 2).length at B
    simp only [List.length_drop] at B
    omega
  rw [List.getElem_drop] at H
  have T := (V.rows (2+j) L).own
  simp only [choices,List.mem_cons,List.mem_filter,decide_eq_true_eq] at H
  rcases H with H|⟨_,A,B⟩
  · exact .inl H
  · exact .inr ⟨A,by rw [T] at B;omega⟩

/-- All attachments to the source's named old points are allowed,
rather than using only the particular shadowAddress selector. -/
def source : Pat := base++
  [([0,1,3,4],1),([0,3,4,5],1),([0,3,5,6],1),([0,5,6,7],1),([0,3,4,6,7,8],2)]

def target : Pat := source.dropLast++[([4,6,7,8],1),([4,6,8,9],1)]
def witness : Word := [0,3,3,5,6,6]

theorem source_valid : Valid source := valid_iff_syntax.mpr (by decide)
theorem source_stable : Stable source := stable_of_local (by decide)
theorem source_width : ∀ r∈source,r.1.length≤6 := by decide
theorem dry_move : case source=.M ∧ copied source=some target ∧ M source=some target := by decide
theorem witness_mem : witness∈shadows target := by decide
theorem target_valid : Valid target := M_valid source_valid dry_move.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem all_named_shadows_lower : ∀ w∈shadows source,below w witness=true := by decide

/-- The finite maximum over all pure projections that choose any
named earlier positive pointer (or a root) fails as an upper invariant,
already on one stable width-six dry copy. The child has a selected
pure rank strictly greater than *every* selected pure source rank. -/
theorem max_shadow_obstruction :
    ∃ b : Ordinal.{0}, HasRankRaw (encode witness) b ∧
      (∀ w∈shadows source, ∀ a, HasRankRaw (encode w) a → a<b) := by
  have W := shadows_allowed target_valid witness_mem
  obtain ⟨b,B⟩ := pure_ranked _ (encode_valid_iff.mpr W) (encode_pure W)
  exact ⟨b,B,fun w M a A=>(below_iff (shadows_allowed source_valid M) W A B).mp
    (all_named_shadows_lower w M)⟩

#print axioms all_named_shadows_lower
#print axioms max_shadow_obstruction
end LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow
