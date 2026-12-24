import LogicUnity.Lanes.AstraA7.OrbitScope
import LogicUnity.Lanes.AstraA8.Color
import LogicUnity.CrossRepo.RoadCrossRootLeastFourTri
import LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
/-!
# Tapes with five rows, all of length at most five: some that have a rank

`S` is the tape (0,1,2)(0,1,2,3)(0,1,2,3,4). A computation (`lanes/main/agents-2026-12-23/width-five-small`) left 85 tapes with five rows, width at most 5 and a row
(0,1,2,x,y) without a value of the rank. Here, without hypotheses:

* `seat_one`, `seat_one'`: two of them have rank 1.
* `kept_ranked`, `node_ranked`, `ribbon_ranked`, `ribbon_ranked'`, `paint_ranked`: five of them have a rank; no value is given.
* `same_…`, `next_…`, `twin_rank`: some tapes have equal ranks, or ranks that differ by 1 (the tape of `twin_rank` is not one of the 85).
* `above_two`, `above_all`: if S(2,3,4,5)(0,1,4,5,6) has a rank, it is at least that of `Stages.startTape 2`; if S(2,3,4,5)(2,3,4,5,6) has one, it is at least that of every
  `Stages.startTape k`. Both have one: `unit_ranked` in `RoadRankThreeLeft`, `above_ranked` in `RoadRankTopEntries`, later.

This is no statement on all tapes of width 5.
-/
namespace LogicUnity.CrossRepo.RoadRank.FiveRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawCallOrder (rawStep StepR)
open LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.CrossRepo.RawUnderExact (ranked_iff_child)
open LogicUnity.CrossRepo.RawTransientClosure (node_step)
open LogicUnity.CrossRepo.RawStablePrefixAccess (complete_prefix_reached)
open LogicUnity.CrossRepo.RawLiteralReach (Reaches)
open LogicUnity.CrossRepo.RawRankCutCertificates (rank_below_reaches)
open LogicUnity.CrossRepo.GeminiRankWidthFiveCompression (startRank startRank_spec startRank_mono)
open LogicUnity.CrossRepo.RoadCrossRoot.LeastFour (Tri)
open LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

variable {P Q : Pat} {α : Ordinal.{0}}

/-- (0,1,2)(0,1,2,3)(0,1,2,3,4). -/
def S : Pat := base ++ [([0,1,2,3,4],2)]

/-! ## Calls and ranks -/

/-- One call by rule 5 keeps the rank. -/
theorem call_iff (c : Raw.case P = .M) (h : M P = some Q) : HasRankRaw P α ↔ HasRankRaw Q α := by
  refine ⟨fun r => ?_, .trans c h⟩
  cases r with
  | zero e => rw [c] at e; cases e
  | del e _ => rw [c] at e; cases e
  | succ e _ => rw [c] at e; cases e
  | lim _ _ e _ _ => rw [c] at e; cases e
  | trans _ e r => rw [h] at e; cases e; exact r

/-! ## Rank 1 -/

private theorem seat_next : HasRankRaw (S ++ [([0,1,4,5],1),([0,1,5,6],1)]) 1 := by
  refine Tri.rank_one (valid_iff_syntax.mpr (by decide)) ?_ (by decide)
  intro k r g
  have l : k < 5 := (List.getElem?_eq_some_iff.mp g).1
  interval_cases k <;> obtain rfl := Option.some.inj g
  · exact .inl (by decide)
  · exact .inl (by decide)
  · refine .inr ⟨0,1,rfl,by decide,by decide,rfl,rfl,rfl,?_⟩
    intro j q lt e
    have l : j < 5 := (List.getElem?_eq_some_iff.mp e).1
    interval_cases j <;> obtain rfl := Option.some.inj e <;> decide
  · exact .inl (by decide)
  · exact .inl (by decide)

/-- S(0,1,4,5)(2,4,5,6) has rank 1. -/
theorem seat_one : HasRankRaw (S ++ [([0,1,4,5],1),([2,4,5,6],1)]) 1 := .trans (by decide) (by decide) seat_next

/-- S(0,1,4,5)(3,4,5,6) has rank 1. -/
theorem seat_one' : HasRankRaw (S ++ [([0,1,4,5],1),([3,4,5,6],1)]) 1 := .trans (by decide) (by decide) seat_next

/-! ## Tapes with a rank, by derivations of `Script` -/

open Orbit in
/-- S(0,1,2,4,5)(2,3,5,6) has a rank. -/
theorem kept_ranked : Ranked (S ++ [([0,1,2,4,5],2),([2,3,5,6],1)]) := by
  have cap : ∀ j, Script (.layer [3] j) ([rowNode .start 3 j] ++ [capRow .start 3 j (j+1)]) := fun j => .cap .node
  have d := Script.extend .seed (.nest (i := 3) .root (.seq (i := 4) .root (.seq (i := 5) (cap 5) (cap 7))))
  exact (ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr
    (script_ranked d (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)))

open Orbit in
/-- S(0,1,3,4,5)(4,5,6) has a rank. -/
theorem node_ranked : Ranked (S ++ [([0,1,3,4,5],2),([4,5,6],1)]) := by
  have cap : ∀ j, Script (.layer [3] j) ([rowNode .start 3 j] ++ [capRow .start 3 j (j+1)]) := fun j => .cap .node
  have d := Script.extend .seed (.nest (i := 3) .root (.seq (i := 4) (cap 4) (cap 6)))
  exact (ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr
    (script_ranked d (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)))

/-- The tape after two calls of the next two. -/
def ribbonTape : Pat := S ++ [([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3),([0,1,2,4,6,7],3),([0,1,2,3,4,6,7,8],4),([4,6,7,8,9],2)]

open Orbit in
theorem ribbonTape_ranked : Ranked ribbonTape := by
  have cap : ∀ j, Script (.layer [3] j) ([rowNode .start 3 j] ++ [capRow .start 3 j (j+1)]) := fun j => .cap .node
  have d := Script.extend .seed (.nest (i := 3) .root (.ribbon (i := 3) (j := 4) (k := 6) (m := 0) (by decide) (cap 4) rfl))
  exact script_ranked d (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

private def ribbonMid : Pat := S ++ [([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3),([0,1,2,4,6,7],3),([0,1,2,3,4,6,7,8],4),([0,1,2,3,4,6,7,8,9],4)]

private theorem mid_ranked : Ranked ribbonMid :=
  (ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr ribbonTape_ranked

/-- S(0,1,3,4,5)(3,4,5,6) has a rank. -/
theorem ribbon_ranked : Ranked (S ++ [([0,1,3,4,5],2),([3,4,5,6],1)]) :=
  (ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr mid_ranked

/-- S(0,1,3,4,5)(2,3,4,5,6) has a rank. -/
theorem ribbon_ranked' : Ranked (S ++ [([0,1,3,4,5],2),([2,3,4,5,6],2)]) :=
  (ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr mid_ranked

/-! ## A tape with a rank, by a colouring -/

private theorem paint_next : Ranked (S ++ [([3,4,5],1),([4,5,6],1),([4,5,6,7],1),([6,7,8],1)]) := by
  refine LogicUnity.Lanes.AstraA8.colored_ranked ⟨valid_iff_syntax.mpr (by decide),?_,fun _ => true,?_⟩
  · intro r m
    simp only [S,base,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro h
    · exact absurd h (by decide)
    · exact .inr (.inr (absurd h (by decide)))
    · exact .inl ⟨3,4,rfl⟩
    all_goals exact .inr (.inr ⟨by decide,by decide⟩)
  · intro r m
    simp only [S,base,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨rfl,?_⟩ <;> decide

/-- S(3,4,5)(0,1,4,5,6) has a rank. -/
theorem paint_ranked : Ranked (S ++ [([3,4,5],1),([0,1,4,5,6],2)]) :=
  (ranked_iff_child (Q := S ++ [([3,4,5],1),([4,5,6],1),([4,5,6,7],1),([4,5,6,7,8],2)]) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr
    ((ranked_iff_child (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)).mpr paint_next)

/-! ## Open tapes with the same rank, or with ranks that differ by 1 -/

/-- S(2,4,5)(4,5,6) and S(2,4,5)(3,4,5,6) have the rank of S(2,4,5)(2,5,6), and S(2,4,5)(2,4,5,6) too. -/
theorem same_a : HasRankRaw (S ++ [([2,4,5],1),([4,5,6],1)]) α ↔ HasRankRaw (S ++ [([2,4,5],1),([2,5,6],1)]) α :=
  call_iff (by decide) (by decide)
theorem same_b : HasRankRaw (S ++ [([2,4,5],1),([3,4,5,6],1)]) α ↔ HasRankRaw (S ++ [([2,4,5],1),([2,5,6],1)]) α :=
  call_iff (by decide) (by decide)
theorem same_c : HasRankRaw (S ++ [([2,4,5],1),([2,4,5,6],1)]) α ↔ HasRankRaw (S ++ [([2,4,5],1),([2,5,6],1)]) α :=
  (call_iff (by decide) (by decide)).trans same_a

/-- (0,1,2)(0,1,2,3)(0,1,3,4)(0,1,2,4,5)(2,3,4,5,6) has the rank of the same tape with (0,1,5,6) as last row. -/
theorem same_d : HasRankRaw (base ++ [([0,1,3,4],1),([0,1,2,4,5],2),([2,3,4,5,6],2)]) α ↔
    HasRankRaw (base ++ [([0,1,3,4],1),([0,1,2,4,5],2),([0,1,5,6],1)]) α := call_iff (by decide) (by decide)

private theorem succ_of {T : Pat} (c : Raw.case P = .M) (h : M P = some Q) (s : Raw.case Q = .successor) (e : Q.dropLast = T)
    (r : HasRankRaw T α) : HasRankRaw P (α+1) := .trans c h (.succ s (e.symm ▸ r))

/-- With (3,5,6) as last row the rank is larger by 1 than with (0,1,5,6), over (0,1,3,4)(0,1,2,4,5). -/
theorem next_a (r : HasRankRaw (base ++ [([0,1,3,4],1),([0,1,2,4,5],2),([0,1,5,6],1)]) α) :
    HasRankRaw (base ++ [([0,1,3,4],1),([0,1,2,4,5],2),([3,5,6],1)]) (α+1) :=
  succ_of (by decide) rfl (by decide) (by decide) r

/-- With (3,5,6) as last row the rank is larger by 1 than with (2,5,6), over (2,3,4)(0,1,2,4,5). -/
theorem next_b (r : HasRankRaw (base ++ [([2,3,4],1),([0,1,2,4,5],2),([2,5,6],1)]) α) :
    HasRankRaw (base ++ [([2,3,4],1),([0,1,2,4,5],2),([3,5,6],1)]) (α+1) :=
  succ_of (by decide) rfl (by decide) (by decide) r

/-! ## Two open tapes above the starters -/

/-- S(2,3,4,5)(4,5,6) has the rank of `startTape 2` = S(2,3,4,5)(2,3,5,6). -/
theorem twin_rank : HasRankRaw (S ++ [([2,3,4,5],1),([4,5,6],1)]) (startRank 2) :=
  .trans (by decide) (by decide) (startRank_spec 2)

/-- The rank of a valid stable tape is at least that of a beginning with two or more rows. -/
private theorem take_le (v : Valid P) (s : Stable P) (r : HasRankRaw P α) (k : ℕ) (two : 2 ≤ k) (fit : k ≤ P.length) :
    ∃ β ≤ α, HasRankRaw (P.take k) β := rank_below_reaches r (complete_prefix_reached v s ⟨α,r⟩ two fit)

/-- If S(2,3,4,5)(0,1,4,5,6) has a rank, it is at least that of `startTape 2`. -/
theorem above_two (r : HasRankRaw (S ++ [([2,3,4,5],1),([0,1,4,5,6],2)]) α) : startRank 2 ≤ α := by
  have q := (call_iff (Q := S ++ [([2,3,4,5],1),([4,5,6],1),([4,5,6,7],1),([4,5,6,7,8],2)]) (by decide) (by decide)).mp r
  obtain ⟨β,le,b⟩ := take_le (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) q 5 (by decide) (by decide)
  exact hasRankRaw_unique b twin_rank ▸ le

private theorem copies_pairs (k : ℕ) : RawTransientClosure.copies 4 [([2,3,4,5],1)] k = Stages.pairs 2 3 4 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [RawTransientClosure.copies,ih]; simp [Stages.pairs,Stages.pair,List.range'_1_concat,mapRow,sh]; omega

/-- The calls of S(2,3,4,5)(0,1,2,4,5,6)/3 are starters. -/
private theorem floor_call (m : ℕ) : rawStep (S ++ [([2,3,4,5],1),([0,1,2,4,5,6],3)]) m = some (Stages.startTape (2^(m+1))) := by
  have h := node_step (Y := S ++ [([2,3,4,5],1)]) (a := 4) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) m
  have d : (S ++ [([2,3,4,5],1)]).drop (4-1) = [([2,3,4,5],1)] := rfl
  rw [d,copies_pairs] at h
  exact h

/-- **If S(2,3,4,5)(2,3,4,5,6) has a rank, it is at least that of every starter.** -/
theorem above_all (r : HasRankRaw (S ++ [([2,3,4,5],1),([2,3,4,5,6],2)]) α) (k : ℕ) : startRank k ≤ α := by
  obtain ⟨Q,c,h,e,v,s,l⟩ : ∃ Q, Raw.case (S ++ [([2,3,4,5],1),([2,3,4,5,6],2)]) = .M ∧ M (S ++ [([2,3,4,5],1),([2,3,4,5,6],2)]) = some Q ∧
      Q.take 5 = S ++ [([2,3,4,5],1),([0,1,2,4,5,6],3)] ∧ Valid Q ∧ Stable Q ∧ 5 ≤ Q.length :=
    ⟨S ++ [([2,3,4,5],1),([0,1,2,4,5,6],3),([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)],by decide,by decide,by decide,
      valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide⟩
  obtain ⟨β,le,b⟩ := take_le v s ((call_iff c h).mp r) 5 (by decide) l
  rw [e] at b
  obtain ⟨γ,le',g⟩ := rank_below_reaches b (.single ⟨k,floor_call k⟩ : Reaches _ (Stages.startTape (2^(k+1))))
  have k2 : k ≤ 2^(k+1) := (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))).le
  exact (startRank_mono k2).trans (hasRankRaw_unique g (startRank_spec _) ▸ le'.trans le)

end LogicUnity.CrossRepo.RoadRank.FiveRows
