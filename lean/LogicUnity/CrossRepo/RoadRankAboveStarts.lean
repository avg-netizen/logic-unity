import LogicUnity.CrossRepo.RoadRankFiveRows
import LogicUnity.CrossRepo.ClaudeRank2Sum
import LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure
/-!
# One tape above all starters

`above` is the tape S(2,3,4,5)(2,3,4,5,6), with S = (0,1,2)(0,1,2,3)(0,1,2,3,4). `RoadRankFiveRows.above_all`: if it has a rank, this rank is at least that of every
`Stages.startTape k`. It has one: `above_ranked` in `RoadRankTopEntries`, later; the statements here that assume it hold there. Proved:

* `floor_rank`: the tape S(2,3,4,5)(0,1,2,4,5,6)/3, which the run of `above` passes, has a rank, the supremum of the ranks of the starters. It has a row of length 6.
* `six_above`: so this supremum is a rank at width 6, and at width 6 the supremum of the ranks is larger by at least ω, over all valid tapes by at least ε₀.
* `above_iff`: `above` has a rank exactly if the limit tape at the end of its run has one, and it is the same.
* `five_above`: if `above` has a rank, the supremum at width 5 is larger than that of the starters by at least ω.
* `link_ranked`: if `above` has a rank, then so has `link`, which has seven rows: `floor` and after it S(2,3,4,5) from its third row on. Later `RoadRankLinkFrameLink.link_ranked`: `link` has a rank.
* `above_of_available`: with displays of every finite size it has a rank.
-/
namespace LogicUnity.CrossRepo.RoadRank.AboveStarts
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawCallOrder (rawStep StepR)
open LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.CrossRepo.RawTransientClosure (node_step)
open LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
open RoadRankC (narrowRanks narrowSup)
open FiveRows (call_iff)
open Ordinal

variable {P Q : Pat} {α : Ordinal.{0}}

/-- S(2,3,4,5)(2,3,4,5,6). -/
def above : Pat := FiveRows.S ++ [([2,3,4,5],1),([2,3,4,5,6],2)]

/-- S(2,3,4,5)(0,1,2,4,5,6)/3. -/
def floor : Pat := FiveRows.S ++ [([2,3,4,5],1),([0,1,2,4,5,6],3)]

/-! ## The tape whose calls are starters -/

private theorem copies_pairs (k : ℕ) : RawTransientClosure.copies 4 [([2,3,4,5],1)] k = Stages.pairs 2 3 4 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [RawTransientClosure.copies,ih]; simp [Stages.pairs,Stages.pair,List.range'_1_concat,mapRow,sh]; omega

/-- Call m of `floor` is `startTape (2^(m+1))`. -/
theorem floor_call (m : ℕ) : rawStep floor m = some (Stages.startTape (2^(m+1))) := by
  have h := node_step (Y := FiveRows.S ++ [([2,3,4,5],1)]) (a := 4) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) m
  have d : (FiveRows.S ++ [([2,3,4,5],1)]).drop (4-1) = [([2,3,4,5],1)] := rfl
  rw [d,copies_pairs] at h
  exact h

theorem floor_valid : Valid floor := valid_iff_syntax.mpr (by decide)
theorem floor_stable : Stable floor := stable_of_local (by decide)

/-- **The rank of `floor` is the supremum of the ranks of the starters.** -/
theorem floor_rank : HasRankRaw floor nativeStartSup := by
  have c : Raw.case floor = .limit := by decide
  have h : HasRankRaw floor (⨆ m : ℕ, startRank (2^(m+1))) := .lim _ (fun m => Stages.startTape (2^(m+1))) c
    (fun m => by have := floor_call m; simpa only [rawStep,c] using this) (fun m => startRank_spec _)
  have e : (⨆ m : ℕ, startRank (2^(m+1))) = nativeStartSup := by
    refine le_antisymm (Ordinal.iSup_le fun m => Ordinal.le_iSup startRank _) (Ordinal.iSup_le fun k => ?_)
    have k2 : k ≤ 2^(k+1) := (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))).le
    exact (startRank_mono k2).trans (Ordinal.le_iSup (fun m : ℕ => startRank (2^(m+1))) k)
  exact e ▸ h

/-- At width 6 the supremum of the starters is a rank, so the suprema are larger. -/
theorem six_above : nativeStartSup ∈ narrowRanks 6 ∧ nativeStartSup + ω ≤ narrowSup 6 ∧ nativeStartSup + ε₀ ≤ GeminiRankWidthW.allNarrowSup 6 := by
  have m : nativeStartSup ∈ narrowRanks 6 := ⟨floor,floor_valid,floor_stable,by decide,floor_rank⟩
  exact ⟨m,narrowRanks_add_omega_le (by decide) m,
    GeminiRankWidthAllNarrowClosure.allNarrowRanks_add_eps0_le le_rfl ⟨floor,floor_valid,by decide,floor_rank⟩⟩

/-! ## The run of `above` -/

/-- The limit tape at the end of the run of `above`: `floor` with the rows (0,1,2,3,4,5,6,7)/4 (0,1,2,6,7,8)/3. -/
def top : Pat := floor ++ [([0,1,2,3,4,5,6,7],4),([0,1,2,6,7,8],3)]

theorem above_valid : Valid above := valid_iff_syntax.mpr (by decide)
theorem above_stable : Stable above := stable_of_local (by decide)

/-- `above` has a rank exactly if `top` has one, and it is the same. -/
theorem above_iff : HasRankRaw above α ↔ HasRankRaw top α :=
  (call_iff (Q := floor ++ [([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)]) (by decide) (by decide)).trans <|
    (call_iff (Q := floor ++ [([0,1,2,3,4,5,6,7],4),([4,5,6,7,8],2)]) (by decide) (by decide)).trans <|
      call_iff (by decide) (by decide)

/-- If `above` has a rank, the supremum of the starters is at most this rank, and the supremum at width 5 is larger by at least ω. -/
theorem five_above (r : HasRankRaw above α) : nativeStartSup ≤ α ∧ nativeStartSup + ω ≤ narrowSup 5 :=
  have h : nativeStartSup ≤ α := Ordinal.iSup_le fun k => FiveRows.above_all r k
  ⟨h,(add_le_add_left h ω).trans (narrowRanks_add_omega_le le_rfl ⟨above,above_valid,above_stable,by decide,r⟩)⟩

/-! ## A smaller open tape -/

/-- One call and a cut keep the existence of a rank. -/
theorem step_ranked {T : Pat} (m k : ℕ) (h : rawStep P m = some Q) (v : Valid Q) (s : Stable Q) (two : 2 ≤ k) (fit : k ≤ Q.length) (e : Q.take k = T) (r : Ranked P) : Ranked T := by
  subst e
  obtain ⟨α,a⟩ := r
  obtain ⟨β,_,b⟩ := RawRankCutCertificates.rank_below_reaches a (.single ⟨m,h⟩ : RawLiteralReach.Reaches P Q)
  obtain ⟨γ,_,c⟩ := RawRankCutCertificates.rank_below_reaches b (RawStablePrefixAccess.complete_prefix_reached v s ⟨β,b⟩ two fit)
  exact ⟨γ,c⟩

/-- S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,6,7)(2,6,7,8): `floor`, and after it the rows of S(2,3,4,5) from the third on, moved by 3. -/
def link : Pat := floor ++ [([0,1,2,6,7],2),([2,6,7,8],1)]

/-- If `above` has a rank, so has `link`. The class theorems tried give no rank to `link`. -/
theorem link_ranked (r : Ranked above) : Ranked link := by
  have a : Ranked (floor ++ [([0,1,2,3,4,5,6,7],4)]) := step_ranked 0 6
    (Q := floor ++ [([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) r
  have b : Ranked (floor ++ [([4,5,6,7],1)]) := step_ranked 0 6
    (Q := floor ++ [([4,5,6,7],1)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) a
  have c : Ranked (floor ++ [([0,1,2,5,6,7],3)]) := step_ranked 0 6
    (Q := floor ++ [([0,1,2,5,6,7],3)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) b
  have d : Ranked (floor ++ [([0,1,2,4,6,7],3)]) := step_ranked 0 6 (Q := floor ++ [([0,1,2,4,6,7],3)])
    (node_step (Y := floor) (a := 5) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) 0)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) c
  have e : Ranked (floor ++ [([2,3,6,7],1)]) := step_ranked 0 6 (Q := floor ++ [([2,3,6,7],1),([0,1,2,6,7,8],3)])
    (node_step (Y := floor) (a := 4) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) 0)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) d
  have f : Ranked (floor ++ [([0,1,2,3,6,7],3)]) := step_ranked 0 6
    (Q := floor ++ [([0,1,2,3,6,7],3),([0,1,2,3,6,7,8],3),([3,6,8,9],1),([0,1,3,8,9,10],3)]) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) e
  exact step_ranked 0 7 (Q := link ++ [([0,1,2,7,8,9],3)])
    (node_step (Y := floor) (a := 3) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) 0)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) (by decide) f

/-- With displays of every finite size, `above` has a rank. -/
theorem above_of_available (t : BOPath.Interval.Bare.Available) : Ranked above := ClaudeRank2Sum.ranked_of_available t above_valid

#print axioms floor_rank
#print axioms six_above
#print axioms above_iff
#print axioms five_above
#print axioms link_ranked
#print axioms above_of_available
end LogicUnity.CrossRepo.RoadRank.AboveStarts
