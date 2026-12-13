import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelay

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

def oneLowerDonor : R := ([3,5,8,10,11,12],3)
def oneLowerOuter : R := ([5,8,12,13,14,15],3)
def oneLowerExit : R := ([3,13,14,16,17,18],3)
private def p₃ := base++[nodeRow 0 3]
private def p₄ := p₃++[nodeRow 0 4]
private def p₅ := p₄++[nodeRow 0 5]
private def p₇ := p₅++Worlds.rootBuffer 5 2
private def p₈ := p₇++[nodeRow 0 8]
private def p₉ := p₈++[nodeRow 0 9]
private def p₁₀ := p₉++[nodeRow 0 10]
private def p₁₁ := p₁₀++[oneLowerDonor]
private def p₁₂ := p₁₁++[nodeRow 0 12]
def oneLowerArchive := p₁₂++[nodeRow 3 13]
def oneLowerTile := oneLowerArchive++Worlds.rootBuffer 13 3
private def kept := [13,12,10,8,5,3]

local macro "paid_root" w:term "," u:term : tactic =>
  `(tactic| exact (Worlds.append_rootSlots (W:=$w)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩ $u 1).2)

local macro "skip_root" w:term "," u:term : tactic =>
  `(tactic| exact (Worlds.append_rootSlots (W:=$w)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩ $u 1).2.tail)

private theorem oldReal : Unbounded.Real kept oneLowerArchive := by
  have u₀ : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₃ : Unbounded.Real [3] p₃ := by paid_root base, u₀
  have u₄ : Unbounded.Real [3] p₄ := by skip_root p₃, u₃
  have u₅ : Unbounded.Real [5,3] p₅ := by paid_root p₄, u₄
  have u₇ : Unbounded.Real [5,3] p₇ :=
    (Worlds.append_rootSlots (W:=p₅) ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₅ 2).2.tail.tail
  have u₈ : Unbounded.Real [8,5,3] p₈ := by paid_root p₇, u₇
  have u₉ : Unbounded.Real [8,5,3] p₉ := by skip_root p₈, u₈
  have u₁₀ : Unbounded.Real [10,8,5,3] p₁₀ := by paid_root p₉, u₉
  have blk : Worlds.Block Unbounded.Tape [10,8,5,3] 11 [oneLowerDonor] :=
    Worlds.min_head_step_three_paid_block
      ⟨by change ([3,5,8,10,11,12] : List ℕ).Pairwise (·<·);decide,by decide,rfl,rfl,
        by unfold StepAllowed;decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Clear;decide)
  have u₁₁ : Unbounded.Real [10,8,5,3] p₁₁ :=
    u₁₀.extend Unbounded.policy blk ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₁₂ : Unbounded.Real [12,10,8,5,3] p₁₂ := by paid_root p₁₁, u₁₁
  exact Worlds.Real.cons Unbounded.policy u₁₂ (by decide)
    (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩

private theorem from_first_cut : Worlds.GuardedReceiverStem kept 14 (oneLowerTile.drop 13) := by
  change Worlds.GuardedReceiverRow kept 14 (nodeRow 0 14) ∧
    Worlds.GuardedReceiverRow kept 15 (nodeRow 0 15) ∧
    Worlds.GuardedReceiverRow kept 16 (nodeRow 0 16) ∧ True
  exact ⟨⟨by unfold Clear;decide,.inl (by decide)⟩,
    ⟨by unfold Clear;decide,.inl (by decide)⟩,
    ⟨by unfold Clear;decide,.inl (by decide)⟩,trivial⟩

private theorem from_second_cut : Worlds.GuardedReceiverStem (14::kept) 16 (oneLowerTile.drop 15) := by
  change Worlds.GuardedReceiverRow (14::kept) 16 (nodeRow 0 16) ∧ True
  exact ⟨⟨by unfold Clear;decide,.inl (by decide)⟩,trivial⟩

/-- One earlier receipt, two real Fresh calls. The
outer target 13 is paid in the first archive. The
generated six-wide exit calls that paid source, and
its new upper and target are 14 and 16 in the tile.
Certifying those generated suffixes proves rank for
the actual exit and hence for the original call. -/
theorem one_lower_two_fresh_calls_ranked :
    Unbounded.Real kept oneLowerArchive ∧
    History.needsTarget [12,10,8,5,3] oneLowerArchive oneLowerOuter ∧
    History.needsTarget kept oneLowerTile oneLowerExit ∧
    M (oneLowerArchive++[oneLowerOuter])=some (oneLowerTile++[oneLowerExit]) ∧
    M (oneLowerTile++[oneLowerExit])=some (oneLowerTile++[nodeRow 16 17]) ∧
    Ranked (oneLowerTile++[oneLowerExit]) ∧ Ranked (oneLowerArchive++[oneLowerOuter]) := by
  have w : Unbounded.Tape oneLowerArchive := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v : Valid (oneLowerArchive++[oneLowerOuter]) := valid_iff_syntax.mpr (by decide)
  have t : Unbounded.Tape oneLowerTile := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have real : Unbounded.Real kept oneLowerTile :=
    (Worlds.append_rootSlots w oldReal 3).2.tail.tail.tail
  have fit := fits_of_copy v (by decide : 3≤hd oneLowerOuter) (by decide)
  have h : oneLowerDonor∈spanRows oneLowerArchive oneLowerOuter := by decide
  have sup : OnRows (available oneLowerArchive oneLowerOuter) ([]++[oneLowerDonor]) := by
    intro r mr x mx
    have e : r=oneLowerDonor := by simpa using mr
    subst r
    exact ⟨fit.dom _ h _ mx,.inr (.inl ⟨oneLowerDonor,h,mx⟩)⟩
  have mv : SparseMove kept (oneLowerArchive.length+1)
      (([]++[oneLowerDonor]).map (mapRow (act oneLowerOuter))) id :=
    SparseMove.identity (by decide)
  have ve : Valid (oneLowerTile++[mapRow (id∘act oneLowerOuter) oneLowerDonor]) :=
    valid_iff_syntax.mpr (by decide)
  have ranked : Ranked (oneLowerTile++[oneLowerExit]) :=
    Worlds.one_lower_six_exit_rank_with_generated_guards (a:=3) oldReal (rowAt_last v)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Worlds.OneLowerSave;decide) sup mv real t ve
      (by decide) (by decide) (by decide) (by decide) (fits_of_copy ve (by decide) (by decide))
      (fun _=>⟨fun b=>((by decide : 14∉kept) b).elim,fun _=>⟨from_first_cut,from_second_cut⟩⟩)
  have run : M (oneLowerArchive++[oneLowerOuter])=some (oneLowerTile++[oneLowerExit]) := by decide
  refine ⟨oldReal,⟨oneLowerDonor,by decide,by decide,by decide,by decide⟩,
    ⟨nodeRow 3 13,by decide,by decide,by decide,by decide⟩,run,by decide,ranked,?_⟩
  obtain ⟨rk,p⟩ := ranked
  exact ⟨rk,.trans (high_case v (by decide) fit) run p⟩

#print axioms one_lower_two_fresh_calls_ranked
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
