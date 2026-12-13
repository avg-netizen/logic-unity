import LogicUnity.Lanes.AstraA8.HistoryOneLowerExactDebtRelayExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

def dormantLowerReceiptList : List ℕ := [13,12,10,8,5,4,3]

private def f₃ := base++[nodeRow 0 3]
private def f₄ := f₃++[nodeRow 0 4]
private def f₅ := f₄++[nodeRow 0 5]
private def f₇ := f₅++Worlds.rootBuffer 5 2
private def f₈ := f₇++[nodeRow 0 8]
private def f₉ := f₈++[nodeRow 0 9]
private def f₁₀ := f₉++[nodeRow 0 10]
private def f₁₁ := f₁₀++[oneLowerDonor]
private def f₁₂ := f₁₁++[nodeRow 0 12]

local macro "dormant_root" w:term "," u:term : tactic =>
  `(tactic| exact (Worlds.append_rootSlots (W:=$w)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩ $u 1).2)

private theorem dormant_world : Unbounded.Real dormantLowerReceiptList oneLowerArchive := by
  have u₀ : Unbounded.Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₃ : Unbounded.Real [3] f₃ := by dormant_root base, u₀
  have u₄ : Unbounded.Real [4,3] f₄ := by dormant_root f₃, u₃
  have u₅ : Unbounded.Real [5,4,3] f₅ := by dormant_root f₄, u₄
  have u₇ : Unbounded.Real [5,4,3] f₇ :=
    (Worlds.append_rootSlots (W:=f₅) ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₅ 2).2.tail.tail
  have u₈ : Unbounded.Real [8,5,4,3] f₈ := by dormant_root f₇, u₇
  have u₉ : Unbounded.Real [8,5,4,3] f₉ :=
    (Worlds.append_rootSlots (W:=f₈) ⟨valid_iff_syntax.mpr (by decide),by decide⟩ u₈ 1).2.tail
  have u₁₀ : Unbounded.Real [10,8,5,4,3] f₁₀ := by dormant_root f₉, u₉
  have blk : Worlds.Block Unbounded.Tape [10,8,5,4,3] 11 [oneLowerDonor] :=
    Worlds.min_head_step_three_paid_block
      ⟨by change ([3,5,8,10,11,12] : List ℕ).Pairwise (·<·);decide,by decide,rfl,rfl,
        by unfold StepAllowed;decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by unfold Clear;decide)
  have u₁₁ : Unbounded.Real [10,8,5,4,3] f₁₁ :=
    u₁₀.extend Unbounded.policy blk ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u₁₂ : Unbounded.Real [12,10,8,5,4,3] f₁₂ := by dormant_root f₁₁, u₁₁
  exact Worlds.Real.cons Unbounded.policy u₁₂ (by decide)
    (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩

/-- Receipt 4 is really paid and lies below the head,
but the active donor uses only 3 down there. Thus the
new semantic budget applies where the old global
one-lower hypothesis literally fails. -/
theorem one_live_lower_with_two_lower_receipts :
    Unbounded.Real dormantLowerReceiptList oneLowerArchive ∧
    4∈dormantLowerReceiptList ∧
    ¬Worlds.OneLowerSave dormantLowerReceiptList 3 (hd oneLowerOuter) ∧
    Worlds.OneLiveLowerSave dormantLowerReceiptList oneLowerArchive oneLowerOuter 3 := by
  refine ⟨dormant_world,by decide,?_,by decide,by decide,?_⟩
  · intro old
    exact (by decide : (4:ℕ)≠3) (old.2.2 4 (by decide) (by decide))
  intro x sup hi low
  rcases sup.2 with small|⟨t,m,hit⟩|late
  · omega
  · exact (by decide : ∀ t∈spanRows oneLowerArchive oneLowerOuter,
      ∀ x∈t.1,3≤x → x < hd oneLowerOuter → x=3) t m x hit hi low
  have bound : hd oneLowerOuter≤cutLo oneLowerOuter-1 := by decide
  omega

#print axioms one_live_lower_with_two_lower_receipts
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
