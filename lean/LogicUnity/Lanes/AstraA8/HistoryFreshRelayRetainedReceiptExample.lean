import LogicUnity.Lanes.AstraA8.HistoryFreshRelayRetainedReceipt
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private def p₁₀ := P₉++[nodeRow 3 10]
private def p₁₁ := p₁₀++[nodeRow 4 11]
private def p₁₂ := p₁₁++[nodeRow 5 12]
private def p₁₃ := p₁₂++[nodeRow 7 13]
def receiptArchive := p₁₃++Worlds.rootBuffer 13 3
def receiptRelay : R := ([8,10,14,15,17,18],3)
def receiptNative : R := ([3,4,5,7,14,15],2)
def receiptReturn : R := mapRow (act receiptRelay) receiptNative
def receiptTest := receiptArchive++[nodeRow 3 17,nodeRow 4 18,nodeRow 5 19,nodeRow 7 20]
private def saves := [10,9,8,7,6,5,4,3]

private theorem prior_real : Unbounded.Real saves receiptArchive := by
  have h₀ : Unbounded.Real saves p₁₀ :=
    Worlds.Real.cons Unbounded.policy Unbounded.Example.paid (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide)) (by decide)
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have h₁ : Unbounded.Real saves p₁₁ :=
    h₀.extend Unbounded.policy
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide))
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have h₂ : Unbounded.Real saves p₁₂ :=
    h₁.extend Unbounded.policy
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide))
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have h₃ : Unbounded.Real saves p₁₃ :=
    h₂.extend Unbounded.policy
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide))
      ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have roots := (Worlds.append_rootSlots (W:=p₁₃)
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩ h₃ 3).2
  exact roots.tail.tail.tail

/-- The same fitted return is a genuine syntactic
Fresh test after removing the receipts at 7 and above.
It cannot be Fresh in the old Real world. The later
test tape is the actual paid relay output; the candidate
reminted row is supported on all its native columns. -/
theorem old_receipt_changes_fresh_status :
    Unbounded.Real saves receiptArchive ∧
    M (receiptArchive++[receiptRelay])=some receiptTest ∧
    Unbounded.Real saves receiptTest ∧
    Unbounded.Real [5,4,3] receiptTest ∧
    OnRows (available receiptArchive receiptRelay) [receiptNative] ∧
    History.needsTarget [5,4,3] receiptTest receiptReturn ∧
    ¬History.needsTarget saves receiptTest receiptReturn ∧
    History.receiving receiptReturn=7 := by
  have w : Unbounded.Tape receiptArchive := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have vr : Valid (receiptArchive++[receiptRelay]) := valid_iff_syntax.mpr (by decide)
  have fit := fits_of_copy vr (by decide : 3≤hd receiptRelay) (by decide)
  have paid : Ranked (receiptArchive++[receiptRelay]) ∧
      M (receiptArchive++[receiptRelay])=some receiptTest ∧
      Unbounded.Tape receiptTest ∧ Unbounded.Real saves receiptTest :=
    Unbounded.wide prior_real w vr (by decide) fit (by unfold Simple;decide)
      (by decide : ∀ t∈spanRows receiptArchive receiptRelay,∀ x∈t.1,3≤x →
        x<cutLo receiptRelay → act receiptRelay x∈saves)
  have support : OnRows (available receiptArchive receiptRelay) [receiptNative] := by
    intro t mt x mx
    have eq : t=receiptNative := by simpa using mt
    subst t
    have l : x=3 ∨ x=4 ∨ x=5 ∨ x=7 ∨ 10≤x := by
      have e : x∈[3,4,5,7,14,15] := mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      omega
    rcases l with rfl|rfl|rfl|rfl|h
    · exact ⟨fit.dom _ (by decide : nodeRow 3 10∈spanRows receiptArchive receiptRelay) _ (by decide),
        .inr (.inl ⟨nodeRow 3 10,by decide,by decide⟩)⟩
    · exact ⟨fit.dom _ (by decide : nodeRow 4 11∈spanRows receiptArchive receiptRelay) _ (by decide),
        .inr (.inl ⟨nodeRow 4 11,by decide,by decide⟩)⟩
    · exact ⟨fit.dom _ (by decide : nodeRow 5 12∈spanRows receiptArchive receiptRelay) _ (by decide),
        .inr (.inl ⟨nodeRow 5 12,by decide,by decide⟩)⟩
    · exact ⟨fit.dom _ (by decide : nodeRow 7 13∈spanRows receiptArchive receiptRelay) _ (by decide),
        .inr (.inl ⟨nodeRow 7 13,by decide,by decide⟩)⟩
    exact ⟨fun b=>by change x<10 at b;omega,.inr (.inr h)⟩
  have mv : SparseMove saves (receiptArchive.length+1)
      (([]++[receiptNative]).map (mapRow (act receiptRelay))) id :=
    SparseMove.identity (by decide)
  have vk : Valid receiptTest := paid.2.2.1.1
  have nxt : Valid (receiptTest++[mapRow (id∘act receiptRelay) receiptNative]) :=
    valid_iff_syntax.mpr (by decide)
  have blocked : ¬History.needsTarget saves receiptTest receiptReturn :=
    Worlds.retained_relay_head_no_left_fresh prior_real (rowAt_last vr) (by decide)
      (by decide) (by decide) (by decide) (support receiptNative (by simp) (History.receiving receiptNative) (by decide))
      mv (by decide) (by decide) vk nxt (by decide) (fits_of_copy nxt (by decide) (by decide))
  exact ⟨prior_real,paid.2.1,paid.2.2.2,paid.2.2.2.tail.tail.tail.tail.tail,support,
    ⟨nodeRow 4 6,by decide,by decide,by decide,by decide⟩,blocked,by decide⟩

#print axioms old_receipt_changes_fresh_status
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
