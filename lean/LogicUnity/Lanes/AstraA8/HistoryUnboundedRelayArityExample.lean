import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArity
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def arityDonor₂ : R := ([3,4,5,6,9,10],2)
def arityDonor₁ : R := ([6,10,13,14,16,17],3)
def arityArchive : Pat := P₅++Worlds.rootBuffer 5 3++[arityDonor₂]++
  Worlds.rootBuffer 9 6++[arityDonor₁]
def arityCaller₃ : R := ([3,4,5,6,10,13,17,18],3)
def arityCaller₂ : R := ([6,10,13,17,20,21],2)
def arityCaller₁ : R := ([13,17,20,21,23,24],3)
def arityP₂ := arityArchive++Worlds.rootBuffer 16 3
def arityP₁ := arityP₂++Worlds.rootBuffer 19 3

/-- Both ordinary calls really write the next Fresh
relay, starting at width eight. The two sharp arity
budgets are the input intervals [0,2) and [0,1),
so the heads grow while the arities go 3 → 2 → 1. -/
theorem literal_wide_relays_spend_arity :
    rawStep (arityArchive++[arityCaller₃]) 0=some (arityP₂++[arityCaller₂]) ∧
    rawStep (arityP₂++[arityCaller₂]) 0=some (arityP₁++[arityCaller₁]) ∧
    History.needsTarget [6,5,4,3] arityArchive arityCaller₃ ∧
    History.needsTarget [13,10,6,5,4,3] arityP₂ arityCaller₂ ∧
    arity arityCaller₃=3 ∧ arity arityCaller₂=2 ∧ arity arityCaller₁=1 ∧
    arity arityCaller₁<arity arityCaller₂ ∧ arity arityCaller₂<arity arityCaller₃ := by
  have v₃ : Valid (arityArchive++[arityCaller₃]) := valid_iff_syntax.mpr (by decide)
  have v₂ : Valid (arityP₂++[arityCaller₂]) := valid_iff_syntax.mpr (by decide)
  have t₂ : RowAt 9 arityDonor₂ := v₃.rows 8 (by decide)
  have t₁ : RowAt 16 arityDonor₁ := v₂.rows 15 (by decide)
  have fit₃ := fits_of_copy v₃ (by decide : 3≤hd arityCaller₃) (by decide)
  have fit₂ := fits_of_copy v₂ (by decide : 3≤hd arityCaller₂) (by decide)
  have h₂ := Worlds.earlier_head_or_arity_loss (rowAt_last v₃) (by decide)
    t₂.increasing t₂.step_fits t₂.nontrivial (by decide) (by decide)
    (fit₃.dom _ (by decide))
  have h₁ := Worlds.earlier_head_or_arity_loss (rowAt_last v₂) (by decide)
    t₁.increasing t₁.step_fits t₁.nontrivial (by decide) (by decide)
    (fit₂.dom _ (by decide))
  have e₂ := h₂.resolve_left (fun a=>(by decide : ¬hd arityDonor₂<hd arityCaller₃) a.1)
  have e₁ := h₁.resolve_left (fun a=>(by decide : ¬hd arityDonor₁<hd arityCaller₂) a.1)
  exact ⟨by decide,by decide,⟨arityDonor₂,by decide,by decide,by decide,by decide⟩,
    ⟨arityDonor₁,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,e₁,e₂⟩

#print axioms literal_wide_relays_spend_arity
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
