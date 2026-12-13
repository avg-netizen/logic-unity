import LogicUnity.Lanes.AstraA8.HistoryShadowCopy
import LogicUnity.Lanes.AstraA8.HistoryRoleShadowExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
open Worlds.CleanMatchedDebtExample (tag)
set_option maxHeartbeats 2000000

def lateHigh : Pat := [([5,6,7,8],1),nodeRow 0 8,nodeRow 0 9]
def native₀ := P₆++lateHigh
def receiving₀ := insertedMiddle++lateHigh.map (mapRow (insertShift P₆ insertedMiddle))
def g₀ := insertShift P₆ insertedMiddle
def g₁ := continueRole g₀ 5 10

def nativeNext : R := ([10,11,12,13],1)
def receivingNext : R := ([11,12,14,15],1)
def native₁ := native₀++[nodeRow 5 10,nodeRow 8 11]
def receiving₁ := receiving₀++[nodeRow 5 11,nodeRow 9 12,nodeRow 0 13]

def native₂ := native₁++[nodeRow 8 12]
def receiving₂ := receiving₁++[nodeRow 9 14,nodeRow 0 15]
def g₂ := continueRole g₁ 11 12

/-- Both high M calls read across padding. The first
produces another aligned high terminal and a new padding
band. The second carries that shadow too, but leaves the
receiver's new terminal owned by padding. -/
theorem literal_two_straddles_then_padding :
    M (native₀++[tag])=some (native₁++[nativeNext]) ∧
    M (receiving₀++[roleRow g₀ tag])=some (receiving₁++[receivingNext]) ∧
    RoleShadow g₁ (native₁++[nativeNext]) (receiving₁++[receivingNext]) ∧
    M (native₁++[nativeNext])=some native₂ ∧
    M (receiving₁++[receivingNext])=some receiving₂ ∧
    RoleShadow g₂ native₂ receiving₂ ∧ ∀ i ≤ native₂.length,g₂ i < receiving₂.length := by
  have v : Valid (native₀++[tag]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (receiving₀++[roleRow g₀ tag]) := valid_iff_syntax.mpr (by decide)
  have vn : Valid native₀ := valid_iff_syntax.mpr (by decide)
  have sh : RoleShadow g₀ native₀ receiving₀ := roleShadow_insert (H:=P₆) (I:=[nodeRow 0 7])
    (by decide) vn
  have fit := fits_of_copy w (by decide) (by decide)
  have w₁ :
      receiving₀++(spanRows receiving₀ (roleRow g₀ tag)).map (mapRow (act (roleRow g₀ tag)))=
        receiving₁++[receivingNext] := by decide
  have n₁ : native₀++(spanRows native₀ tag).map (mapRow (act tag))=native₁++[nativeNext] := by decide
  obtain ⟨go,goK,s₁,v₁,c₁,z₁,k₁⟩ := shadow_clean_M_step sh v w (by decide) (by decide)
    (by decide) (by decide) fit
  change M (native₀++[tag])=some _ at go
  rw [n₁] at go v₁ c₁ s₁
  rw [w₁] at goK z₁ k₁ s₁
  have first : RoleShadow g₁ (native₁++[nativeNext]) (receiving₁++[receivingNext]) := s₁
  have secondTag : receivingNext=roleRow g₁ nativeNext := by decide
  have wNext : Valid (receiving₁++[roleRow g₁ nativeNext]) := by rwa [←secondTag]
  have fitNext := fits_of_copy wNext (by decide) (by decide)
  have sh₂ := (first.drop_terminal (by decide)).2
  have n₂ : native₁++(spanRows native₁ nativeNext).map (mapRow (act nativeNext))=native₂ := by decide
  have w₂ :
      receiving₁++(spanRows receiving₁ (roleRow g₁ nativeNext)).map (mapRow (act (roleRow g₁ nativeNext)))=
        receiving₂ := by decide
  obtain ⟨m,mK,shadow,_,_,_,_⟩ := shadow_clean_M_step sh₂ v₁ wNext
    (clean_pre c₁ (List.prefix_append ..)) (clean_pre k₁ (List.prefix_append ..)) (by decide)
    (by decide) fitNext
  rw [n₂,w₂] at shadow
  exact ⟨go,goK,first,m.trans (congrArg some n₂),secondTag ▸ (mK.trans (congrArg some w₂)),shadow,
    shadow.padding_terminal (by decide) (by decide)⟩

#print axioms literal_two_straddles_then_padding
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
