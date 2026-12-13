import LogicUnity.CrossRepo.RawThreePairRelay

/-! A concrete pair of receiving histories for the
next wide face. Coordinates and saved anchors at
12 and 13 agree, but the earlier read [3,6) differs.
This is an output separation, not a rank claim. -/
namespace LogicUnity.CrossRepo.RawThreePairFirst
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawStableSweep

def capHistory : Pat := spine25.take 13
def capHistoryAlt : Pat := spine25.take 3++[nodeRow 0 4]++(spine25.take 13).drop 4
def capAfterAnchor : Row×ℕ := ([0,1,2,3,6,9,12,13,14,15],5)

def exactCapsule : Pat := [nodeRow 0 3,([2,3,4,5],1),([2,3,5,6],1)]
def altCapsule : Pat := [nodeRow 0 3,nodeRow 0 4,([2,3,5,6],1)]

def exactCapWrite : Pat :=
    [([9,12,13,14,15],2),([13,14,15,16],1),([13,14,16,17],1)]
def altCapWrite : Pat :=
    [([9,12,13,14,15],2),([9,12,13,15,16],2),([13,14,16,17],1)]

theorem same_anchors_different_wide_write :
    Valid (capHistory++[capAfterAnchor]) ∧ Stable (capHistory++[capAfterAnchor]) ∧
    Valid (capHistoryAlt++[capAfterAnchor]) ∧ Stable (capHistoryAlt++[capAfterAnchor]) ∧
    (capHistory.drop 11=capHistoryAlt.drop 11) ∧
    spanRows capHistory capAfterAnchor=exactCapsule ∧
    spanRows capHistoryAlt capAfterAnchor=altCapsule ∧
    M (capHistory++[capAfterAnchor])=some (capHistory++exactCapWrite) ∧
    M (capHistoryAlt++[capAfterAnchor])=some (capHistoryAlt++altCapWrite) ∧
    exactCapWrite≠altCapWrite :=
  ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide,
    by decide,by decide,by decide,by decide,by decide⟩

/-- Once the older capsule and the anchor's
predecessor really are preserved, the actual wide
write is determined over any stable realizing
archive, not just over the tested literal spine. -/
theorem wide_cap_M_from_sealed_read {P : Pat}
    (size : P.length=13) (v : Valid (P++[capAfterAnchor])) (st : Stable P)
    (read : spanRows P capAfterAnchor=exactCapsule) (pred : predecessor P 13=12) :
    M (P++[capAfterAnchor])=some (P++exactCapWrite) := by
  have cp : copied (P++[capAfterAnchor])=some (P++exactCapWrite) := by
    rw [copied_concat (by omega),copiedWith]
    change (optMap
      (fun (r : Row×ℕ)=>(ap r.1 capAfterAnchor.1 capAfterAnchor.2).map (fun s=>(s,r.2)))
      (((P++[capAfterAnchor]).drop 2).take 3)).map ((P++[capAfterAnchor]).dropLast++·)=_
    have readSpan : (P.drop 2).take 3=exactCapsule := read
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length
      (by rw [List.length_drop];omega),readSpan,List.dropLast_concat]
    have calcRows : optMap
      (fun (r : Row×ℕ)=>(ap r.1 capAfterAnchor.1 capAfterAnchor.2).map (fun s=>(s,r.2)))
      exactCapsule=some exactCapWrite := by decide
    rw [calcRows]
    rfl
  have vout := copied_valid v cp
  have pStable : Stable (P++exactCapWrite) := by
    intro T r mem suited
    rcases List.mem_append.mp mem with old|new
    · rw [List.append_assoc]
      exact st _ _ old suited
    simp only [exactCapWrite,List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with rfl|rfl|rfl
    · apply RawStableCopy.triv_of_predecessor (by decide)
      change predecessor ((P++exactCapWrite)++T) 13≤12
      unfold predecessor at *
      rw [List.getD_append _ _ _ _ (by simp only [List.length_append,size];omega),List.getD_append _ _ _ _ (by omega),pred]
    · exact ((by decide : ¬suitable ([13,14,15,16] : Row)=true) suited).elim
    · exact ((by decide : ¬suitable ([13,14,16,17] : Row)=true) suited).elim
  exact M_of_triv cp (by simpa only [List.append_nil] using pStable [])

#print axioms same_anchors_different_wide_write
#print axioms wide_cap_M_from_sealed_read
end LogicUnity.CrossRepo.RawThreePairFirst
