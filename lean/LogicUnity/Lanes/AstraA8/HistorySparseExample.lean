import LogicUnity.Lanes.AstraA8.HistorySparseSimple
import LogicUnity.Lanes.AstraA8.HistoryGapExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open History.GapExample

theorem compressive_move : SparseMove [3] 6 donor (act tag) := by
  have row : RowAt 9 tag := by
    simpa [W,Raw.base] using rowAt_last actual.1.1
  have F : Ren 5 8 (Dom tag) (act tag) := act_ren row (by decide)
  have atThree : Dom tag 3 := fun _=>⟨8,by decide⟩
  have support {x : ℕ} (h : Names [3] 6 donor x) : Dom tag x := by
    rcases h with lo|one|hi|⟨r,mr,mx⟩
    · exact F.small _ lo
    · have e : x=3 := by simpa using one
      subst x
      exact atThree
    · exact F.high _ (by omega)
    have eq : r=nodeRow 3 6 := by simpa [donor] using mr
    subst r
    have a : x=0∨x=1∨x=2∨x=3∨x=6∨x=7 := by simpa [nodeRow] using mx
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl
    · exact F.small _ (by decide)
    · exact F.small _ (by decide)
    · exact F.small _ (by decide)
    · exact atThree
    · exact F.high _ (by decide)
    exact F.high _ (by decide)
  refine ⟨by decide,by decide,F.fix,?_,?_⟩
  · intro d
    rw [F.shift _ (by omega),compresses.2]
    omega
  exact fun hx hy le=>F.lt (support hx) (support hy) le

theorem certified_donor : Block [3] 6 donor := by
  unfold donor
  exact simple_row (Or.inl (by decide)) (by unfold Clear;decide)

theorem compressed_certificate : Block [8] 9 [nodeRow 8 9] := by
  have b := certified_donor.map compressive_move
  change Block [8] 9 [nodeRow 8 9] at b
  exact b

#print axioms compressive_move
#print axioms compressed_certificate
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
