import LogicUnity.Lanes.AstraA6.ArchiveFrame
import LogicUnity.Lanes.AstraA6.FourCopies
import LogicUnity.Lanes.AstraA6.FourReturn

/-! Four-row lifting with the original owner and the internal owner
translated separately. The pure case has no side ranks at all. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

private def fourFront (five : Bool) (d a v : ℕ) : Pat :=
  [escapeLink d a v, escapeAnchor a v (v+1),
   if five then escapeRollFive a v (v+1) (v+2) else escapeAnchor a v (v+2),
   escapeAnchor a v (v+3)]

def fourFrame (five : Bool) : ArchiveFrame where
  width := 4
  pos := by decide
  front := fourFront five
  front_length := by intros; rfl
  cap := fun s => s.fourCap five
  cap_pre := by
    intro d n s
    rw [fourCap_pre]
    cases five <;> rfl
  cap_h := fun s => s.fourCap_h five
  bound := by
    intro d n s B
    cases five
    · exact s.advanceAnchor_endBound 3 B
    · exact (WidthAnchorRun.emptyChart s).advanced_site_bound B 1
  front_shift := by
    intro d a v da av off
    have L (i : ℕ) (h : i<v) : sh v off i=i := if_pos h
    have H (i : ℕ) : sh v off (v+i)=v+off+i := by rw [sh,if_neg (by omega)]; omega
    have Z : sh v off v=v+off := if_neg (by omega)
    cases five <;> simp [fourFront,escapeLink,escapeAnchor,escapeRollFive,mapRow,
      L d (by omega),L (d+1) (by omega),L (d+2) (by omega),L a av,Nat.add_assoc,H,Z]
  front_shift_owner := by
    intro d n u off
    have := u.dh
    have hv := u.hv
    have L (i : ℕ) (h : i<u.h) : sh u.h off i=i := if_pos h
    have H (i : ℕ) : sh u.h off (u.v+i)=u.v+off+i := by rw [sh,if_neg (by omega)]; omega
    have Z : sh u.h off u.v=u.v+off := if_neg (by omega)
    cases five <;> simp [fourFront,escapeLink,escapeAnchor,escapeRollFive,mapRow,
      L d (by omega),L (d+1) (by omega),L (d+2) (by omega),
      show sh u.h off u.h=u.h+off from if_neg (by omega),Nat.add_assoc,H,Z]

variable {I : EscapeSite d n → Prop}

theorem pure_lifts (C : CopyInvariant I) : (fourFrame false).Lifts I := by
  intro xs h u b i
  let F := fourFrame false
  have base : ∀ v : EscapeSite d n, EntriesBounded v.pre → F.Tape xs I v → anchors.Ranked v := by
    rintro _ _ ⟨v,bv,iv,rfl⟩
    exact h v bv iv
  obtain ⟨α,r⟩ := anchors_cap_rank_of_archive (F.tape_copy xs C) base
    (F.archiveTape u xs) (F.archiveTape_bound u xs b) ⟨u,b,i,rfl⟩
  exact ⟨α,(moves_rank_iff (four_pure_normalizes _)).mpr r⟩

theorem pure_four_rank (C : CopyInvariant I)
    (base : ∀ v : EscapeSite d n, EntriesBounded v.pre → I v → anchors.Ranked v)
    (s : EscapeSite d n) (B : EntriesBounded s.pre) (A : I s) :
    anchors.Ranked (s.advanceAnchor 3) :=
  (fourFrame false).anchor_cap_rank_of_archive C base (pure_lifts C) s B A

theorem pure_four_rank_of_shifts (s : EscapeSite d n) (B : EntriesBounded s.pre)
    (base : ∀ v, EntriesBounded v.pre → s.ActiveShift v → anchors.Ranked v) :
    anchors.Ranked (s.advanceAnchor 3) :=
  pure_four_rank s.activeShift_copy base s B (.refl s)

/-- The remaining side obligation for a shifted four is confined to
pure spines above sites on its own translated tapes. -/
def SideBoundary (I : EscapeSite d n → Prop) : Prop :=
  ∀ v : EscapeSite d n, EntriesBounded v.pre → I v → ∀ xs : List ArchiveMark,
    ∀ a : EscapeSite d n, EntriesBounded a.pre →
      ((fourFrame true).archiveTape v xs).pre <+: a.pre → anchors.Ranked (a.advanceAnchor 3)

theorem shifted_lifts (C : CopyInvariant I) (S : SideBoundary I) :
    (fourFrame true).Lifts I := by
  intro xs h u b i
  let F := fourFrame true
  have base : ∀ v : EscapeSite d n, EntriesBounded v.pre → F.Tape xs I v → anchors.Ranked v := by
    rintro _ _ ⟨v,bv,iv,rfl⟩
    exact h v bv iv
  have side : ∀ v : EscapeSite d n, EntriesBounded v.pre → F.Tape xs I v →
      ∀ a : EscapeSite d n, EntriesBounded a.pre → v.pre <+: a.pre →
        anchors.Ranked (a.advanceAnchor 3) := by
    rintro _ _ ⟨v,bv,iv,rfl⟩
    exact S v bv iv xs
  obtain ⟨α,r⟩ := gap_cap_rank_of_spines _ (F.archiveTape_bound u xs b)
    (F.tape_copy xs C) ⟨u,b,i,rfl⟩ base side
  exact ⟨α,(moves_rank_iff (four_shifted_five_normalizes _)).mpr r⟩

theorem shifted_four_rank (C : CopyInvariant I)
    (base : ∀ v : EscapeSite d n, EntriesBounded v.pre → I v → anchors.Ranked v)
    (side : SideBoundary I)
    (s : EscapeSite d n) (B : EntriesBounded s.pre) (A : I s) :
    anchors.Ranked ((WidthAnchorRun.emptyChart s).advancedSite 1) :=
  (fourFrame true).anchor_cap_rank_of_archive C base (shifted_lifts C side) s B A

end EscapeSite
end LogicUnity.Lanes.AstraA6
