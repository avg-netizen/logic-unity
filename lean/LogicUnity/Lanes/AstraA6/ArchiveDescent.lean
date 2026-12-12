import LogicUnity.Lanes.AstraA6.ArchiveFrame

/-! The two three-row packet modes as instances of the variable-width
archive theorem. Their original transition interfaces are retained. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

namespace FossilPacketMode

variable {d n : ℕ}

def frame (g : FossilPacketMode) : ArchiveFrame where
  width := 3
  pos := by decide
  front := g.front
  front_length := g.front_length
  cap := g.cap
  cap_pre := g.cap_pre
  cap_h := g.cap_h
  bound := g.push_bound
  front_shift := g.front_shift
  front_shift_owner := g.front_shift_owner

def archivePacket (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :=
  g.frame.archivePacket u m

def archiveTape (g : FossilPacketMode) (u : EscapeSite d n) (marks : List ArchiveMark) :=
  g.frame.archiveTape u marks

@[simp] theorem cap_v (g : FossilPacketMode) (u : EscapeSite d n) :
    (g.cap u).v = u.v+3 :=
  g.frame.cap_v u

@[simp] theorem archivePacket_h (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :
    (g.archivePacket u m).h = u.h :=
  g.frame.archivePacket_h u m

@[simp] theorem archivePacket_v (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark) :
    (g.archivePacket u m).v = u.v+3+pairWordWidth m.word+m.stems :=
  g.frame.archivePacket_v u m

theorem archivePacket_bound (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark)
    (b : EntriesBounded u.pre) : EntriesBounded (g.archivePacket u m).pre :=
  g.frame.archivePacket_bound u m b

theorem archivePacket_return (g : FossilPacketMode) (u : EscapeSite d n) (m : ArchiveMark)
    {I : EscapeSite d n → Prop} (C : CopyInvariant I) (B : EntriesBounded u.pre) (A : I u)
    {z : EscapeSite d n} (exit : (g.archivePacket u m).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      E (z.olderStemCut 0) (j+1) = some (g.archivePacket v m).pre :=
  g.frame.archivePacket_return u m C B A exit j

theorem archiveTape_append (g : FossilPacketMode) (u : EscapeSite d n) (xs ys : List ArchiveMark) :
    g.archiveTape u (xs++ys) = g.archiveTape (g.archiveTape u xs) ys :=
  g.frame.archiveTape_append u xs ys

theorem archiveTape_snoc (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark) (m : ArchiveMark) :
    g.archiveTape u (xs++[m]) = g.archivePacket (g.archiveTape u xs) m :=
  g.frame.archiveTape_snoc u xs m

theorem archiveTape_bound (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) : EntriesBounded (g.archiveTape u xs).pre :=
  g.frame.archiveTape_bound u xs B

theorem archiveTape_popStem (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (k : ℕ) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (B : EntriesBounded u.pre) (A : I u) {z : EscapeSite d n}
    (exit : (g.archiveTape u (xs++[⟨w,k+1⟩])).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      (E (z.olderStemCut 0) (j+1)).bind (moves n) =
        some (((g.cap (g.archiveTape v xs)).walkPairWord w).olderStemCut k) ∧
      (MixedArchiveIndex.mk xs ⟨w,k⟩).Below (MixedArchiveIndex.mk (xs++[⟨w,k+1⟩]) ⟨[],0⟩) :=
  g.frame.archiveTape_popStem u xs w k C B A exit j

theorem archiveTape_popOuter (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (w : List ℕ) (r : ℕ) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (B : EntriesBounded u.pre) (A : I u) {z : EscapeSite d n}
    (exit : (g.archiveTape u (xs++[⟨w++[r],0⟩])).BareExit z) (j : ℕ) :
    ∃ v : EscapeSite d n, EntriesBounded v.pre ∧ I v ∧
      let t := (g.cap (g.archiveTape v xs)).walkPairWord w
      (E (z.olderStemCut 0) (j+1)).bind (moves (olderWordFuel n r)) = some (t.outerPost r) ∧
      ∀ tail k p, t.outerBranches r tail k p →
        p = ((g.cap (g.archiveTape v xs)).walkPairWord (w++tail)).olderStemCut k ∧
        (MixedArchiveIndex.mk xs ⟨w++tail,k⟩).Below
          (MixedArchiveIndex.mk (xs++[⟨w++[r],0⟩]) ⟨[],0⟩) :=
  g.frame.archiveTape_popOuter u xs w r C B A exit j

@[simp] theorem archiveTape_h (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark) :
    (g.archiveTape u xs).h = u.h :=
  g.frame.archiveTape_h u xs

theorem archiveTape_exact_copy (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (w : List ℕ) (k j : ℕ) :
    let x := ArchiveMark.mk w k
    let q := 2^(j+1)-1
    E (((g.cap u).walkPairWord w).olderStemCut k) (j+1) =
      some (((g.cap (g.archiveTape u (List.replicate q x))).walkPairWord w).olderStems k) :=
  g.frame.archiveTape_exact_copy u B w k j

theorem archiveTape_pushStem (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) (w : List ℕ) (k j : ℕ) :
    let ts := xs++List.replicate (2^(j+1)-1) ⟨w,k+1⟩
    (E (((g.cap (g.archiveTape u xs)).walkPairWord w).olderStemCut (k+1)) (j+1)).bind (moves n) =
      some (((g.cap (g.archiveTape u ts)).walkPairWord w).olderStemCut k) ∧
    (MixedArchiveIndex.mk ts ⟨w,k⟩).Below (MixedArchiveIndex.mk xs ⟨w,k+1⟩) :=
  g.frame.archiveTape_pushStem u xs B w k j

theorem archiveTape_pushOuter (g : FossilPacketMode) (u : EscapeSite d n) (xs : List ArchiveMark)
    (B : EntriesBounded u.pre) (w : List ℕ) (r j : ℕ) :
    let ts := xs++List.replicate (2^(j+1)-1) ⟨w++[r],0⟩
    let t := (g.cap (g.archiveTape u ts)).walkPairWord w
    (E (((g.cap (g.archiveTape u xs)).walkPairWord (w++[r])).olderStemCut 0) (j+1)).bind
      (moves (olderWordFuel n r)) = some (t.outerPost r) ∧
    ∀ tail k p, t.outerBranches r tail k p →
      p = ((g.cap (g.archiveTape u ts)).walkPairWord (w++tail)).olderStemCut k ∧
      (MixedArchiveIndex.mk ts ⟨w++tail,k⟩).Below (MixedArchiveIndex.mk xs ⟨w++[r],0⟩) :=
  g.frame.archiveTape_pushOuter u xs B w r j

private theorem frame_lifts (g : FossilPacketMode) {I : EscapeSite d n → Prop}
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys)) :
    g.frame.Lifts I := by
  intro xs h u b i
  obtain ⟨α,r⟩ := (g.ranked_split _).mpr ⟨side u b i xs,h u b i⟩
  exact ⟨α,(moves_rank_iff (g.normalizes (g.archiveTape u xs))).mpr r⟩

theorem archiveTape_cut_rank (g : FossilPacketMode) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys))
    (xs : List ArchiveMark) (proper : ∀ m∈xs, m.Proper) (x : ArchiveMark)
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    ∃ α, HasRankRaw (((g.cap (g.archiveTape u xs)).walkPairWord x.word).olderStemCut x.stems) α :=
  g.frame.archiveTape_cut_rank C base (g.frame_lifts side) xs proper x u B A

theorem anchor_cap_rank_of_archive (g : FossilPacketMode) {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (side : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → ∀ ys, g.SideRanks (g.archiveTape u ys))
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    anchors.Ranked (g.cap u) :=
  g.frame.anchor_cap_rank_of_archive C base (g.frame_lifts side) u B A

theorem anchors_cap_rank_of_archive {I : EscapeSite d n → Prop} (C : CopyInvariant I)
    (base : ∀ u : EscapeSite d n, EntriesBounded u.pre → I u → anchors.Ranked u)
    (u : EscapeSite d n) (B : EntriesBounded u.pre) (A : I u) :
    anchors.Ranked (anchors.cap u) :=
  anchors.anchor_cap_rank_of_archive C base (fun _ _ _ _ => trivial) u B A

end FossilPacketMode
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_popStem
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_popOuter
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_pushStem
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.archiveTape_pushOuter
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchor_cap_rank_of_archive
#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.anchors_cap_rank_of_archive
