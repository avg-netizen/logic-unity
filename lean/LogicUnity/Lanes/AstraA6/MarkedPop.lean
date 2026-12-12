import LogicUnity.Lanes.AstraA6.FourDrain
import LogicUnity.Lanes.AstraA6.MarkedLeaf

/-! A complete four-row packet can be removed with an arbitrary
mixed payload. The direct return translates the predecessor. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}
namespace EscapeSite

/-- Return from a proper mark. Each branch gives a smaller mixed
index over a translated caller and starts the four-row drain. -/
def MarkReturn (five : Bool) (u : EscapeSite d n) (m : ArchiveMark)
    (side : Bool) (t : EscapeSite d n) : Prop :=
  let F := fourFrame five
  ∃ (z v : EscapeSite d n) (x : MixedArchiveIndex),
    (F.archivePacket u m).BareExit z ∧ EntriesBounded v.pre ∧ u.Kept v ∧
    x.Below ⟨[m],⟨[],0⟩⟩ ∧ Fall d n (z.olderStemCut 0) (F.cutAt v x) ∧
    FourDrain five u.Kept v x side t

variable {u t s : EscapeSite d n} {five side : Bool} {m : ArchiveMark}

theorem MarkReturn.leaf (h : MarkReturn five u m side t) :
    EntriesBounded t.pre ∧ (if side then five = true else u.Kept t) := by
  obtain ⟨_,_,_,_,b,a,_,_,endpt⟩ := h
  exact endpt.leaf b u.kept_copy a

theorem marked_iff_return (five : Bool) (u : EscapeSite d n) (b : EntriesBounded u.pre)
    (m : ArchiveMark) (p : m.Proper) :
    anchors.Ranked ((fourFrame five).archivePacket u m) ↔
      ∀ side t, MarkReturn five u m side t → LeafRank side t := by
  let F := fourFrame five
  apply (anchor_continuation_rank_iff_bareExit _ (F.archivePacket_bound u m b)).trans
  constructor
  · rintro all _ _ ⟨z,v,_,ex,bv,_,_,e,h⟩
    exact h.forward bv (e.forward (olderStemCut_case _ _) (all z ex))
  · intro all z ex
    apply fromMoves (z.olderStemCut_case 0)
    intro j
    rcases m with ⟨w,_|k⟩
    · have ne : w ≠ [] := p.resolve_right (by simp)
      obtain ⟨w,r,rfl⟩ := (List.eq_nil_or_concat' w).resolve_left ne
      obtain ⟨v,bv,kv,mv,br⟩ := F.archiveTape_popOuter u [] w r u.kept_copy b (.refl _) ex j
      refine ⟨_,_,mv,(outerPost_rank_iff_branches _ _).mpr ?_⟩
      intro tail k q H
      obtain ⟨rfl,lt⟩ := br tail k q H
      exact (fourDrain_iff five (x:=⟨[],⟨w++tail,k⟩⟩) u.kept_copy bv kv (by simp)).mpr
        fun _ _ h => all _ _ ⟨z,v,_,ex,bv,kv,lt,.outer j _ _ r tail k mv H,h⟩
    · obtain ⟨v,bv,kv,mv,lt⟩ := F.archiveTape_popStem u [] w k u.kept_copy b (.refl _) ex j
      refine ⟨_,_,mv,?_⟩
      exact (fourDrain_iff five (x:=⟨[],⟨w,k⟩⟩) u.kept_copy bv kv (by simp)).mpr
        fun _ _ h => all _ _ ⟨z,v,_,ex,bv,kv,lt,.stem j n mv,h⟩

def HasPacket (five : Bool) (s : EscapeSite d n) : Prop :=
  ∃ (u : EscapeSite d n) (m : ArchiveMark), EntriesBounded u.pre ∧
    s = (fourFrame five).archivePacket u m

/-- Keep the two kinds of exits distinct. The unmarked case uses
the older positive copy law. The marked case restarts a smaller cut. -/
inductive PacketEnd (five : Bool) (s : EscapeSite d n) : Bool → EscapeSite d n → Prop
  | blank {v t : EscapeSite d n} {side : Bool}
      (p : Unpack five s v) (e : AfterCap five v side t) : PacketEnd five s side t
  | marked {u t : EscapeSite d n} {m : ArchiveMark} {side : Bool}
      (b : EntriesBounded u.pre) (p : m.Proper)
      (eq : s = (fourFrame five).archivePacket u m)
      (e : MarkReturn five u m side t) : PacketEnd five s side t

theorem packet_iff_end (h : HasPacket five s) :
    anchors.Ranked s ↔ ∀ side t, PacketEnd five s side t → LeafRank side t := by
  constructor
  · intro r side t e
    cases e with
    | blank p out =>
      have base : Backing five s := by
        obtain ⟨u,_,_,b,eq,_⟩ := p
        exact ⟨u,b,eq⟩
      exact (afterCap_iff _ p.bound).mp ((backed_iff_unpack base).mp r _ p) _ _ out
    | marked b p eq out =>
      subst s
      exact (marked_iff_return _ _ b _ p).mp r _ _ out
  · intro all
    obtain ⟨u,⟨w,k⟩,b,rfl⟩ := h
    by_cases p : (ArchiveMark.mk w k).Proper
    · exact (marked_iff_return _ _ b _ p).mpr (fun _ _ e => all _ _ (.marked b p rfl e))
    · have hw : w = [] := by by_contra h; exact p (.inl h)
      have hk : k = 0 := by by_contra h; exact p (.inr (Nat.pos_of_ne_zero h))
      subst w k
      apply (backed_iff_unpack (five:=five) (s:=u.backed five) ⟨u,b,rfl⟩).mpr
      intro v p
      exact (afterCap_iff _ p.bound).mpr (fun _ _ e => all _ _ (.blank p e))

theorem PacketEnd.gap (e : PacketEnd five s true t) : five = true ∧ EntriesBounded t.pre := by
  cases e with
  | blank p out => exact out.side_case p.bound
  | marked _ _ _ h => exact ⟨h.leaf.2,h.leaf.1⟩

theorem PacketEnd.direct (e : PacketEnd five s false t) :
    EntriesBounded t.pre ∧ ∃ (u : EscapeSite d n) (m : ArchiveMark),
      EntriesBounded u.pre ∧ s = (fourFrame five).archivePacket u m ∧ u.Kept t ∧
      t.v-t.h + (4+pairWordWidth m.word+m.stems) = s.v-s.h := by
  have finish (u : EscapeSite d n) (m : ArchiveMark)
      (eq : s = (fourFrame five).archivePacket u m) (keep : u.Kept t) :
      t.v-t.h + (4+pairWordWidth m.word+m.stems) = s.v-s.h := by
    rw [keep.span,eq,ArchiveFrame.archivePacket_h,ArchiveFrame.archivePacket_v]
    rw [show (fourFrame five).width = 4 from rfl]
    have := u.hv
    omega
  cases e with
  | blank p out =>
    cases out with
    | returned h =>
      obtain ⟨bt,keep⟩ := h.leaf p.bound (kept_copy _) (.refl _)
      obtain ⟨u,_,_,b,eq,_,_,k,_⟩ := p
      have kt : u.Kept t := Kept.trans k keep
      exact ⟨bt,u,⟨[],0⟩,b,eq,kt,finish u _ eq kt⟩
  | marked b _ eq h => exact ⟨h.leaf.1,_,_,b,eq,h.leaf.2,finish _ _ eq h.leaf.2⟩

end EscapeSite
end LogicUnity.Lanes.AstraA6
