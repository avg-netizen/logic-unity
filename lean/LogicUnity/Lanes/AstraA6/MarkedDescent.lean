import LogicUnity.Lanes.AstraA6.MarkedPop

/-! Well-founded removal of mixed four-row packets, including both
the original unmarked packets and a switch to a pure side request. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

inductive PacketStep : Bool × EscapeSite d n → Bool × EscapeSite d n → Prop
  | direct {five : Bool} {s t : EscapeSite d n} (e : PacketEnd five s false t) :
      PacketStep (five,t) (five,s)
  | switch {s a t : EscapeSite d n} (e : PacketEnd true s true a) (j : ℕ)
      (tail : (a.beforeLastThree (2^(j+2)-4)).Stage false false t) :
      PacketStep (false,t) (true,s)

variable {s t : EscapeSite d n} {five side : Bool} {x y : Bool × EscapeSite d n}

theorem PacketEnd.source (p : PacketEnd five s side t) : HasPacket five s := by
  cases p with
  | blank e _ =>
    obtain ⟨u,_,_,b,eq,_⟩ := e
    exact ⟨u,⟨[],0⟩,b,eq⟩
  | marked b _ eq _ => exact ⟨_,_,b,eq⟩

theorem packetStep_iff (h : HasPacket five s) :
    anchors.Ranked s ↔ ∀ y, PacketStep y (five,s) → anchors.Ranked y.2 := by
  rw [packet_iff_end h]
  constructor
  · intro all y e
    cases e with
    | direct p => exact all _ _ p
    | @switch s a t e j tail =>
      have b := fourBound_of_bound (a.beforeLastThree_bounded e.gap.2 (2^(j+2)-4))
      exact (seven_iff_stage b false).mp ((side_iff_seven a).mp (all _ _ e) j) _ _ tail
  · rintro all (_|_) a e
    · exact all _ (.direct e)
    · obtain ⟨rfl,b⟩ := e.gap
      apply (side_iff_seven a).mpr
      intro j
      have bound := fourBound_of_bound (a.beforeLastThree_bounded b (2^(j+2)-4))
      apply (seven_iff_stage bound false).mpr
      rintro (_|_) t tail
      · exact all _ (.switch e j tail)
      · exact False.elim (Bool.false_ne_true (tail.side_case bound).1)

theorem PacketStep.cost (h : PacketStep y x) :
    EntriesBounded y.2.pre ∧ HasPacket x.1 x.2 ∧
    ((y.1 = x.1 ∧ ∃ (u : EscapeSite d n) (m : ArchiveMark),
      EntriesBounded u.pre ∧ x.2 = (fourFrame x.1).archivePacket u m ∧ u.Kept y.2 ∧
      y.2.v-y.2.h + (4+pairWordWidth m.word+m.stems) = x.2.v-x.2.h) ∨
      (x.1 = true ∧ y.1 = false ∧ Backing false y.2)) := by
  cases h with
  | direct e => exact ⟨e.direct.1,e.source,.inl ⟨rfl,e.direct.2⟩⟩
  | switch e j tail =>
    have b := fourBound_of_bound (beforeLastThree_bounded _ e.gap.2 (2^(j+2)-4))
    exact ⟨(tail.released b).1,e.source,.inr ⟨rfl,rfl,tail.backing b⟩⟩

theorem PacketStep.decreases (h : PacketStep y x) :
    Prod.Lex (· < ·) (· < ·) (backMeasure y) (backMeasure x) := by
  rcases h.cost.2.2 with ⟨eq,_,_,_,_,_,width⟩|⟨a,b,_⟩
  · unfold backMeasure
    rw [eq]
    exact .right _ (by omega)
  · simp [backMeasure,Prod.lex_def,a,b]

theorem packetStep_wf : WellFounded (@PacketStep d n) :=
  Subrelation.wf (fun p => PacketStep.decreases p)
    (InvImage.wf backMeasure (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem rank_iff_packet_leaves (x : Bool × EscapeSite d n) :
    anchors.Ranked x.2 ↔ ∀ y, Relation.ReflTransGen PacketStep y x →
      ¬ HasPacket y.1 y.2 → anchors.Ranked y.2 := by
  constructor
  · intro r y path _
    induction path with
    | refl => exact r
    | tail _ step ih => exact ih ((packetStep_iff step.cost.2.1).mp r _ step)
  · induction x using packetStep_wf.induction with
    | h x ih =>
      intro all
      by_cases b : HasPacket x.1 x.2
      · exact (packetStep_iff b).mpr (fun z step =>
          ih z step fun y path => all y (path.tail step))
      · exact all x .refl b

def PacketLeaf (y : Bool × EscapeSite d n) : Prop :=
  ¬ HasPacket y.1 y.2 ∧ ∃ x : Bool × EscapeSite d n, BackLeaf x ∧
    Relation.ReflTransGen PacketStep y x

theorem PacketLeaf.last (h : PacketLeaf y) :
    EntriesBounded y.2.pre ∧ ∃ s : EscapeSite d n, PacketStep y (y.1,s) ∧
      y.2.v-y.2.h+4 ≤ s.v-s.h := by
  obtain ⟨stop,x,start,path⟩ := h
  obtain ⟨z,step,_⟩ := (Relation.ReflTransGen.cases_head path).resolve_left (by
    intro eq
    subst x
    obtain ⟨a,b,e⟩ := start.unit
    exact stop ⟨a,_,b,e⟩)
  refine ⟨step.cost.1,z.2,?_⟩
  rcases step.cost.2.2 with ⟨eq,_,_,_,_,_,w⟩|⟨_,pure,b⟩
  · rw [eq]
    exact ⟨step,by omega⟩
  · obtain ⟨a,ba,e⟩ := b
    apply False.elim
    apply stop
    rw [pure]
    exact ⟨a,⟨[],0⟩,ba,e⟩

end EscapeSite

open EscapeSite in
theorem bo_rank_iff_packet_leaves :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} (y : Bool × EscapeSite d n), PacketLeaf y → anchors.Ranked y.2 := by
  rw [bo_rank_iff_back_leaves]
  constructor
  · rintro all d n y ⟨stop,x,start,path⟩
    exact (rank_iff_packet_leaves x).mp (all _ start) _ path stop
  · intro all d n x h
    exact (rank_iff_packet_leaves x).mpr fun y path stop => all y ⟨stop,x,h,path⟩

end LogicUnity.Lanes.AstraA6
