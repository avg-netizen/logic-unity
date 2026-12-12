import LogicUnity.Lanes.AstraA6.ResetControl

/-! A terminal packet return leaves a gap immediately below its active owner.
The previous owner required by a seven-row request lies in this gap, so a
complete reset can never itself be the source of another complete reset. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

namespace EscapeSite
variable {d n : ℕ} {s t u : EscapeSite d n}

/-- A translated active suffix omits the interval between its old and new owners. -/
theorem ActiveShift.omits {a : ℕ} (h : s.ActiveShift t)
    (lo : s.h ≤ a) (hi : a < t.h) :
    ∀ r ∈ t.activeRows, a ∉ r.1 := by
  obtain ⟨k,hk,eq⟩ := h
  intro r hr ha
  rw [eq] at hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  change a ∈ q.1.map (sh s.h k) at ha
  obtain ⟨b,_,hb⟩ := List.mem_map.mp ha
  dsimp [sh] at hb
  split_ifs at hb <;> omega

/-- The last step into a terminal packet site must be a direct return:
a switch always supplies another blank packet. -/
theorem terminal_packet_direct {x y : Bool × EscapeSite d n}
    (start : Backing x.1 x.2) (path : Relation.ReflTransGen PacketStep y x)
    (stop : ¬ HasPacket y.1 y.2) :
    ∃ a : EscapeSite d n, PacketEnd y.1 a false y.2 := by
  obtain ⟨z,step,_⟩ := (Relation.ReflTransGen.cases_head path).resolve_left (by
    intro eq
    subst x
    obtain ⟨a,b,e⟩ := start
    exact stop ⟨a,⟨[],0⟩,b,e⟩)
  cases step with
  | direct e => exact ⟨_,e⟩
  | switch e j tail =>
    have b := fourBound_of_bound (beforeLastThree_bounded _ e.gap.2 (2^(j+2)-4))
    obtain ⟨a,ba,eq⟩ := tail.backing b
    exact (stop ⟨a,⟨[],0⟩,ba,eq⟩).elim

/-- A direct packet return omits a whole interval below its new owner.
The gap is three addresses longer than the returned active span. -/
theorem PacketEnd.owner_gap {five : Bool} (h : PacketEnd five s false t) {a : ℕ}
    (lo : t.h - (t.v-t.h+3) ≤ a) (hi : a < t.h) :
    ∀ r ∈ t.activeRows, a ∉ r.1 := by
  obtain ⟨u,m,_,_,margin,keep⟩ := h.caller
  apply keep.1.omits ?_ hi
  have := u.hv
  have := keep.span
  omega

/-- Every full reset inherits the final packet return's owner gap.
Archived rows below the active suffix may still mention these addresses. -/
theorem Reset.owner_gap (h : Reset t s) {a : ℕ}
    (lo : t.h - (t.v-t.h+3) ≤ a) (hi : a < t.h) :
    ∀ r ∈ t.activeRows, a ∉ r.1 := by
  obtain ⟨v,five,x,y,_,rfl,_,_,start,path,stop⟩ := h
  obtain ⟨z,last⟩ := terminal_packet_direct start path stop
  exact last.owner_gap lo hi

/-- In particular all four addresses immediately below the owner are absent. -/
theorem Reset.four_owner_gap (h : Reset t s) {a : ℕ}
    (lo : t.h-4 ≤ a) (hi : a < t.h) :
    ∀ r ∈ t.activeRows, a ∉ r.1 := by
  apply h.owner_gap ?_ hi
  have := t.hv
  omega

/-- Any old reference retained by a terminal active suffix is separated
from its current owner by more than its active span plus three. -/
theorem Reset.active_reference (h : Reset t s) {r : Row × ℕ} (hr : r ∈ t.activeRows)
    {a : ℕ} (ha : a ∈ r.1) : a + (t.v-t.h) + 3 < t.h ∨ t.h ≤ a := by
  by_cases hi : a < t.h
  · left
    by_contra! bad
    exact h.owner_gap (a:=a) (by omega) hi r hr ha
  · exact Or.inr (by omega)

/-- Every three-row cap carries its caller's owner in its first link. -/
theorem cap_previous_owner (g : FossilPacketMode) (u : EscapeSite d n) :
    ∃ r ∈ (g.cap u).activeRows, u.h ∈ r.1 := by
  rw [activeRows,cap_pre,cap_h,←u.size,Nat.add_sub_cancel,List.drop_left,u.size]
  refine ⟨escapeLink d u.h u.v,?_,by simp [escapeLink]⟩
  cases g <;> simp [front,anchorOnlyBlock]

/-- A terminal cap, if present, has a larger separation of owners than
the seven-row grammar: at least seven addresses rather than four. -/
theorem Reset.cap_gap {g : FossilPacketMode} {v : EscapeSite d n}
    (h : Reset (g.cap v) s) : v.h+7 ≤ v.v := by
  obtain ⟨r,hr,old⟩ := cap_previous_owner g v
  have bound := h.active_reference hr old
  rw [cap_h,cap_v] at bound
  have := v.hv
  omega

/-- The initial link of either seven-row front names the previous owner. -/
theorem seven_previous_owner (u : EscapeSite d n) (five : Bool) :
    ∃ r ∈ (u.seven five).activeRows, u.v ∈ r.1 := by
  rw [seven_active]
  refine ⟨escapeLink d u.v (u.v+4),?_,by simp [escapeLink]⟩
  cases five <;> simp [fourMode,front,anchorOnlyBlock]

/-- A terminal reset cannot have either seven-row shape, regardless of the
bound on the putative predecessor. -/
theorem Reset.not_seven {v : EscapeSite d n} {five : Bool}
    (h : Reset (v.seven five) s) : False := by
  obtain ⟨r,hr,old⟩ := seven_previous_owner v five
  have own := (v.seven_shape five).2.1
  exact h.four_owner_gap (a:=v.v) (by omega) (by omega) r hr old

theorem Reset.outside (h : Reset t s) : Outside t := by
  rintro ⟨v,five,rfl,_⟩
  exact h.not_seven

theorem Reset.no_next (h : Reset t s) : ¬ Reset u t := by
  rintro ⟨v,five,x,y,eq,_,_,_,_,_,_⟩
  rw [eq] at h
  exact h.not_seven

/-- This auxiliary relation has depth at most one. Its terminal anchor
obligations remain part of the full raw-rank problem. -/
theorem reset_wf : WellFounded (@Reset d n) := by
  refine ⟨fun s => Acc.intro s ?_⟩
  intro t h
  exact Acc.intro t (fun u e => (h.no_next e).elim)

/-- None of the four mode transitions in the active-suffix score test occurs. -/
theorem not_resumes (d n : ℕ) (x y : Bool) : ¬ Resumes d n x y := by
  rintro ⟨s,t,_,_,h⟩
  exact h.not_seven

/-- The score hypothesis in endReset_iff is unnecessary, and the two-reset
alternative is empty. This does not rank the surviving outside anchors. -/
theorem endReset_iff_reset (s t : EscapeSite d n) : EndReset t s ↔ Reset t s := by
  constructor
  · rintro ⟨_,h | ⟨u,a,b⟩⟩
    · exact h
    · exact (b.no_next a).elim
  · exact fun h => ⟨h.outside,Or.inl h⟩

theorem rank_iff_outside_resets (b : s.FourBound) (five : Bool) :
    anchors.Ranked (s.seven five) ↔
      ∀ t, EndReset t (s.seven five) → anchors.Ranked t := by
  rw [rank_iff_resets b five]
  exact forall_congr' fun t => by rw [endReset_iff_reset]

end EscapeSite

open EscapeSite in
theorem bo_rank_iff_outside_resets :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} {five : Bool} (u t : EscapeSite d n), SevenRequest five u →
        EndReset t (u.seven five) → anchors.Ranked t := by
  rw [bo_rank_iff_resets]
  simp only [endReset_iff_reset]

end LogicUnity.Lanes.AstraA6

