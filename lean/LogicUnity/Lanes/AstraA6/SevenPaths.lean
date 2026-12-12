import LogicUnity.Lanes.AstraA6.SevenReduction
import LogicUnity.Lanes.AstraA6.CapReturn

/-! Collect the three routes out of a seven-row request. A gap branch
may interrupt the final run or occur at its end. In either case the
side exit itself is a completed return from a pure seven-row suffix. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode

variable {d n : ℕ}

namespace EscapeSite

inductive SevenEnd : EscapeSite d n → Prop
  | finish {u t : EscapeSite d n} {five : Bool} {m : ℕ} (q : SevenRequest five u)
      (r : (fourMode five).CapReturn (u.fourCap five) m t) : SevenEnd t
  | interrupt {u t : EscapeSite d n} (q : SevenRequest true u)
      (r : gapThree.CapInterrupt (u.fourCap true) t) : SevenEnd t
  | side {u t x : EscapeSite d n} {m j : ℕ} (q : SevenRequest true u)
      (r : gapThree.CapReturn (u.fourCap true) m x) (e : x.SideExit j t) : SevenEnd t

theorem SevenRequest.front {u : EscapeSite d n} {five : Bool} (q : SevenRequest five u) :
    EntriesBounded (u.fourCap five).pre := (u.four_bound_iff five).mpr q.bound.1

theorem SideExit.pure_return {s t : EscapeSite d n} {j : ℕ} (e : s.SideExit j t)
    (B : EntriesBounded s.pre) :
    ∃ (u : EscapeSite d n) (m : ℕ), u.FourBound ∧ anchors.CapReturn (u.fourCap false) m t := by
  obtain ⟨v,_,m,_,out,_,_,_,peel⟩ := e
  exact ⟨s.beforeLastThree (2^(j+2)-4),m,
    fourBound_of_bound (s.beforeLastThree_bounded B _),v,out,peel⟩

theorem SevenEnd.returned {t : EscapeSite d n} (h : t.SevenEnd) :
    ∃ (u : EscapeSite d n) (five : Bool) (m : ℕ), u.FourBound ∧
      (fourMode five).CapReturn (u.fourCap five) m t := by
  cases h with
  | finish q r => exact ⟨_,_,_,q.bound.1,r⟩
  | interrupt q r =>
    obtain ⟨_,_,_,_,_,_,exit,lt,path,side⟩ := r
    have b := path.bounded_of_le (cap_exit exit q.front).1 lt.le
    obtain ⟨u,m,bu,e⟩ := side.pure_return b
    exact ⟨u,false,m,bu,e⟩
  | side q r e =>
    obtain ⟨u,m,bu,h⟩ := e.pure_return (r.shape q.front).1
    exact ⟨u,false,m,bu,h⟩

end EscapeSite

theorem bo_rank_iff_seven_ends :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} (t : EscapeSite d n), t.SevenEnd → anchors.Ranked t := by
  rw [bo_rank_iff_seven]
  constructor
  · intro all d n t endpt
    have peel {u : EscapeSite d n} {five : Bool} (q : EscapeSite.SevenRequest five u) :=
      ((fourMode five).anchor_cap_rank_iff_returns _ q.front).mp (all u q)
    cases endpt with
    | finish q r => exact ((fourMode _).ranked_split _).mp ((peel q).1 _ _ r) |>.2
    | interrupt q r => exact (peel q).2 _ r
    | @side u _ x m j q r e =>
      have h := ((ranked_split gapThree x).mp ((peel q).1 _ _ r)).1
      exact (x.nonminimal_rank_iff (r.shape q.front).1 j).mp (h j) _ e
  · intro all d n five u q
    apply ((fourMode five).anchor_cap_rank_iff_returns _ q.front).mpr
    constructor
    · intro m t r
      have h := all t (.finish q r)
      cases five
      · exact h
      · apply (ranked_split gapThree t).mpr
        refine ⟨?_,h⟩
        intro j
        apply (t.nonminimal_rank_iff (r.shape q.front).1 j).mpr
        exact fun _ e => all _ (.side q r e)
    · intro t r
      cases five
      · have h : anchors=gapThree := r.1; contradiction
      · exact all _ (.interrupt q r)

end LogicUnity.Lanes.AstraA6
