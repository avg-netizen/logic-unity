import LogicUnity.Lanes.AstraA6.ReleasedAnchor

/-! A nonminimal choice switches permanently to the pure reduction
during this stage. There are no residual tape or side rank conditions. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
variable {d n : ℕ}

namespace EscapeSite

/-- A direct stage or a single switch to a pure seven-row request. -/
inductive Released (u : EscapeSite d n) (five : Bool) (t : EscapeSite d n) : Prop
  | direct (h : u.Stage five false t)
  | switch {a : EscapeSite d n} (h : u.Stage five true a) (j : ℕ)
      (tail : (a.beforeLastThree (2^(j+2)-4)).Stage false false t)

variable {u t : EscapeSite d n} {five : Bool}

theorem seven_iff_released (b : u.FourBound) (five : Bool) :
    anchors.Ranked (u.seven five) ↔ ∀ t, u.Released five t → anchors.Ranked t := by
  rw [seven_iff_stage b]
  constructor
  · intro all t e
    cases e with
    | direct h => exact all false _ h
    | @switch a h j tail =>
      have bound := fourBound_of_bound (a.beforeLastThree_bounded (h.side_case b).2 (2^(j+2)-4))
      have rank := (side_iff_seven a).mp (all true a h) j
      exact (seven_iff_stage bound false).mp rank false _ tail
  · rintro all (_|_) a h
    · exact all _ (.direct h)
    · apply (side_iff_seven a).mpr
      intro j
      have bound := fourBound_of_bound (a.beforeLastThree_bounded (h.side_case b).2 (2^(j+2)-4))
      apply (seven_iff_stage bound false).mpr
      rintro (_|_) t tail
      · exact all _ (.switch h j tail)
      · exact False.elim (Bool.false_ne_true (tail.side_case bound).1)

theorem Released.source (h : u.Released five t) (b : u.FourBound) :
    ∃ (w : EscapeSite d n) (mode : Bool), u.pre <+: w.pre ∧ w.FourBound ∧
      (w = u ∧ mode = five ∨ five = true ∧ mode = false) ∧ w.Stage mode false t := by
  cases h with
  | direct e => exact ⟨u,five,List.prefix_refl _,b,.inl ⟨rfl,rfl⟩,e⟩
  | @switch a e j tail =>
    have keep (s : EscapeSite d n) (k : ℕ) : s.pre <+: (s.beforeLastThree k).pre := by
      induction k generalizing s with
      | zero => exact List.prefix_refl _
      | succ k ih =>
        apply List.IsPrefix.trans _ (ih (s.advanceAnchor (k+4)))
        simp only [advanceAnchor,anchorPrefix,List.append_assoc]
        exact List.prefix_append ..
    obtain ⟨mode,ba⟩ := e.side_case b
    exact ⟨_,false,(e.carries b).trans (keep a _),fourBound_of_bound (a.beforeLastThree_bounded ba _),
      .inr ⟨mode,rfl⟩,tail⟩

theorem Released.boundary (h : u.Released five t) (b : u.FourBound) :
    EntriesBounded t.pre ∧ Stable (t.pre.take (t.h-1)) ∧ EntriesBounded (t.pre.take (t.h-1)) ∧
      u.pre <+: t.pre.take (t.h-1) ∧ u.v + 14 ≤ t.h ∧ 12 ≤ t.v-t.h ∧
      (five = false → u.v-u.h+11 ≤ t.v-t.h) := by
  obtain ⟨w,mode,uw,bw,kind,st⟩ := h.source b
  obtain ⟨bt,stable,cut,s,v,r,ws,_,_,vt,_,low,high,span⟩ := st.released bw
  have sv : s.pre <+: v.pre := by
    obtain ⟨_,_,_,_,_,sub,_⟩ := r
    rw [fourCap_pre] at sub
    exact (List.prefix_append ..).trans sub
  have := uw.length_le
  have := u.size
  have := w.size
  have := w.hv
  refine ⟨bt,stable,cut,uw.trans (ws.trans (sv.trans vt)),by omega,by omega,?_⟩
  intro pure
  rcases kind with ⟨rfl,_⟩|⟨h,_⟩
  · omega
  · exact False.elim (Bool.false_ne_true (pure.symm.trans h))

def ReleaseTarget (t : EscapeSite d n) : Prop :=
  ∃ (u : EscapeSite d n) (five : Bool), SevenRequest five u ∧ u.Released five t

end EscapeSite

theorem bo_rank_iff_released :
    (∃ a, HasRankRaw Named.bo a) ↔
      ∀ {d n : ℕ} (t : EscapeSite d n), t.ReleaseTarget → anchors.Ranked t := by
  rw [bo_rank_iff_seven]
  constructor
  · rintro all d n t ⟨u,five,q,h⟩
    exact (EscapeSite.seven_iff_released q.bound.1 five).mp (all _ q) _ h
  · intro all d n five u q
    exact (EscapeSite.seven_iff_released q.bound.1 five).mpr
      fun t h => all t ⟨u,five,q,h⟩

end LogicUnity.Lanes.AstraA6
