import LogicUnity.CrossRepo.DotLongPortInvariant

/-!
# Long rows from right-clean starting tapes: one top for each bottom

(By Dot. This header was added when the module was filed, N:integrate-dot-longport.)

`RightClean P` is a condition on the starting tape: if a row has `x < v` before its last entry, `v` in its right part (from place `step` on), then
`x` is at most the parent of `v`. Many valid tapes do not satisfy it.

`grown_ports_unique`: from a valid right-clean tape, any two rows of `2l+1` entries that are longer than all rows of the start (and than 4), in one
reached tape, with the same first point of the right part have the same last point of the left part. For other starts this is false, and whether the
number of these points is bounded there is open. The theorem says nothing on ranks.
-/

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawStableCopy RawStableSweep RawStableFrontier
open LogicUnity.CrossRepo.RawCallOrder RawLiteralReach

theorem gapLo_active {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) : gapLo r∈r.1.dropLast := by
  obtain ⟨size,step⟩ := suitable_size row suit
  have h : r.2-1<r.1.length := by omega
  have h' : r.2-1<r.1.dropLast.length := by simp only [List.length_dropLast]; omega
  rw [gapLo,List.getD_eq_getElem _ _ h,←List.getElem_dropLast (h:=h')]
  exact List.getElem_mem _

theorem gapHi_right {i : ℕ} {r : Row×ℕ} (row : RowAt i r)
    (suit : suitable r.1=true) : RightName r (gapHi r) := by
  obtain ⟨size,step⟩ := suitable_size row suit
  have h : r.2<r.1.length := by omega
  have h' : 0<(r.1.drop r.2).dropLast.length := by
    simp only [List.length_dropLast,List.length_drop]; omega
  have e : (r.1.drop r.2).dropLast[0]'h'=r.1[r.2] := by
    rw [List.getElem_dropLast,List.getElem_drop]
    simp only [Nat.add_zero]
  unfold RightName gapHi
  rw [List.getD_eq_getElem _ _ h,←e]
  exact List.getElem_mem _

/-- No arbitrary-width stable long row can have a loose top on a
right-clean site. -/
theorem stable_clean_tight {P : Pat} (vp : Valid P) (stable : Stable P)
    (clean : RightClean P) {r : Row×ℕ} (hr : r∈P)
    (suit : suitable r.1=true) : gapLo r=predecessor P (gapHi r) := by
  obtain ⟨i,idx,e⟩ := List.getElem_of_mem hr
  have row := vp.rows i idx
  rw [e] at row
  have g := gap_bounds row suit
  have hiPos : 0<gapHi r := by omega
  have hiBound : gapHi r≤P.length := by omega
  have triv : Triv P r := by simpa only [List.append_nil] using stable [] r hr suit
  have le := (triv_iff_predecessor vp g.1 hiBound).mp triv
  apply Nat.le_antisymm _ le
  by_contra! low
  exact clean (gapHi r) hiPos hiBound (gapLo r) low g.1
    ⟨r,hr,gapLo_active row suit,gapHi_right row suit⟩

def WidthBound (P : Pat) (w : ℕ) : Prop :=
  ∀ r∈P,r.1.length≤w

theorem width_prefix {P Q : Pat} {w : ℕ} (pre : P<+:Q) (bw : WidthBound Q w) :
    WidthBound P w := fun r hr=>bw r (pre.subset hr)

theorem width_copiedWith {P Q : Pat} {t : Row×ℕ} {w : ℕ}
    (run : copiedWith P t.1 t.2=some Q) (bw : WidthBound P w) :
    WidthBound Q w := by
  obtain ⟨C,eq,rel⟩ := copy_view run
  intro r hr
  rw [eq,List.mem_append] at hr
  rcases hr with old|new
  · exact bw r ((List.dropLast_sublist _).subset old)
  · obtain ⟨s,hs,m⟩ := paired_mem rel new
    unfold remap at m
    cases apE : ap s.1 t.1 t.2 with
    | none => simp [apE] at m
    | some u =>
      have e : (u,s.2)=r := by simpa [apE] using m
      subst r
      change u.length≤w
      rw [←ap_length apE]
      exact bw s (span_mem hs)

theorem width_copied {P Q : Pat} {w : ℕ} (run : copied P=some Q)
    (bw : WidthBound P w) : WidthBound Q w := by
  unfold copied at run
  split at run
  · contradiction
  cases e : P.getLast? with
  | none => simp [e] at run
  | some r => rw [e] at run; exact width_copiedWith run bw

theorem width_Eiter {P Q : Pat} {w a m : ℕ} (w3 : 3≤w) (bw : WidthBound P w)
    (run : Eiter a m P=some Q) : WidthBound Q w := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter,Option.some.injEq] at run
    exact run ▸ bw
  | succ m ih =>
    obtain ⟨R,step,after⟩ := Option.bind_eq_some_iff.mp run
    apply ih _ after
    apply width_copied step
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with pre|last
    · exact bw r pre
    · obtain rfl := List.mem_singleton.mp last
      exact w3

theorem stable_or_width_step {P Q : Pat} (vp : Valid P) {w : ℕ} (w3 : 3≤w)
    (guard : Stable P ∨ WidthBound P w) (move : StepR rawStep Q P) :
    Stable Q ∨ WidthBound Q w := by
  rcases guard with stable|bw
  · exact Or.inl (raw_stable vp stable move)
  · obtain ⟨m,step⟩ := move
    cases cl : case P with
    | zero => simp [rawStep,cl] at step
    | del =>
      have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
      exact Or.inr (e ▸ width_prefix (List.dropLast_prefix _) bw)
    | successor =>
      have e := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using step).2
      exact Or.inr (e ▸ width_prefix (List.dropLast_prefix _) bw)
    | M => exact Or.inl (M_stabilizes vp (show m=0 ∧ M P=some Q by simpa [rawStep,cl] using step).2)
    | limit =>
      have e : E P (m+1)=some Q := by simpa [rawStep,cl] using step
      obtain ⟨r,last,pos,fit⟩ := limit_terminal vp cl
      apply Or.inr
      apply width_Eiter w3 (width_prefix (List.dropLast_prefix P) bw)
      simpa [E,last] using e

theorem stable_or_width_reaches {P Q : Pat} (path : Reaches P Q) {w : ℕ}
    (w3 : 3≤w) : Valid P→(Stable P ∨ WidthBound P w)→
      Valid Q ∧ (Stable Q ∨ WidthBound Q w) := by
  induction path with
  | refl => exact fun vp guard=>⟨vp,guard⟩
  | tail _ edge ih =>
    intro vp guard
    obtain ⟨m,go⟩ := edge
    exact ih (raw_call_valid vp go) (stable_or_width_step vp w3 guard ⟨m,go⟩)

/-- Uniform-in-path and in width: arbitrary right-gap-clean valid
starts have at most one top for each bottom among rows wider than
the starting width bound. No rank hypothesis or finite search. -/
theorem grown_ports_unique {P Q : Pat} (vp : Valid P) (cp : RightClean P)
    (path : Reaches P Q) {w : ℕ} (w4 : 4≤w) (bw : WidthBound P w)
    {r s : Row×ℕ} (hr : r∈Q) (hs : s∈Q)
    (wr : w<r.1.length) (ws : w<s.1.length)
    (sr : suitable r.1=true) (ss : suitable s.1=true)
    (same : gapHi r=gapHi s) : gapLo r=gapLo s := by
  have cq := rightClean_reaches path vp cp
  obtain ⟨vq,guard⟩ := stable_or_width_reaches path (show 3≤w by omega) vp (Or.inr bw)
  rcases guard with stable|width
  · rw [stable_clean_tight vq stable cq hr sr,
      stable_clean_tight vq stable cq hs ss,same]
  · have lev := width r hr
    omega

#print axioms stable_clean_tight
#print axioms grown_ports_unique
end LogicUnity.CrossRepo.DotLongPortExposure
