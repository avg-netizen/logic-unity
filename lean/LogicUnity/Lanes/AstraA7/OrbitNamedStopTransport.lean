import LogicUnity.Lanes.AstraA7.OrbitRootedIntervals

/-! A wide read needs no list of predicted completions.
Preserving the named older predecessor edges implies all
its external stops at once, even for an arbitrarily large
donor that reuses the same older names many times. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l : Site} {B : List ℕ} {U Z D : Pat} {t : R}

/-- A weak predecessor inequality is enough; equality is
what the rooted-stack interpreter provides. -/
def NamedStops (t : R) (Z : Pat) (keys : List ℕ) : Prop :=
  ∀ x∈keys, Admitted t (predecessor Z x) ∧
    predecessor Z (CapMap t x) ≤ CapMap t (predecessor Z x)

theorem external_from_named_stops
    (pre : U++D<+:Z)
    (v : Valid (Z++[t])) (s : Stable Z)
    (whereAt : cutLo t=U.length+1) (i3 : 3 ≤ cutLo t)
    (fit : AdmittedBody t D) (shape : StackPortable l B (cutLo t) D)
    (high : ∀ r∈D,suitable r.1=true → l.c ≤ gapHi r)
    (ok : NamedStops t Z (l.c::B)) :
    ExternalStops t Z D := by
  intro r mem su ext
  have past : r∈Z := pre.sublist.subset (List.mem_append_right U mem)
  have zn : 2 ≤ Z.length := by have := pre.length_le; simp only [List.length_append] at this;omega
  have vz := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) zn) (List.prefix_append ..)
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem past
  have atRow : RowAt (j+1) r := e ▸ vz.rows j hj
  have bounds := gap_bounds atRow su
  have hiMem : gapHi r∈r.1 := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by have := atRow.step_fits;omega)]
    exact List.getElem_mem ..
  have loMem : gapLo r∈r.1 := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by have := atRow.step_fits;omega)]
    exact List.getElem_mem ..
  have key : gapHi r∈l.c::B := by
    have ar := l.ord
    have gh := high _ mem su
    rcases shape _ mem _ hiMem with a|a|a|a|a|a
    · omega
    · omega
    · omega
    · simp [a]
    · exact List.mem_cons_of_mem _ a
    · omega
  obtain ⟨fitPrev,matchPrev⟩ := ok _ key
  have prev_le : predecessor Z (gapHi r) ≤ gapLo r :=
    (triv_iff_predecessor vz bounds.1 (by omega)).mp (by
      simpa only [List.append_nil] using s [] r past su)
  have bounded := (cuts (rowAt_last v)).1.le
  have ft : Admitted t (cutLo t) := ⟨bounded,.inr (.inr le_rfl)⟩
  have image : CapMap t (gapHi r)<Z.length+1 := by
    rw [←(table_tail (rowAt_last v)).1]
    exact apEntry_strict (rowAt_last v).increasing (rowAt_last v).step_pos (rowAt_last v).step_fits
      ext (actual_table_entry (fit _ mem _ hiMem)) (actual_table_entry ft)
  have copyPred : predecessor (Z++tr (CapMap t) D) (CapMap t (gapHi r)) =
      predecessor Z (CapMap t (gapHi r)) := by
    unfold predecessor
    have pos : 0<CapMap t (gapHi r) := by
      have ge : CapMap t (gapLo r) < CapMap t (gapHi r) :=
        apEntry_strict (rowAt_last v).increasing (rowAt_last v).step_pos (rowAt_last v).step_fits
          bounds.1 (actual_table_entry (fit _ mem _ loMem)) (actual_table_entry (fit _ mem _ hiMem))
      omega
    rw [List.getD_append _ _ _ _ (by omega)]
  rw [copyPred]
  exact matchPrev.trans (table_mono_on (rowAt_last v) fitPrev (fit _ mem _ loMem) prev_le)

#print axioms external_from_named_stops
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
