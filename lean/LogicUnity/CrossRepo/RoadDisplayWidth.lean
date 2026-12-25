import LogicUnity.CrossRepo.RoadRankBNarrow
import LogicUnity.CrossRepo.RawShortRanked

/-!
# One display with `n + 1` points ranks all valid tapes of width at most `n`

`HasDisplay n`: some image system on the ordinals has `n + 1` points on which all its facts
hold.  `WidthRanked n`: every valid tape whose rows have length at most `n` has a rank; the
number of rows is not bounded.

* `ranked_of_display`: `HasDisplay n → WidthRanked n`.
* `available_iff`: the hypothesis `Bare.Available` is `HasDisplay n` for every `n`.
* `width_four`: `WidthRanked 4` without a hypothesis.
* `Converse n`: the open converse `WidthRanked n → HasDisplay n`.  For `n ≤ 4` it is the same as
  `HasDisplay n` (`converse_four`).
-/

namespace LogicUnity.CrossRepo.DisplayWidth
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder RawMacroLeaves ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.BOPath.Interval
private abbrev O := Ordinal.{0}
open BOPath.Projection (calls)

variable {n k : ℕ} {P : Pat}

/-- Some image system on the ordinals has a display with `n + 1` points. -/
def HasDisplay (n : ℕ) : Prop := ∃ (T : ImageSys O) (v : Fin (n+1) → O), Displays T v

/-- Every valid tape of width at most `n` has a rank. -/
def WidthRanked (n : ℕ) : Prop := ∀ P, Valid P → (∀ r ∈ P, r.1.length ≤ n) → Ranked P

theorem available_iff : Bare.Available ↔ ∀ n, HasDisplay n := Iff.rfl

theorem HasDisplay.mono (h : HasDisplay n) (l : k ≤ n) : HasDisplay k := by
  obtain ⟨T,v,d⟩ := h
  exact ⟨T,_,d.select (f:=Fin.castLE (Nat.succ_le_succ l)) fun _ _ e => e⟩

theorem WidthRanked.mono (h : WidthRanked n) (l : k ≤ n) : WidthRanked k :=
  fun P v w => h P v fun r m => (w r m).trans l

theorem width_ge (v : Valid P) (w : ∀ r ∈ P, r.1.length ≤ n) : 4 ≤ n :=
  w ([0,1,2,3],1) (v.1.subset (by simp [base]))

/-- **One display with `n + 1` points gives a rank to every valid tape of width at most `n`.** -/
theorem ranked_of_display (h : HasDisplay n) : WidthRanked n := by
  intro P v w
  obtain ⟨T,_,d⟩ := h
  obtain ⟨_,c,_⟩ := RoadRankB.narrow_cert d (by have := width_ge v w; omega) v w
  exact ranked_of_imageCert T v c

/-- With the bound: rank and call height lie below the first point of the display. -/
theorem rank_below {T : ImageSys O} {v : Fin (n+1) → O} (d : Displays T v) (p : Valid P)
    (w : ∀ r ∈ P, r.1.length ≤ n) : ∃ a, HasRankRaw P a ∧ a ≤ calls P ∧ calls P < v 0 := by
  obtain ⟨a,r⟩ := ranked_of_display ⟨T,v,d⟩ P p w
  exact ⟨a,r,BOPath.Projection.rank_le_calls r,
    RoadRankB.narrow_calls d (by have := width_ge p w; omega) p w⟩

/-- Width four needs no hypothesis. -/
theorem width_four : WidthRanked 4 := fun P v w =>
  RawShortRanked.short_prefix_ranked P v fun r m => w r (List.dropLast_subset _ m)

/-- The converse question at width `n`. -/
def Converse (n : ℕ) : Prop := WidthRanked n → HasDisplay n

theorem converse_iff : Converse n ↔ (WidthRanked n ↔ HasDisplay n) :=
  ⟨fun h => ⟨h,ranked_of_display⟩,fun h => h.mp⟩

/-- Up to width four the converse asks for the display itself. -/
theorem converse_four (l : n ≤ 4) : Converse n ↔ HasDisplay n :=
  ⟨fun h => h (width_four.mono l),fun h _ => h⟩

end LogicUnity.CrossRepo.DisplayWidth

#print axioms LogicUnity.CrossRepo.DisplayWidth.ranked_of_display
#print axioms LogicUnity.CrossRepo.DisplayWidth.rank_below
#print axioms LogicUnity.CrossRepo.DisplayWidth.converse_four
