import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtClass

/-!
# The new laws for the five families

* `three_new`: patterns of embeddings, tables and idempotents have the weaker laws, `Least` and `Clean`, because each of
  their names is a mark.
* `moved_new`, `chained_new`: both actions on patterns of resemblance have them, because the names are well-ordered; the
  gaps are 1 and `first`.
* `five_new`: with `LeastR` in place of `Least` all five families have the laws, the dilators too, for which each name
  becomes a mark. (Whether the dilators have `Least` is not examined; it is clear if each critical name is a mark.)
* `five_apart`: the laws do not say that every name becomes a mark: this fails for the patterns.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

universe u

variable (H : Leveled)

/-- If each name is a mark, all new laws hold. -/
theorem marked_new {F : Family.{u}} (T : Laws H F) (h : ∀ x, F.Marked x) : Frame H F ∧ Least F ∧ Clean F :=
  have S := ((laws_iff_frame F).mp T).1
  ⟨S,least_of_marked S h,fun _ _ x _ => h x⟩

theorem three_new (k : {k : Kind // k ≠ .dilators}) : Frame H (three H k) ∧ Least (three H k) ∧ Clean (three H k) := by
  obtain ⟨k,n⟩ := k
  refine marked_new H (four_laws H k) ?_
  cases k with
  | patterns => exact pins_marks H
  | tables => exact tables_marks H
  | idempotents => exact idempotents_marks H
  | dilators => exact (n rfl).elim

theorem shift_go (β : Ordinal.{0}) (f : ℕ → ℕ) (a : Ordinal.{0}) : shift β f a = go (fun n : ℕ => β + n) f a := by
  have M : StrictMono fun n : ℕ => β + (n : Ordinal.{0}) := fun i j l =>
    (add_lt_add_iff_left β).mpr (Nat.cast_lt.mpr l)
  rcases kinds β a with ⟨n,rfl⟩|⟨-,l⟩|⟨n,l⟩
  · rw [shift_at]; exact (go_mark M n).symm
  · rw [shift_off (fun n e => absurd l (not_lt.mpr (le_self_add.trans e.symm.le)))]
    exact (go_low M (by simpa using l)).symm
  · rw [shift_off n]; exact (go_high M fun n => (l n).le).symm

theorem moved_new {β : Ordinal.{0}} (h : β < coreBound) : Frame H (moved H h) ∧ Least (moved H h) ∧ Clean (moved H h) := by
  have V := moved_over H h
  have R : Reads (moved H h) coreBound PointedPattern.iota := ⟨V.same,V.below,V.lt,V.onto⟩
  have T := moved_frame H h
  have e : (fun n => PointedPattern.iota ((moved H h).mark n)) = fun n : ℕ => β + n := funext (moved_mark H h)
  have M : StrictMono fun n : ℕ => β + (n : Ordinal.{0}) := fun i j l =>
    (add_lt_add_iff_left β).mpr (Nat.cast_lt.mpr l)
  have g (n : ℕ) : gap (fun n : ℕ => β + (n : Ordinal.{0})) n = 1 := by
    have := gap_next M n
    rw [Nat.cast_succ,← add_assoc] at this
    exact add_right_injective _ this
  refine (classify R).mpr ⟨?_,fun c x => ?_,fun i x => ?_,T.supp_iff,T.fresh_iff⟩
  · rw [e]
    exact Rail.of_mono M (fun n => add_nat_lt h n) fun i j _ => ((g i).trans (g j).symm).le
  · rw [e,moved_act,shift_go]
  · rw [e,moved_skip,shift_go]

theorem slide_go (h : ℕ → ℕ) (a : Ordinal.{0}) : Chain.slide h a = go Chain.mark h a := by
  have g (n : ℕ) : gap Chain.mark n = Chain.first :=
    add_right_injective _ ((gap_next Chain.mark_mono n).trans (Chain.mark_succ n))
  rcases Chain.places a with l|⟨n,ρ,l,rfl⟩|l
  · rw [Chain.slide_low l,go_low Chain.mark_mono (Chain.mark_zero ▸ l)]
  · rw [Chain.slide_at n l,go_at Chain.mark_mono (by rwa [g])]
  · rw [Chain.slide_high l,go_high Chain.mark_mono l]

theorem chained_new : Frame H (Chain.chained H) ∧ Least (Chain.chained H) ∧ Clean (Chain.chained H) := by
  have V := Chain.chained_over H
  have R : Reads (Chain.chained H) coreBound PointedPattern.iota := ⟨V.same,V.below,V.lt,V.onto⟩
  have T := Chain.chained_frame H
  have e : (fun n => PointedPattern.iota ((Chain.chained H).mark n)) = Chain.mark := funext (Chain.chained_mark H)
  have g (n : ℕ) : gap Chain.mark n = Chain.first :=
    add_right_injective _ ((gap_next Chain.mark_mono n).trans (Chain.mark_succ n))
  refine (classify R).mpr ⟨?_,fun c x => ?_,fun i x => ?_,T.supp_iff,T.fresh_iff⟩
  · rw [e]
    exact Rail.of_mono Chain.mark_mono (fun n => (Chain.mark_top_lt n).trans Chain.top_core)
      fun i j _ => ((g i).trans (g j).symm).le
  · rw [e,Chain.chained_act,slide_go]
  · rw [e,Chain.chained_skip,slide_go]

/-- The four families, and the patterns with the chain of related marks. -/
noncomputable def fiveNew : Option Kind → Family.{0}
  | some k => four H k
  | none => Chain.chained H

/-- **All five families have the weaker laws and `LeastR`.** -/
theorem five_new (k : Option Kind) : Frame H (fiveNew H k) ∧ LeastR (fiveNew H k) := by
  cases k with
  | some k => exact ⟨((laws_iff_frame _).mp (four_laws H k)).1,(four_laws H k).leastR⟩
  | none => exact ⟨(chained_new H).1,Least.weaken (chained_new H).1 (chained_new H).2.1⟩

/-- But not every name becomes a mark in all of them, and not every name of the patterns becomes a mark or stays. -/
theorem five_apart : (¬ ∀ k, Laws H (fiveNew H k)) ∧ ¬ ∀ k, (fiveNew H k).Split :=
  ⟨fun h => Chain.chained_not_split fun x => Or.inl ((h none).reached x),fun h => Chain.chained_not_split (h none)⟩

end LogicUnity.CrossRepo.MainTrack
