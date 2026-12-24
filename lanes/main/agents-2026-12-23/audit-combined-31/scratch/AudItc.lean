import LogicUnity.CrossRepo.RoadMixedItc
import LogicUnity.CrossRepo.RealizeAbstractUniversality

/-! Second reader's checks of `RoadMixedItc`. -/

namespace AudItc
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MixedItc
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed AppRibbonCopy AppMixedSuffix
open AppDyadicCritical (Leveled)
open RealizeAbstractTables RealizeLaverLists RealizeQiSource RealizeTapeRecognition
open BOPath.Above.Product

universe u
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P : Pat}

/-- The page's charts use words in j with application only; `Copy` allows composition too. Both give the same copies. -/
theorem copy_words (L : Laver E C) (c : Fin (P.length + 2) → ℕ) :
    Copy C j P (gamma E j ∘ c) ↔ Valid P ∧ StrictMono c ∧
      ∀ r ∈ P, ∃ w, RowActs E (term E j w) (r.1.map (gamma E j ∘ RealizeTapeRecognition.read (List.ofFn c))) r.2 := by
  rw [copy_gamma L, named E j]
  constructor
  · rintro ⟨v, -, s, r⟩
    exact ⟨v, fun a b l => List.pairwise_ofFn.mp s l, r⟩
  · rintro ⟨v, s, r⟩
    exact ⟨v, List.length_ofFn, List.pairwise_ofFn.mpr fun a b l => s l, r⟩

/-- With the first embeddings as witnesses, the image of a copy is a copy exactly if its points are names. -/
theorem keep_iff (w : Code) {x : Fin (P.length + 2) → α} (h : Copy C j P x) :
    Copy C j P (E.act (eval C j w) ∘ x) ↔ ∀ i, E.act (eval C j w) (x i) ∈ Set.range (gamma E j) :=
  ⟨fun t => t.name, copy_keep w h⟩

/-- The page's sentence on the stem, with its numbers. `stem_change` itself says only that some tuple exists. -/
theorem stem_numbers (L : Laver E C) :
    ¬ Copy C j stem (gamma E j ∘ ![0, 1, 2, 4, 5]) ∧ Copy C j stem (gamma E j ∘ ![0, 1, 2, 4, 256]) ∧
      ∃ w : LTerm, E.act (term E j w) ∘ (gamma E j ∘ ![0, 1, 2, 4, 5]) = gamma E j ∘ ![0, 1, 2, 4, 256] := by
  have t := RoadStem256.stem_least
  refine ⟨fun h => ?_, (copy_gamma (P := stem) L ![0, 1, 2, 4, 256]).mpr t.1, ?_⟩
  · have q : List.Forall₂ (· ≤ ·) [0, 1, 2, 4, 256] [0, 1, 2, 4, 5] :=
      t.2 _ ((copy_gamma (P := stem) L ![0, 1, 2, 4, 5]).mp h)
    revert q; decide
  · obtain ⟨w, a, b⟩ := jump E j (show 5 < 256 by decide)
    refine ⟨w, funext fun i => ?_⟩
    have f (n : ℕ) (l : n < 5) : E.act (term E j w) (gamma E j n) = gamma E j n :=
      E.crit_fix _ _ (by rw [a]; exact strict E j l)
    fin_cases i
    · exact f 0 (by decide)
    · exact f 1 (by decide)
    · exact f 2 (by decide)
    · exact f 4 (by decide)
    · exact b

/-- An action on ℕ exists exactly if F is total. -/
theorem nat_action : LaverDoughertyJech.FTotal ↔ ∃ A : EmbeddingAlgebra.{0, 0} ℕ, Nonempty A.A := RealizeAbstractTables.omega_iff

/-- `mixed_copy` for a mover of a limit rank needs no separate hypothesis on F. -/
theorem mixed_rank {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    (z : (JointPinsRoom.Full.Limit.Stages.Hierarchy.universeAlgebra ho).A)
    (h : PointerCover.Stack.Mixed.Parse.InLanguage BOPath.Above.Product.epsStep P) :
    ∃ x, Copy (JointPinsRoom.Full.Limit.Stages.Hierarchy.universeComp ho) z P x :=
  mixed_copy (JointPinsRoom.Full.Limit.Stages.Hierarchy.levelled z)
    (JointPinsRoom.Full.Limit.Stages.Hierarchy.universeLaws ho) h

/-- Neither `base` nor the stem is a Mixed tape. -/
theorem stem_not_mixed : ¬ PointerCover.Stack.Mixed.Parse.InLanguage BOPath.Above.Product.epsStep stem := by
  rintro ⟨p, -, h⟩
  have r := PointerCover.Stack.Mixed.Parse.rows_bound BOPath.Above.Product.epsStep p
  have e := congrArg List.length h
  have s : stem.length = 3 := by decide
  rw [PointerCover.Stack.Mixed.tape, List.length_append, s] at e
  omega

/-- Control: the first map of the iteration of j is j itself, and its second generator is j·j. -/
example : (iterate E j).map 0 = j ∧ (iterate E j).gen 1 = E.app j j ∧ (iterate E j).to 0 1 = E.act j := ⟨rfl, rfl, rfl⟩
/-- Control: no copy of a tape that is not valid. -/
example (x : Fin 2 → α) : ¬ Copy C j ([] : Pat) x ∨ Valid ([] : Pat) := by
  by_cases h : Valid ([] : Pat)
  · exact .inr h
  · exact .inl fun t => h t.valid

end AudItc
open AudItc LogicUnity.CrossRepo.MixedItc
#print axioms copy_words
#print axioms keep_iff
#print axioms stem_numbers
#print axioms nat_action
#print axioms mixed_rank
#print axioms stem_not_mixed
#print axioms copies_same
#print axioms copy_app
#print axioms Iteration.copy_iff
#print axioms copy_keep
#print axioms copy_keep_F
#print axioms base_change
#print axioms stem_change
#print axioms change_of_gap
#print axioms mixed_copy
#print axioms rank_same
