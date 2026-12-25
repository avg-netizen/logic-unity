import LogicUnity.CrossRepo.RoadPatMatHun
import LogicUnity.CrossRepo.RoadPatMatVal

/-!
# Hunter's standard Bashicu matrices: the well-order and its parts by rows

* **`stdHun N`**: the standard matrices with N rows (`Std N`, order `StdLt N`) and the members of Hunter's set with at most N rows (order `HunLt N`) are isomorphic, by `strip`. **`type_hun`**: so they have the same order type.
* **`hunAll_wo`**: Hunter's whole set is well-ordered by `HunAll`.
* **`type_eq_typein`**: the part with at most N rows is the initial segment below (0…0)(1…1) with N + 1 rows. `type_mono`: so the types grow strictly with N.
* **`type_all`**: the type of the whole set is the supremum over N of the types of `Std N`. **`type_all_le`**: it is at most the supremum of `canonicalAnswer N`, the order types of the pure patterns of resemblance of order N.
-/

namespace LogicUnity.CrossRepo.PatMat

open Relation Ordinal
open Proofs.N61 (canonicalAnswer)

/-- Hunter's order on his set. -/
def HunAll (X Y : {X : Arr // Hun X}) : Prop := HLt X.1 Y.1
/-- Hunter's order on the members with at most N rows. -/
def HunLt (N : ℕ) (X Y : {X : Arr // Hun X ∧ X.1 ≤ N}) : Prop := HLt X.1 Y.1

/-- **The standard matrices with N rows are the members of Hunter's set with at most N rows, with the order.** -/
noncomputable def stdHun (N : ℕ) : StdLt N ≃r HunLt N where
  toEquiv := Equiv.ofBijective (fun A => ⟨strip A.1, hun_rows.mpr ⟨A.1, A.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (strip_inj (congrArg Subtype.val h)), fun X => by
      obtain ⟨A, h1, h2⟩ := hun_rows.mp X.2
      exact ⟨⟨A, h1⟩, Subtype.ext h2⟩⟩
  map_rel_iff' := hlt_strip

/-- Two members of Hunter's set are equal, or one is reached from the other. -/
theorem hun_total {X Y : Arr} (hX : Hun X) (hY : Hun Y) : HLt X Y ∨ X = Y ∨ HLt Y X := by
  obtain ⟨N, l1, l2⟩ : ∃ N, X.1 ≤ N ∧ Y.1 ≤ N := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨A, a1, rfl⟩ := hun_rows.mp ⟨hX, l1⟩
  obtain ⟨B, b1, rfl⟩ := hun_rows.mp ⟨hY, l2⟩
  rw [hlt_strip, hlt_strip]
  exact (std_total a1 b1).imp id (Or.imp (congrArg strip) id)
/-- **Hunter's whole set is well-ordered.** -/
instance hunAll_wo : IsWellOrder _ HunAll where
  wf := by
    have ac (N : ℕ) (A : Mx N) : Acc HLt (strip A) := by
      induction A using (lt_wf N).induction with
      | _ A ih =>
        refine ⟨_, fun X h => ?_⟩
        obtain ⟨B, h1, rfl⟩ := hlt_back h rfl
        exact ih B h1
    exact ⟨fun X => InvImage.accessible Subtype.val (X.2.strip ▸ ac _ X.1.2)⟩
  trichotomous := fun X Y h h' => by
    rcases hun_total X.2 Y.2 with c | c | c
    · exact absurd c h
    · exact Subtype.ext c
    · exact absurd c h'
instance hunLt_wo (N : ℕ) : IsWellOrder _ (HunLt N) := (stdHun N).symm.toRelEmbedding.isWellOrder

/-- **The type of the standard matrices with N rows is that of Hunter's matrices with at most N rows.** -/
theorem type_hun (N : ℕ) : type (HunLt N) = type (StdLt N) := (stdHun N).symm.ordinalType_congr

/-- (0…0)(1…1) with N rows, as a member of Hunter's set. -/
def hseed (N : ℕ) : {X : Arr // Hun X} := ⟨⟨N, seed N⟩, .seed N⟩
/-- **The members with at most N rows are the initial segment below (0…0)(1…1) with N + 1 rows.** -/
theorem type_eq_typein (N : ℕ) : type (StdLt N) = typein HunAll (hseed (N + 1)) := by
  rw [← type_hun, ← type_subrel]
  refine RelIso.ordinalType_congr ⟨⟨fun X => ⟨⟨X.1, X.2.1⟩, (hun_le_iff X.2.1).mp X.2.2⟩, fun X => ⟨X.1.1, X.1.2, (hun_le_iff X.1.2).mpr X.2⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
theorem seed_lt {N M : ℕ} (h : N < M) : HunAll (hseed N) (hseed M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact (hun_le_iff (N := N + d) (.seed N)).mp (Nat.le_add_right N d)
/-- One row more gives a longer order. -/
theorem type_mono {N M : ℕ} (h : N < M) : type (StdLt N) < type (StdLt M) := by
  rw [type_eq_typein, type_eq_typein, typein_lt_typein]; exact seed_lt (by omega)
/-- **The type of Hunter's whole set is the supremum of the types for N rows.** -/
theorem type_all : type HunAll = ⨆ N, type (StdLt N) := by
  refine le_antisymm (le_of_forall_lt fun o h => ?_) (Ordinal.iSup_le fun N => ?_)
  · obtain ⟨X, rfl⟩ := typein_surj HunAll h
    have l : typein HunAll X < typein HunAll (hseed (X.1.1 + 1)) := (typein_lt_typein _).mpr ((hun_le_iff X.2).mp le_rfl)
    rw [← type_eq_typein] at l
    exact l.trans_le (Ordinal.le_iSup _ _)
  · rw [type_eq_typein]; exact (typein_lt_type _ _).le
/-- **The type of Hunter's whole set is at most the supremum of the types of the patterns of order N.** -/
theorem type_all_le : type HunAll ≤ ⨆ N, canonicalAnswer N := by
  rw [type_all]
  exact Ordinal.iSup_le fun N => (type_std_le N).trans (Ordinal.le_iSup _ _)

end LogicUnity.CrossRepo.PatMat
