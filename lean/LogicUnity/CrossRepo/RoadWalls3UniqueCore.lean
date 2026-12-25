import LogicUnity.CrossRepo.RoadWalls3Unique

/-!
# Consequences of the uniqueness of minimal coverings for order 3

* `unique_three`: two minimal coverings of a finite set of ordinals in pure R₃ agree;
* `isoCopy_three`: every finite set has an isomorphic copy that lies pointwise below all its coverings (Carlson's theorem for order 3);
* `isominimal_iff_tight`: if no covering makes a finite set smaller, then every covering lies above it;
* `core_eq_isoCore`: the core is the union of the isominimal sets;
* `pattern_least`: every pattern of order 3 has exactly one isominimal set of its form, the pointwise least covering;
* `pattern_least_rows`: this set is also the least covering for the rows one to three of every pure Rₙ, `n ≥ 3`, with the same relations there.
-/

namespace LogicUnity.CrossRepo.RoadWalls3Unique

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 RoadWallsDef RoadWalls3Patterns
open RnGeneralCoreHierarchy Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3Values Walls3OpusCoveringReflection

section Sets
variable {R : Rows} {U : Finset Ordinal.{0}}

/-- The points of `U` in order. -/
noncomputable def pt (U : Finset O) : Fin U.card ≃o U := U.orderIsoOfFin rfl

/-- The rows of a finite set. -/
def rowsOn (R : Rows) (U : Finset O) : RoadWalls3Patterns.Rel (Fin U.card) := fun k i j => R k (pt U i).1 (pt U j).1

lemma laws_rowsOn (h : presents (· ≤ 3) false R) (U : Finset O) : Laws (rowsOn R U) where
  le r := (pt U).le_iff_le.1 (presented_row_le h (show 1 ≤ 3 by decide) r)
  bet a b r := rowOne_between h (by decide) ((pt U).monotone a) ((pt U).monotone b) r
  resp k1 k3 _ _ _ a r s := R3FirstLaws.row_succ_respects h k1 (show _ ≤ 3 by omega) k3 ((pt U).monotone a) r s

lemma row3_rowsOn (h : presents (· ≤ 3) false R) (U : Finset O) : Row3 (rowsOn R U) :=
  have := row3_of_presents h
  { refl := fun k1 k3 x => Row3.refl k1 k3 (pt U x).1
    tr := fun k1 k3 _ _ _ r s => Row3.tr (T := R) k1 k3 r s
    dn := fun k1 kl l3 _ _ r => Row3.dn (T := R) k1 kl l3 r }

lemma cov_iff {f : O → O} : Cov (rowsOn R U) R (fun i => f (pt U i)) ↔ IsCoveringN R 3 U f := by
  refine ⟨fun c => ⟨fun x hx y hy l => ?_, fun x hx y hy k k1 k3 r => ?_⟩, fun c => ⟨fun i j l => c.1 _ (pt U i).2 _ (pt U j).2 ((pt U).strictMono l),
    fun i j k k1 k3 r => c.2 _ (pt U i).2 _ (pt U j).2 k k1 k3 r⟩⟩
  · simpa using c.1 ((pt U).symm.strictMono (show (⟨x, hx⟩ : U) < ⟨y, hy⟩ from l))
  · simpa using c.2 ((pt U).symm ⟨x, hx⟩) ((pt U).symm ⟨y, hy⟩) k k1 k3 (by simpa [rowsOn] using r)

/-- Every finite set of ordinals has a pointwise least covering in pure R₃. -/
theorem least_three (h : presents (· ≤ 3) false R) : EveryFinsetHasPointwiseLeastCovN R 3 := by
  intro U
  have := row3_rowsOn h U
  have := row3_of_presents h
  obtain ⟨f, hf, le⟩ := least (laws_rowsOn h U) h le_rfl (cov_iff.2 (isCoveringN_id (rows := R) (n := 3) U))
  let f' : O → O := fun x => if hx : x ∈ U then f ((pt U).symm ⟨x, hx⟩) else 0
  have e : (fun i => f' (pt U i)) = f := funext fun x => by simp [f']
  refine ⟨f', cov_iff.1 (by rwa [e]), fun g hg x hx => ?_⟩
  simpa [f', hx] using le _ (cov_iff.2 hg) ((pt U).symm ⟨x, hx⟩)

/-- **Two minimal coverings of a finite set agree.** -/
theorem unique_three (h : presents (· ≤ 3) false R) {f g : O → O} (mf : Minimal R 3 U f) (mg : Minimal R 3 U g) : ∀ x ∈ U, f x = g x := by
  obtain ⟨e, he, le⟩ := least_three h U
  intro x hx
  exact ((mf.2 e he (le f mf.1) x hx).antisymm (le f mf.1 x hx)).trans ((le g mg.1 x hx).antisymm (mg.2 e he (le g mg.1) x hx))

/-- **Every finite set has an isomorphic copy that lies below all its coverings.** -/
theorem isoCopy_three (h : presents (· ≤ 3) false R) : EveryFinsetHasIsoCopyN R 3 :=
  (isoCopy_iff_unique_three h).2 fun _ _ _ mf mg => unique_three h mf mg

/-- If no covering makes `U` smaller, every covering lies above `U`. -/
theorem isominimal_iff_tight (h : presents (· ≤ 3) false R) : IsominimalN R 3 U ↔ Minimal R 3 U id := by
  refine ⟨fun m => ⟨isCoveringN_id U, fun g hg _ => m g hg⟩, fun m f hf x hx => ?_⟩
  obtain ⟨e, he, le⟩ := least_three h U
  exact (m.2 e he (le id (isCoveringN_id U)) x hx).trans (le f hf x hx)

/-- **The core is the union of the isominimal sets.** -/
theorem core_eq_isoCore (h : presents (· ≤ 3) false R) : sourceCore 3 false R = IsoCoreN R 3 := by
  ext a
  rw [(exact_three h).mem_sourceCore_iff h]
  exact exists_congr fun U => and_congr_right fun _ => (isominimal_iff_tight h).symm

end Sets

/-- **Every pattern of order 3 has a least realization**: an increasing map with exactly the relations of the pattern, below every
covering of the pattern and below the supremum of the core. -/
theorem pattern_least {R : Rows} (h : presents (· ≤ 3) false R) {c : ℕ} (hc : pattern 3 c) : ∃ f : Fin (size c) → O, StrictMono f ∧
    (∀ k ≤ 3, ∀ i j, R k (f i) (f j) ↔ rel c k i j) ∧ (∀ i, f i < coreBoundN 3) ∧ ∀ e, covers R 3 c e → ∀ i, f i ≤ e i := by
  obtain ⟨f, h1, h2, h3, h4⟩ := pattern_occurs h hc
  have := row3_rows hc
  have := row3_of_presents h
  have cv : ∀ {e : Fin (size c) → O}, covers R 3 c e → Cov (rows c) R e := fun he => ⟨he.1, fun i j k _ k3 r => he.2 k k3 i j r⟩
  obtain ⟨e, he, le⟩ := least (laws_rows hc) h le_rfl (cv ⟨h1, fun k k3 i j r => (h2 k k3 i j).2 r⟩)
  have : e = f := h3 e ⟨he.1, fun k k3 i j r => by
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · rw [h.1, he.1.le_iff_le]; simpa [rel] using r
    · exact he.2 i j k k1 k3 r⟩ (le f (cv ⟨h1, fun k k3 i j r => (h2 k k3 i j).2 r⟩))
  subst this
  exact ⟨e, h1, h2, h4, fun e' he' => le e' (cv he')⟩

/-- **The rows one to three in pure Rₙ, `n ≥ 3`**: a pattern of order 3 has the same least covering for them as in R₃, and it adds no relation of
these rows. (Nothing is said on the rows from four on.) -/
theorem pattern_least_rows {c : ℕ} (hc : pattern 3 c) : ∃ f : Fin (size c) → O, StrictMono f ∧ (∀ i, f i < coreBoundN 3) ∧
    ∀ (n : ℕ) (R : Rows), 3 ≤ n → presents (· ≤ n) false R →
      (∀ k ≤ 3, ∀ i j, R k (f i) (f j) ↔ rel c k i j) ∧ ∀ e, covers R 3 c e → ∀ i, f i ≤ e i := by
  have hS := presents_canon (· ≤ 3) false
  obtain ⟨f, h1, h2, h3, h4⟩ := pattern_least hS hc
  refine ⟨f, h1, h3, fun n R n3 h => ?_⟩
  have ag : ∀ k ≤ 3, ∀ x y, y < coreBoundN 3 → (R k x y ↔ canon (· ≤ 3) false k x y) := fun k k3 x y hy =>
    (all_row_coreAgreement_N h (by decide) (fun r _ hr => (hr.trans n3 : r ≤ n)) y hy.le k k3 x).1
  have rowsR : ∀ k ≤ 3, ∀ i j, R k (f i) (f j) ↔ rel c k i j := fun k k3 i j => (ag k k3 _ _ (h3 j)).trans (h2 k k3 i j)
  refine ⟨rowsR, fun e he i => ?_⟩
  have := row3_rows hc
  have : Row3 R := {
    refl := fun k1 k3 x => RnHardWall.rows_refl_of_allowed h k1 (show _ ≤ n by omega) x
    tr := fun _ k3 _ _ _ r s => presented_row_trans h (show _ ≤ n by omega) r s
    dn := fun k1 kl l3 _ _ r => presented_row_down h (show _ ≤ n by omega) (show _ ≤ n by omega) kl r }
  have cv : ∀ {e : Fin (size c) → O}, covers R 3 c e → Cov (rows c) R e := fun he => ⟨he.1, fun i j k _ k3 r => he.2 k k3 i j r⟩
  obtain ⟨g, hg, le⟩ := least (laws_rows hc) h n3 (cv ⟨h1, fun k k3 i j r => (rowsR k k3 i j).2 r⟩)
  have gf := le f (cv ⟨h1, fun k k3 i j r => (rowsR k k3 i j).2 r⟩)
  refine (h4 g ⟨hg.1, fun k k3 i j r => ?_⟩ i).trans (le e (cv he) i)
  rcases Nat.eq_zero_or_pos k with rfl | k1
  · rw [hS.1, hg.1.le_iff_le]; simpa [rel] using r
  · exact (ag k k3 _ _ ((gf j).trans_lt (h3 j))).1 (hg.2 i j k k1 k3 r)

#print axioms pattern_least_rows
#print axioms isoCopy_three
#print axioms core_eq_isoCore
#print axioms pattern_least

end LogicUnity.CrossRepo.RoadWalls3Unique
