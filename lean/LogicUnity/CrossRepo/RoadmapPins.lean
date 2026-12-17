import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-! Preserve all old points of a competitor simultaneously, even if some
of its later coordinates escape the pure order-two core. -/
namespace RoadmapPins
open OriginalProblems.Patterns Ordinal Alexander313.Carlson
open LogicUnity.CrossRepo RnUnmarkedCore313 RnAllRowCore313
open RnCarlson313 (coord coord_covers coord_le)
open RnRow1Exactness (rel_one_of_rel rel_le rel_zero_iff)
open Proofs.N61

variable {R : Rows} {A : ℕ → Prop} {c : ℕ}

theorem small (c : ℕ) (i : Fin (size c)) : coord c i < coreBound :=
  ComputablePointedPresentation.label_lt_coreBound _

theorem keep (hp : presents A false R) (a : A 1) (b : A 2) (p : pattern 2 c)
    {f : Fin (size c) → Ord} (hf : covers R 2 c f) :
    ∃ g, covers RnCarlson313.rows 2 c g ∧ (∀ i, g i < coreBound) ∧
      ∀ i, f i < coreBound → g i = f i := by
  classical
  have ag := all_row_coreAgreement hp a b
  have hw := RnWilken313.presents_rows
  have aw := all_row_coreAgreement hw (by decide) (by decide)
  have low := coord_covers p
  let S := (Finset.univ.image f).filter (· < coreBound)
  have supLt : S.sup id < coreBound := by
    apply (Finset.sup_lt_iff (lt_of_le_of_lt (OrderBot.bot_le _)
      (small c ⟨0,p.1⟩))).mpr
    exact fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨H,hH,above⟩ := unmarkedMaxima_cofinal_coreBound (add_one_lt_coreBound supLt)
  obtain ⟨hbound,wall⟩ := mem_unmarkedMaxima_iff_carlsonHardWall.mp hH
  have hwH := (mem_unmarkedMaxima_iff_wilkenHardWall.mp hH).2
  have ltH (i) (hi : f i < coreBound) : f i < H := by
    have hm : f i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),hi⟩
    exact (Finset.le_sup (f:=id) hm).trans_lt (Order.add_one_le_iff.mp above)
  have sh (i) := add_lt_coreBound_of_hardWall hH (small c i)
  let g := fun i => if f i < coreBound then f i else H + coord c i
  have mono : StrictMono g := by
    intro i j ij
    dsimp [g]
    split <;> rename_i hi <;> split <;> rename_i hj
    · exact hf.1 ij
    · exact (ltH i hi).trans_le le_self_add
    · exact (hi ((hf.1 ij).trans hj)).elim
    · exact (isNormal_add_right H).strictMono (low.1 ij)
  refine ⟨g,⟨mono,?_⟩,?_,fun i hi => if_pos hi⟩
  · intro k hk i j r
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · exact mono.monotone (show i ≤ j from (rel_zero_iff _ _ _).mp r)
    have ij : i ≤ j := rel_le p (by decide) i.isLt j.isLt pos hk r
    by_cases hj : f j < coreBound
    · have hi := (hf.1.monotone ij).trans_lt hj
      simp only [g,if_pos hi,if_pos hj]
      exact (ag k hk _ _ hi hj).mp (hf.2 k hk i j r)
    have hi : ¬ f i < coreBound := by
      intro hl
      have e := hf.2 1 (by decide) i j (rel_one_of_rel p i.isLt j.isLt pos hk r)
      have bd := add_one_lt_coreBound hbound
      have d := rowOne_between hp a ((ltH i hl).le.trans le_self_add)
        (bd.le.trans (le_of_not_gt hj)) e
      exact wall _ (ltH i hl).le _ (lt_add_one H) ((ag 1 (by decide) _ _ hl bd).mp d)
    simp only [g, if_neg hi, if_neg hj]
    apply (aw k hk _ _ (sh i) (sh j)).mp
    apply (RnSerialCalibration.shift_row hw hwH (show k = 1 ∨ k = 2 by omega)
      (low.1.monotone ij)).mpr
    exact (aw k hk _ _ (small c i) (small c j)).mpr (low.2 k hk i j r)
  · intro i
    dsimp [g]
    split
    · assumption
    · exact sh i

theorem least (hp : presents A false R) (a : A 1) (b : A 2) (p : pattern 2 c) :
    IsLeast {f | covers R 2 c f} (coord c) := by
  have h := coord_covers p
  refine ⟨⟨h.1,fun k hk i j r =>
    (all_row_coreAgreement hp a b k hk _ _ (small c i) (small c j)).mpr (h.2 k hk i j r)⟩,?_⟩
  intro f hf i
  by_cases hi : f i < coreBound
  · obtain ⟨g,hg,_,e⟩ := keep hp a b p hf
    exact (coord_le p hg i).trans_eq (e i hi)
  · exact (small c i).le.trans (le_of_not_gt hi)

end RoadmapPins
#print axioms RoadmapPins.keep
#print axioms RoadmapPins.least
