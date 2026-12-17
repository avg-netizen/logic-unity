import LogicUnity.CrossRepo.Wilken2021W27SemanticDepth
import LogicUnity.CrossRepo.RnChainVeblenCube
import LogicUnity.CrossRepo.RnRow1Exactness

namespace LogicUnity.CrossRepo.RoadmapHeight
open LogicUnity.CrossRepo OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open RnChainVeblenCube RnKappaIndex RnUnmarkedCore313 RnCodedMinima RnRow1Exactness
variable {R : Rows} (hR : presents (· ≤ 2) false R) (L : Ord)

def Rich (R : Rows) (L : Ord) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f : Fin n → Ord, StrictMono f ∧ (∀ i, f i < L) ∧
    ∀ i j, i ≤ j → R 2 (f i) (f j)

def Stops (R : Rows) (L : Ord) : Prop :=
  ∀ x < L, ∃ y, x < y ∧ y < L ∧ ¬ R 1 x y

include hR
theorem rich_iff : Rich R L ↔ coreBound ≤ L := by
  constructor
  · intro chains
    by_contra! lo
    obtain ⟨w,m,lw⟩ := unmarkedMaxima_cofinal_coreBound lo
    rw [← canonicalRange_two_eq] at m
    obtain ⟨d,p,eq⟩ := m
    obtain ⟨f,inc,cut,row⟩ := chains _ p.1
    have cv : covers R 2 d f := by
      refine ⟨inc,?_⟩
      intro k hk i j ij
      rcases Nat.eq_zero_or_pos k with rfl|pos
      · exact (hR.1 _ _).mpr (inc.monotone ((rel_zero_iff ..).mp ij))
      have le : i ≤ j := rel_le p (by decide) i.isLt j.isLt pos hk ij
      rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
      · exact RnSerialCalibration.rows2_rows1 hR (row i j le)
      · exact row i j le
    let last : Fin (size d) := ⟨size d - 1,Nat.sub_lt p.1 (by decide)⟩
    have gr : IsGreatest (Set.range f) (f last) :=
      ⟨⟨last,rfl⟩, by rintro _ ⟨i,rfl⟩; exact inc.monotone (Nat.le_sub_one_of_lt i.isLt)⟩
    have bound := (codeValue_valueIs hR p).2 ⟨f,cv,gr⟩
    rw [codeValue_eq_canonical hR p,eq] at bound
    exact (cut last).not_ge (lw.trans bound)
  · intro lo n pos
    obtain ⟨f,h,g⟩ := (chainValue_spec hR pos).1
    have sz := chainCode_size n
    let s (i : Fin n) : Fin (size (chainCode n)) := ⟨i,by rw [sz]; exact i.isLt⟩
    refine ⟨f ∘ s,fun i j ij => h.1 (show s i < s j from ij),?_,?_⟩
    · exact fun i => (g.2 ⟨s i,rfl⟩).trans_lt ((canonical_lt_coreBound (chainCanon pos)).trans_le lo)
    · exact fun i j le => h.2 2 le_rfl (s i) (s j) ((chainCode_second i.isLt j.isLt).mpr le)

theorem stops_upper (s : Stops R L) : L ≤ coreBound := by
  by_contra! lo
  obtain ⟨y,xy,_,h⟩ := s _ lo
  exact h (RnBeyondCore.coreBound_rowOne_all hR xy.le)

theorem internal_test : coreBound = L ↔ Rich R L ∧ Stops R L := by
  constructor
  · rintro rfl
    refine ⟨(rich_iff hR _).mpr le_rfl,?_⟩
    intro x hx
    obtain ⟨w,m,xw⟩ := unmarkedMaxima_cofinal_coreBound hx
    rw [← canonicalRange_two_eq] at m
    exact ⟨w+1,xw.trans_lt (lt_add_one w),add_one_lt_coreBound (canonical_lt_coreBound ⟨w,m⟩),
      canonical_hardWall hR ⟨w,m⟩ x xw _ (lt_add_one w)⟩
  · rintro ⟨rich,s⟩
    exact le_antisymm ((rich_iff hR _).mp rich) (stops_upper hR _ s)
end LogicUnity.CrossRepo.RoadmapHeight
#print axioms LogicUnity.CrossRepo.RoadmapHeight.internal_test
