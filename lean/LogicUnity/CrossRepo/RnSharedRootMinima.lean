import LogicUnity.CrossRepo.RnSharedRootComparison
import LogicUnity.CrossRepo.RnEffectivePairTail

/-!
# Simultaneous minima for one common root over serial unit blocks
The exact positive-cover adapter identifies the flat original code with
rootPat(unitStack m). The common-root theorem gives anchored internal
minima, and the free tail is then filled by consecutive successors.
-/

set_option maxHeartbeats 800000

namespace LogicUnity.CrossRepo.RnSharedRootMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnRootedMinima
open LogicUnity.CrossRepo.RnSharedRootCode
open LogicUnity.CrossRepo.RnSharedRootComparison
open LogicUnity.CrossRepo.RnCompositionalMinima (unitStack unitStack_flat unitStack_serial FlatShape)
open Proofs.N61

def baseDiagram (m : ℕ) : Pat2 := rootPat (unitStack m)

theorem baseDiagram_size (m : ℕ) : (baseDiagram m).n = 3*(m+1)+1 := by
  change (unitStack m).n+1=_
  have h := (unitStack_flat m).size
  omega

instance (m : ℕ) : NeZero (baseDiagram m).n := ⟨by rw [baseDiagram_size]; omega⟩

def fromFlat (m : ℕ) (i : Fin (3*(m+1)+1+0)) : Fin (baseDiagram m).n :=
  ⟨i.val,by rw [baseDiagram_size]; simpa only [Nat.add_zero] using i.isLt⟩

def toFlat (m : ℕ) (i : Fin (baseDiagram m).n) : Fin (3*(m+1)+1+0) :=
  ⟨i.val,by rw [← baseDiagram_size]; simpa only [Nat.add_zero] using i.isLt⟩

@[simp] theorem toFlat_fromFlat (m : ℕ) (i : Fin (3*(m+1)+1+0)) :
    toFlat m (fromFlat m i) = i := Fin.ext rfl

@[simp] theorem fromFlat_toFlat (m : ℕ) (i : Fin (baseDiagram m).n) :
    fromFlat m (toFlat m i) = i := Fin.ext rfl

private theorem row_refl {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {r : ℕ} (hr : 0<r) (hr2 : r≤2) (a : Ord) : rows r a a :=
  (hR.2 r hr hr2 a a).2 ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem base_cov_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m : ℕ) (f : Fin (baseDiagram m).n → Ord) :
    Cov rows (baseDiagram m) f ↔
      Realizes rows (m+1) 0 (f ∘ fromFlat m) := by
  constructor
  · intro hf
    have ht := cov_root_tail hf
    have hs := ((unitStack_flat m).cov_iff rows (f ∘ Fin.succ)).1 ht.1
    refine ⟨fun i j hij => hf.1 hij,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact row_refl hR (by decide) (by decide) _
        | succ j => exact cov_root_reach hf ((unitStack_flat m).fromFlat j)
      | succ i =>
        cases j using Fin.cases with
        | zero => have := hij.1; change i.val+1 ≤ 0 at this; omega
        | succ j =>
          apply hs.2.1
          change first (m+1) (i.val+1) (j.val+1) at hij
          unfold first RnCompositionalCode.first at *
          omega
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact row_refl hR (by decide) (by decide) _
        | succ j => change second (m+1) 0 (j.val+1) at hij; unfold second at hij; omega
      | succ i =>
        cases j using Fin.cases with
        | zero => change second (m+1) (i.val+1) 0 at hij; unfold second at hij; omega
        | succ j =>
          apply hs.2.2
          change second (m+1) (i.val+1) (j.val+1) at hij
          unfold second RnCompositionalCode.second at *
          omega
  · intro hf
    refine ⟨fun i j hij => hf.1 (show toFlat m i < toFlat m j from hij),?_⟩
    intro r hr i j hij
    rcases hij with ⟨rfl,rfl,hj⟩ | ⟨i,j,rfl,rfl,hij⟩
    · cases j using Fin.cases with
      | zero => exact False.elim ((lt_irrefl _) hj)
      | succ j =>
        apply hf.2.1 (toFlat m 0) (toFlat m j.succ)
        change first (m+1) 0 (j.val+1)
        have hjb := j.isLt
        have hsize := (unitStack_flat m).size
        unfold first
        omega
    · rcases hr with rfl | rfl
      · apply hf.2.1 (toFlat m i.succ) (toFlat m j.succ)
        have h := ((unitStack_flat m).one i j).1 hij
        change first (m+1) (i.val+1) (j.val+1)
        unfold first RnCompositionalCode.first at *
        omega
      · apply hf.2.2 (toFlat m i.succ) (toFlat m j.succ)
        have h := ((unitStack_flat m).two i j).1 hij
        change second (m+1) (i.val+1) (j.val+1)
        unfold second RnCompositionalCode.second at *
        omega

theorem baseDiagram_rooted (m : ℕ) : Rooted (baseDiagram m) :=
  .root (rooted_of_serial (unitStack_serial m))

theorem baseDiagram_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m : ℕ) : ∃ f, Cov rows (baseDiagram m) f := by
  obtain ⟨f,hf⟩ := sharedCode_coverable hR (m+1) 0
  have hg := realizes_of_covers hf
  refine ⟨(f ∘ toCodeIndex (m+1) 0) ∘ toFlat m,(base_cov_iff hR m _).2 ?_⟩
  simpa only [Function.comp_def,toFlat_fromFlat] using hg

theorem base_exists_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (m : ℕ) : ∃ f, IsLeast {f | Realizes rows (m+1) 0 f} f := by
  have hL := rooted_minimumMap_isLeast hR (by decide) (by decide)
    (baseDiagram_rooted m) (baseDiagram_coverable hR m)
  refine ⟨minimumMap rows (baseDiagram m) ∘ fromFlat m,
    (base_cov_iff hR m _).1 hL.1,?_⟩
  intro g hg i
  have hgc : Cov rows (baseDiagram m) (g ∘ toFlat m) := by
    apply (base_cov_iff hR m _).2
    change Realizes rows (m+1) 0 g at hg
    simpa only [Function.comp_def,toFlat_fromFlat] using hg
  exact hL.2 hgc (fromFlat m i)

noncomputable def baseMinimum (rows : Rows) (k : ℕ) : Fin (3*k+1+0) → Ord :=
  codeMinimum rows (sharedCode k 0) ∘ toCodeIndex k 0

theorem baseMinimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0<k) :
    IsLeast {f | Realizes rows k 0 f} (baseMinimum rows k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨f,hf⟩ := base_exists_isLeast hR m
  have hL : IsLeast {g | covers rows 2 (sharedCode (m+1) 0) g}
      (f ∘ fromCodeIndex (m+1) 0) := by
    refine ⟨covers_of_realizes hR.1 hf.1,?_⟩
    intro g hg i
    exact hf.2 (realizes_of_covers hg) (fromCodeIndex (m+1) 0 i)
  have he := RnCompositionalMinima.codeMinimum_eq_of_isLeast hR.1 hL
  have hbase : baseMinimum rows (m+1) = f := by
    funext i
    simp only [baseMinimum,he,Function.comp_def]
    rfl
  rwa [hbase]

/-- Appending consecutive successor labels preserves pointwise leastness. -/
theorem tailLabel_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) {f : Fin ((3 * k + 1) + 0) → Ord}
    (hf : IsLeast {f | Realizes rows k 0 f} f) (n : ℕ) :
    IsLeast {g | Realizes rows k n g} (tailLabel hk f n) := by
  refine ⟨tailLabel_realizes hR hk hf.1 n, ?_⟩
  intro g hg i
  have hsize : (3 * k + 1) + 0 ≤ (3 * k + 1) + n := by omega
  have hpre := realizes_prefix le_rfl hsize hg
  have hleast := hf.2 hpre
  by_cases hi : i.val < (3 * k + 1)
  · simp only [tailLabel, dif_pos hi]
    exact hleast ⟨i.val, by omega⟩
  · simp only [tailLabel, dif_neg hi]
    have hlast := hleast (top k 0 (by omega))
    have hnum : (3 * k + 1) - 1 + (i.val - (3 * k + 1) + 1) = i.val := by omega
    have hb : (3 * k + 1) - 1 + (i.val - (3 * k + 1) + 1) < (3 * k + 1) + n := by
      rw [hnum]
      exact i.isLt
    have hstep := RnEffectivePairTail.strictMono_add_offset_le hg.1
      ((3 * k + 1) - 1) (i.val - (3 * k + 1) + 1) hb
    have hstep' : g (prefixIndex hsize (top k 0 (by omega))) +
        ((i.val - (3 * k + 1) + 1 : ℕ) : Ord) ≤ g i := by
      simpa only [prefixIndex, top, Nat.add_zero, hnum] using hstep
    exact (add_le_add hlast le_rfl).trans hstep'

/-- Construct the least full vector directly from the interacting prefix. -/
noncomputable def leastLabels (rows : Rows) (k n : ℕ) (hk : 0 < k) :
    Fin ((3 * k + 1) + n) → Ord :=
  tailLabel hk (baseMinimum rows k) n

theorem leastLabels_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | Realizes rows k n f} (leastLabels rows k n hk) :=
  tailLabel_isLeast hR hk (baseMinimum_isLeast hR hk) n

/-- The explicit vector, transported to the original bit-code carrier. -/
noncomputable def leastCodeLabels (rows : Rows) (k n : ℕ) (hk : 0 < k) :
    Fin (size (sharedCode k n)) → Ord :=
  leastLabels rows k n hk ∘ fromCodeIndex k n

theorem leastCodeLabels_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (sharedCode k n) f} (leastCodeLabels rows k n hk) := by
  have hL := leastLabels_isLeast hR hk n
  refine ⟨covers_of_realizes hR.1 hL.1, ?_⟩
  intro g hg i
  exact hL.2 (realizes_of_covers hg) (fromCodeIndex k n i)

/-- The constructed vector equals the original global coordinate minima. -/
theorem codeMinimum_eq_leastCodeLabels {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    codeMinimum rows (sharedCode k n) = leastCodeLabels rows k n hk := by
  have hL := leastCodeLabels_isLeast hR hk n
  have hP : ∃ f, Cov rows (codePat (sharedCode k n)) f :=
    ⟨_, (cov_codePat_iff hR.1 _ _).2 hL.1⟩
  apply le_antisymm
  · exact minimumMap_le ((cov_codePat_iff hR.1 _ _).2 hL.1)
  · intro i
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hP
    exact (hL.2 ((cov_codePat_iff hR.1 _ _).1 hg) i).trans_eq hgi

/-- All coordinates attain their minima simultaneously on every nonempty
interacting unit code and every finite tail, with no coverability premise. -/
theorem codeMinimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (sharedCode k n) f} (codeMinimum rows (sharedCode k n)) := by
  rw [codeMinimum_eq_leastCodeLabels hR hk n]
  exact leastCodeLabels_isLeast hR hk n

theorem codeMinimum_attains_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    covers rows 2 (sharedCode k n) (codeMinimum rows (sharedCode k n)) ∧
      IsGreatest (Set.range (codeMinimum rows (sharedCode k n))) (value k n) := by
  have hc := sharedCode_pattern k n
  have hL := codeMinimum_isLeast hR hk n
  refine ⟨hL.1, ?_⟩
  rw [value, ← codeValue_eq_canonical hR hc]
  simp only [codeValue, dif_pos hc.1]
  refine ⟨⟨codeTop (sharedCode k n) hc.1, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hL.1.1.monotone (codeTop_greatest _ hc.1 i)

end LogicUnity.CrossRepo.RnSharedRootMinima
