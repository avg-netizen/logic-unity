import LogicUnity.CrossRepo.RnTargetReachMinima
import LogicUnity.CrossRepo.RnLimitRowMinima

/-!
# Common first-row roots and recursively rooted positive minima

A new least point reaches every point of the old diagram in row one.
The old coordinates are minimized above the attained new-root minimum.
This preserves all internal relations without saturating cross-block
relations between the old points. The construction closes under roots
and serial sums and includes both previously proved block shapes.
-/

namespace LogicUnity.CrossRepo.RnRootedMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnTargetReachMinima
open LogicUnity.CrossRepo.RnLimitRowMinima
open Proofs.N61

/-- Prepend one common first-row ancestor; retain every old relation. -/
def rootPat (P : Pat2) : Pat2 where
  n := P.n + 1
  rel k i j :=
    (k = 1 ∧ i = 0 ∧ 0 < j) ∨
    ∃ a b : Fin P.n, i = a.succ ∧ j = b.succ ∧ P.rel k a b

instance (P : Pat2) : NeZero (rootPat P).n := ⟨by change P.n + 1 ≠ 0; omega⟩

def rootMap {n : ℕ} (a : Ord) (f : Fin n → Ord) : Fin (n+1) → Ord :=
  Fin.cons a f

@[simp] theorem rootMap_zero {n : ℕ} (a : Ord) (f : Fin n → Ord) :
    rootMap a f 0 = a := rfl

@[simp] theorem rootMap_succ {n : ℕ} (a : Ord) (f : Fin n → Ord) (i : Fin n) :
    rootMap a f i.succ = f i := by simp [rootMap]

theorem cov_root_tail {rows : Rows} {P : Pat2}
    {f : Fin (rootPat P).n → Ord} (hf : Cov rows (rootPat P) f) :
    CovAbove rows P (f 0) (f ∘ Fin.succ) := by
  refine ⟨⟨fun i j hij => hf.1 (Fin.succ_lt_succ_iff.mpr hij), ?_⟩, ?_⟩
  · intro k hk i j hij
    exact hf.2 k hk _ _ (Or.inr ⟨i,j,rfl,rfl,hij⟩)
  · intro i
    apply hf.1
    change 0 < i.val + 1
    omega

theorem cov_root_reach {rows : Rows} {P : Pat2}
    {f : Fin (rootPat P).n → Ord} (hf : Cov rows (rootPat P) f) (i : Fin P.n) :
    rows 1 (f 0) (f i.succ) :=
  hf.2 1 (Or.inl rfl) _ _ (Or.inl ⟨rfl,rfl,by change 0 < i.val+1; omega⟩)

theorem cov_rootMap {rows : Rows} {P : Pat2} {a : Ord} {f : Fin P.n → Ord}
    (hf : CovAbove rows P a f) (hr : ∀ i, rows 1 a (f i)) :
    Cov rows (rootPat P) (rootMap a f) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim ((lt_irrefl _) hij)
      | succ j => simpa only [rootMap_zero,rootMap_succ] using hf.2 j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hij)
      | succ j =>
        simpa only [rootMap_succ] using hf.1.1 (Fin.succ_lt_succ_iff.mp hij)
  · intro k hk i j hij
    rcases hij with ⟨rfl,rfl,hj⟩ | ⟨i,j,rfl,rfl,hij⟩
    · cases j using Fin.cases with
      | zero => exact False.elim ((lt_irrefl _) hj)
      | succ j => simpa only [rootMap_zero,rootMap_succ] using hr j
    · simpa only [rootMap_succ] using hf.1.2 k hk i j hij

theorem rootMap_le {n : ℕ} {a : Ord} {f : Fin n → Ord} {g : Fin (n+1) → Ord}
    (ha : a ≤ g 0) (hf : ∀ i, f i ≤ g i.succ) : rootMap a f ≤ g := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => simpa only [rootMap_succ] using hf i

/-- The attained least new root, followed by the least old diagram above it,
is pointwise least. No internal target-to-top saturation is required. -/
theorem isLeast_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2}
    (hP : ∀ a, (∃ f, CovAbove rows P a f) →
      IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a))
    (hne : ∃ f, Cov rows (rootPat P) f) :
    IsLeast {f | Cov rows (rootPat P) f}
      (rootMap (minimumMap rows (rootPat P) 0)
        (minimumAbove rows P (minimumMap rows (rootPat P) 0))) := by
  let r := minimumMap rows (rootPat P) 0
  obtain ⟨f,hf,hfr⟩ := leastVal_attained (P := rootPat P) 0 hne
  change f 0 = r at hfr
  have htail : CovAbove rows P r (f ∘ Fin.succ) := hfr ▸ cov_root_tail hf
  have hm := hP r ⟨_,htail⟩
  refine ⟨cov_rootMap hm.1 ?_, ?_⟩
  · intro i
    exact rowOne_between hR h1 (hm.1.2 i).le (hm.2 htail i)
      (by change rows 1 r (f i.succ); rw [← hfr]; exact cov_root_reach hf i)
  · intro g hg
    have hrg : r ≤ g 0 := minimumMap_le hg 0
    have hgt := cov_root_tail hg
    exact rootMap_le hrg
      (hm.2 ⟨hgt.1, fun i => hrg.trans_lt (hgt.2 i)⟩)

/-- The same construction retains an inherited anchor below the new root. -/
theorem isLeastAbove_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2}
    (hP : ∀ a, (∃ f, CovAbove rows P a f) →
      IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a))
    {a : Ord} (hne : ∃ f, CovAbove rows (rootPat P) a f) :
    IsLeast {f | CovAbove rows (rootPat P) a f}
      (rootMap (minimumAbove rows (rootPat P) a 0)
        (minimumAbove rows P (minimumAbove rows (rootPat P) a 0))) := by
  let r := minimumAbove rows (rootPat P) a 0
  obtain ⟨f,hf,hfr⟩ := minimumAbove_attained hne 0
  change f 0 = r at hfr
  have har : a < r := (hf.2 0).trans_eq hfr
  have htail : CovAbove rows P r (f ∘ Fin.succ) := hfr ▸ cov_root_tail hf.1
  have hm := hP r ⟨_,htail⟩
  refine ⟨⟨cov_rootMap hm.1 ?_, ?_⟩, ?_⟩
  · intro i
    exact rowOne_between hR h1 (hm.1.2 i).le (hm.2 htail i)
      (by change rows 1 r (f i.succ); rw [← hfr]; exact cov_root_reach hf.1 i)
  · intro i
    cases i using Fin.cases with
    | zero => exact har
    | succ i => simpa only [rootMap_succ] using har.trans (hm.1.2 i)
  · intro g hg
    have hrg : r ≤ g 0 := minimumAbove_le hg 0
    have hgt := cov_root_tail hg.1
    exact rootMap_le hrg
      (hm.2 ⟨hgt.1, fun i => hrg.trans_lt (hgt.2 i)⟩)

theorem minimumMap_of_isLeast {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : IsLeast {f | Cov rows P f} f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) := by
  have heq : minimumMap rows P = f := by
    apply le_antisymm (minimumMap_le hf.1)
    intro i
    obtain ⟨g,hg,hgi⟩ := leastVal_attained i ⟨f,hf.1⟩
    exact (hf.2 hg i).trans_eq hgi
  rwa [heq]

theorem minimumAbove_of_isLeast {rows : Rows} {P : Pat2} {a : Ord}
    {f : Fin P.n → Ord} (hf : IsLeast {f | CovAbove rows P a f} f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) := by
  have heq : minimumAbove rows P a = f := by
    apply le_antisymm (minimumAbove_le hf.1)
    intro i
    obtain ⟨g,hg,hgi⟩ := minimumAbove_attained ⟨f,hf.1⟩ i
    exact (hf.2 hg i).trans_eq hgi
  rwa [heq]

theorem minimumMap_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2}
    (hP : ∀ a, (∃ f, CovAbove rows P a f) →
      IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a))
    (hne : ∃ f, Cov rows (rootPat P) f) :
    minimumMap rows (rootPat P) =
      rootMap (minimumMap rows (rootPat P) 0)
        (minimumAbove rows P (minimumMap rows (rootPat P) 0)) :=
  (minimumMap_of_isLeast (isLeast_root hR h1 hP hne)).unique
    (isLeast_root hR h1 hP hne)

theorem minimumAbove_root
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2}
    (hP : ∀ a, (∃ f, CovAbove rows P a f) →
      IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a))
    {a : Ord} (hne : ∃ f, CovAbove rows (rootPat P) a f) :
    minimumAbove rows (rootPat P) a =
      rootMap (minimumAbove rows (rootPat P) a 0)
        (minimumAbove rows P (minimumAbove rows (rootPat P) a 0)) :=
  (minimumAbove_of_isLeast (isLeastAbove_root hR h1 hP hne)).unique
    (isLeastAbove_root hR h1 hP hne)

/-- A finite grammar closed under serial sums and common first-row roots.
Both target-to-top blocks and interior-pivot crossing-tail blocks are leaves. -/
inductive Rooted : Pat2 → Prop where
  | top {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
      (ht : TargetsReachTop P d) : Rooted P
  | tail {P : Pat2} (d : Fin P.n) (ht : CrossingTailTop P d) : Rooted P
  | sum {P Q : Pat2} (hp : Rooted P) (hq : Rooted Q) : Rooted (sumPat P Q)
  | root {P : Pat2} (hp : Rooted P) : Rooted (rootPat P)

theorem Rooted.nonempty {P : Pat2} (h : Rooted P) : 0 < P.n := by
  induction h with
  | top d _ _ => exact (Nat.zero_le d.val).trans_lt d.isLt
  | tail d _ => exact (Nat.zero_le d.val).trans_lt d.isLt
  | sum _ _ ih _ => exact ih.trans_le (Nat.le_add_right _ _)
  | root _ _ => exact Nat.zero_lt_succ _

theorem Rooted.greatest {P : Pat2} (h : Rooted P) : ∃ d : Fin P.n, ∀ i, i ≤ d := by
  have hp := h.nonempty
  refine ⟨⟨P.n-1,by omega⟩,?_⟩
  intro i
  have hi := i.isLt
  change i.val ≤ P.n-1
  omega

theorem rooted_exists_isLeastAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) :
    ∃ f, IsLeast {f | CovAbove rows P a f} f := by
  induction hP generalizing a with
  | top d hd ht => exact ⟨_,isLeastAbove_of_targetsReachTop hR h1 h2 hne d hd ht⟩
  | tail d ht => exact ⟨_,isLeastAbove_of_crossingTailTop hR h1 h2 hne ht⟩
  | @sum P Q hP hQ ihP ihQ =>
    obtain ⟨h,hh⟩ := hne
    obtain ⟨f,hf⟩ := ihP ⟨_,cov_sum_left hh.1,fun i => hh.2 _⟩
    obtain ⟨d,hd⟩ := hP.greatest
    have hqne : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n,cov_sum_right hh.1,
        fun j => (hf.2 ⟨cov_sum_left hh.1,fun i => hh.2 _⟩ d).trans_lt
          (cov_sum_separated hh.1 d j)⟩
    obtain ⟨g,hg⟩ := ihQ hqne
    exact ⟨_,isLeastAbove_sum_of_isLeastAbove d hd hf hg⟩
  | root _ ih =>
    refine ⟨_,isLeastAbove_root hR h1 ?_ hne⟩
    intro a ha
    obtain ⟨f,hf⟩ := ih ha
    exact minimumAbove_of_isLeast hf

theorem rooted_minimumAbove_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) := by
  obtain ⟨f,hf⟩ := rooted_exists_isLeastAbove hR h1 h2 hP hne
  exact minimumAbove_of_isLeast hf

theorem rooted_exists_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows P f) :
    ∃ f, IsLeast {f | Cov rows P f} f := by
  induction hP with
  | top d hd ht => exact ⟨_,isLeast_of_targetsReachTop hR h1 h2 hne d hd ht⟩
  | tail d ht => exact ⟨_,isLeast_of_crossingTailTop hR h1 h2 hne ht⟩
  | @sum P Q hP hQ ihP _ =>
    obtain ⟨h,hh⟩ := hne
    obtain ⟨f,hf⟩ := ihP ⟨_,cov_sum_left hh⟩
    obtain ⟨d,hd⟩ := hP.greatest
    have hqne : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n,cov_sum_right hh,
        fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
    obtain ⟨g,hg⟩ := rooted_exists_isLeastAbove hR h1 h2 hQ hqne
    exact ⟨_,isLeast_sum_of_isLeastAbove d hd hf hg⟩
  | root hP _ =>
    exact ⟨_,isLeast_root hR h1
      (fun _ ha => rooted_minimumAbove_isLeast hR h1 h2 hP ha) hne⟩

theorem rooted_minimumMap_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) := by
  obtain ⟨f,hf⟩ := rooted_exists_isLeast hR h1 h2 hP hne
  exact minimumMap_of_isLeast hf

theorem rooted_of_reachSerial {P : Pat2} (hP : ReachSerial P) : Rooted P := by
  induction hP with
  | block d hd ht => exact .top d hd ht
  | sum _ _ ihP ihQ => exact .sum ihP ihQ

theorem rooted_of_serial {P : Pat2} (hP : Serial P) : Rooted P :=
  rooted_of_reachSerial (reachSerial_of_serial hP)

end LogicUnity.CrossRepo.RnRootedMinima
