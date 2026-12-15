import LogicUnity.CrossRepo.RnSharedRootMinima
import LogicUnity.CrossRepo.RnCrossBlockJump
import LogicUnity.CrossRepo.RnAncestorSupply

/-!
# The common-root family lies between serial units and the first iteration

Every multi-unit common-root cover reflects all old serial stacks below
its root. In the other direction, a proper pair whose source reaches
strictly beyond its target supplies units cofinally below that source.
Thus every finite common-root stack and free tail fits below the source
of the first nontrivial sibling code.
-/

namespace LogicUnity.CrossRepo.RnSharedRootJump

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnAncestorSupply
open LogicUnity.CrossRepo.RnSerialMinima
open LogicUnity.CrossRepo.RnRootedMinima
open LogicUnity.CrossRepo.RnCompositionalMinima (unitBlock unitStack unitStack_serial unitStack_flat)
open LogicUnity.CrossRepo.RnSharedRootCode
open LogicUnity.CrossRepo.RnSharedRootComparison
open LogicUnity.CrossRepo.RnSharedRootMinima
open Proofs.N61

def rootIndex (k n : ℕ) : Fin (3*k+1+n) := ⟨0,by omega⟩
def roofIndex (k n : ℕ) : Fin (3*k+1+n) := ⟨3*k,by omega⟩

def unitIndex {k n : ℕ} (hk : 0<k) (i : Fin 3) : Fin (3*k+1+n) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

theorem unit_prefix_cov {rows : Rows} {k n : ℕ} (hk : 0<k)
    {f : Fin (3*k+1+n) → Ord} (hf : Realizes rows k n f) :
    Cov rows unitBlock (f ∘ unitIndex hk) := by
  refine ⟨fun i j hij => hf.1 (by change i.val+1 < j.val+1; omega),?_⟩
  intro r hr i j hij
  have hi : i.val<3 := i.isLt
  have hj : j.val<3 := j.isLt
  rcases hr with rfl | rfl
  · change i.val ≤ j.val at hij
    apply hf.2.1
    change first k (i.val+1) (j.val+1)
    unfold first
    omega
  · change i=j ∨ i.val=1 ∧ j.val=2 at hij
    simp only [Fin.ext_iff] at hij
    apply hf.2.2
    change second k (i.val+1) (j.val+1)
    unfold second
    omega

theorem old_value_lt_root {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hk : 2≤k) {f : Fin (3*k+1+n) → Ord}
    (hf : Realizes rows k n f) (l m : ℕ) (hl : 0<l) :
    RnCompositionalCode.value l m < f (rootIndex k n) := by
  have hpos : 0<k := by omega
  let r := rootIndex k n
  let t := roofIndex k n
  have hrt : r<t := by change 0<3*k; omega
  have hreach : rows 1 (f r) (f t) := by
    apply hf.2.1
    change first k 0 (3*k)
    exact ⟨Nat.zero_le _,Or.inr ⟨le_rfl,Or.inl rfl⟩⟩
  have hlim := strict_row_source_isLimit hR Nat.one_pos (by decide : 1≤2)
    (hf.1 hrt) hreach
  have hunit := unit_prefix_cov hpos hf
  have hbase : ∀ i : Fin unitBlock.n, f r ≤ (f ∘ unitIndex hpos) i := by
    intro i
    apply hf.1.monotone
    exact Nat.zero_le _
  have hinside : ∀ i : Fin unitBlock.n, (f ∘ unitIndex hpos) i < f t := by
    intro i
    apply hf.1
    change i.val+1 < 3*k
    have hi : i.val<3 := i.isLt
    omega
  exact RnCrossBlockJump.old_value_lt_of_cofinal hR hlim
    (RnCrossBlockJump.unit_cofinal_of_crossing hR hreach hunit hbase hinside) l m hl

theorem old_value_lt_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 2≤k) (n l m : ℕ) (hl : 0<l) :
    RnCompositionalCode.value l m < value k n := by
  obtain ⟨f,hf,hfv⟩ := value_attained hR (show 0<3*k+1+n by omega)
  exact (old_value_lt_root hR hk hf l m hl).trans_le
    ((hf.1.monotone (top_greatest k n (by omega) _)).trans_eq hfv)

/-- An anchored unit may be built below the crossing target using the
cofinal first-row predecessors of its proper row-two source. -/
theorem unit_above_anchor_of_pair {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a c b : Ord} (hac : a<c) (hcb : c<b) (hpair : rows 2 c b) :
    ∃ g, CovAbove rows unitBlock a g ∧ ∀ i, g i ≤ b := by
  obtain ⟨x,hxc,hax,hxb⟩ := higher_predecessors_reach_target hR (by decide)
    le_rfl (by decide) hcb hpair a hac
  let f : Fin 1 → Ord := fun _ => x
  have hf : StrictMono f := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val<j.val at hij
    omega
  let g := pairLabel f c b
  have hg := pairLabel_cov hf (fun _ => hxc) hcb hpair (fun _ => hxb)
  have hu : Cov rows unitBlock g := by
    refine ⟨hg.1,?_⟩
    intro r hr i j hij
    rcases hr with rfl | rfl
    · exact (pairWithRoots_first_exact hR (by decide) (by decide) hg i j).2 hij
    · change i=j ∨ i.val=1 ∧ j.val=2 at hij
      rcases hij with rfl | ⟨hi,hj⟩
      · exact (hR.2 2 (by decide) (by decide) _ _).2
          ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · exact hg.2 2 (Or.inr rfl) i j (Or.inr ⟨rfl,hi,hj⟩)
  have hg0 : g (⟨0,by decide⟩ : Fin (pairWithRoots 1).n) = x := by
    rfl
  have hgt : g (Fin.last 2) = b := pairLabel_top f c b
  refine ⟨g,⟨hu,?_⟩,?_⟩
  · intro i
    exact hax.trans_le (hg0 ▸ hg.1.monotone (show (⟨0,by decide⟩ : Fin (pairWithRoots 1).n) ≤ i from Nat.zero_le i.val))
  · intro i
    exact (hg.1.monotone (Fin.le_last i)).trans_eq hgt

/-- Extending row-one reach beyond a proper pair supplies units cofinally
below the pair source itself. -/
theorem units_cofinal_of_pair_crossing {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c b t : Ord}
    (hcb : c<b) (hpair : rows 2 c b) (hbt : b<t) (hct : rows 1 c t) :
    ∀ a<c, ∃ f, CovAbove rows unitBlock a f ∧ ∀ i, f i<c := by
  intro a hac
  obtain ⟨g,hg,hgb⟩ := unit_above_anchor_of_pair hR hac hcb hpair
  exact coverAbove_reflect_below hR (by decide) (by decide) Nat.one_pos
    (by decide) hct hac hg (fun i => (hgb i).trans_lt hbt)

/-- The finite serial construction keeps its initial anchor, rather than
starting at zero. This is needed for the common-root placement. -/
theorem unitStackAbove_below_of_cofinal {rows : Rows} {c : Ord}
    (hs : ∀ a<c, ∃ f, CovAbove rows unitBlock a f ∧ ∀ i, f i<c)
    {a : Ord} (hac : a<c) (m : ℕ) :
    ∃ f, CovAbove rows (unitStack m) a f ∧ ∀ i, f i<c := by
  induction m with
  | zero => exact hs a hac
  | succ m ih =>
    obtain ⟨f,hf,hfc⟩ := ih
    obtain ⟨d,hd⟩ := (unitStack_serial m).greatest
    obtain ⟨g,hg,hgc⟩ := hs (f d) (hfc d)
    refine ⟨joinMap f g,⟨cov_joinMap hf.1 hg.1
      (fun i j => (hf.1.1.monotone (hd i)).trans_lt (hg.2 j)),?_⟩,?_⟩
    · intro i
      by_cases hi : i.val<(unitStack m).n
      · simp only [joinMap,dif_pos hi]; exact hf.2 _
      · simp only [joinMap,dif_neg hi]; exact (hf.2 d).trans (hg.2 _)
    · intro i
      by_cases hi : i.val<(unitStack m).n
      · simp only [joinMap,dif_pos hi]; exact hfc _
      · simp only [joinMap,dif_neg hi]; exact hgc _

/-- Every common-root serial stack and free tail fits below the source of
a proper pair whose first-row reach continues beyond its target. -/
theorem value_lt_crossing_pair_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {r c b t : Ord}
    (hrc : r<c) (hcb : c<b) (hpair : rows 2 c b) (hbt : b<t)
    (hrt : rows 1 r t) (hct : rows 1 c t)
    {k : ℕ} (hk : 0<k) (n : ℕ) : value k n<c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hs := units_cofinal_of_pair_crossing hR hcb hpair hbt hct
  obtain ⟨f,hf,hfc⟩ := unitStackAbove_below_of_cofinal hs hrc m
  have hroot : Cov rows (baseDiagram m) (rootMap r f) := by
    apply cov_rootMap hf
    intro i
    exact rowOne_between hR (by decide) (hf.2 i).le ((hfc i).trans hcb |>.trans hbt).le hrt
  have hall : ∀ i : Fin (baseDiagram m).n, rootMap r f i<c := by
    intro i
    cases i using Fin.cases with
    | zero => exact hrc
    | succ i => simpa only [rootMap_succ] using hfc i
  have hflat := (base_cov_iff hR m _).1 hroot
  have hlim := strict_row_source_isLimit hR (by decide : 0<2) (by decide) hcb hpair
  exact (value_le_tail hR (by omega) hflat n).trans_lt (hlim.add_natCast_lt (hall _) n)

/-- The repaired ordinary-root assignment lies below the first nontrivial
finite-iteration target, at every finite unit count and tail. -/
theorem value_lt_first_sibling {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0<k) (n : ℕ) : value k n<RnLimitRowCode.value 1 := by
  obtain ⟨f,hf,hft⟩ := RnLimitRowCode.value_attained hR 1
  let r : Fin (RnLimitRowCode.diagram 1).n := ⟨0,by decide⟩
  let c := RnLimitRowCode.unitSource 1
  let b := RnLimitRowCode.pivot 1
  let t := RnLimitRowCode.top 1
  have hrc : f r<f c := hf.1 (by change 0<1; decide)
  have hpair := RnLimitRowCode.cov_unit_pair hf
  have hbt : f b<f t := hf.1 (by change 2<3; decide)
  have hrt : rows 1 (f r) (f t) :=
    hf.2 1 (Or.inl rfl) _ _ ⟨by decide,Or.inr (by decide)⟩
  have hct := RnLimitRowCode.cov_source_top hf
  have hw := value_lt_crossing_pair_source hR hrc hpair.1 hpair.2 hbt hrt hct hk n
  exact hw.trans ((hf.1 (by change 1<3; decide)).trans_eq hft)

end LogicUnity.CrossRepo.RnSharedRootJump
