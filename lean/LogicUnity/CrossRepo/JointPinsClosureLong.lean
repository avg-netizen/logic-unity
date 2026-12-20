import LogicUnity.CrossRepo.JointPinsClosureRigid

/-!
# A mixed proper high pin forces arbitrarily long chains at the cut itself

The high pin guards the cut in every test. A finite chain at the cut
thus copies to a chain at a roof still reached by the cut. Every point
in that chain is below the new leading value, so each edge descends
back to the original cut. This works for any reach-minimal cut.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsCoreHardWalls (Min1E)

def Short (z a : Ω) : Prop := ∀ p < a, ∃ k, ¬ Chain z a k p

def Separate (a : Ω) : Prop :=
  ∀ n (x y : ℕ → Ω), E n x y → Reach a (y n) →
    (∃ j < n, a ≤ x j) → ∀ i < n, y i < a → x i = y i

include hreg in
theorem chain_descent (R : Reach a b) {z : Ω} (h : Chain z b n p) (l : p < a) :
    Chain (o) a n p := by
  induction h with
  | base => exact .base l
  | step e _ ih =>
    exact .step (descend hreg e.2 R (i:=1) (by decide) l e.1) (ih (e.1.trans l))

include hreg in
theorem unbounded_at_cut (D : Min1E a) (e : E n x y) (R : Reach a (y n))
    (h : s < n) (high : a ≤ x s) {i : ℕ} (j : i < n)
    (low : y i < a) (v : x i < y i) (k : ℕ) : Chain (o) a k (x i) := by
  classical
  have u := descend hreg e R j low v
  induction k with
  | zero => exact .base (v.trans low)
  | succ k ih =>
    have g : Chain (o) a (k+1) (y i) := .step u ih
    obtain ⟨A,m,B,K⟩ := g.remember (u.lo.trans (v.trans low))
    let F := insert a A
    have l : A ⊆ F := Finset.subset_insert _ _
    have z : a ∈ F := Finset.mem_insert_self _ _
    have r := (high.trans (e.shape.le _ h.le)).trans_lt (e.shape.right _ _ h le_rfl)
    obtain ⟨f,H,t⟩ := ward D e R h high (F:=F) (by
      intro b w
      rcases Finset.mem_insert.mp w with rfl|w
      · exact r
      exact (B _ w).trans_lt r)
    have ma := H.pin _ j.le (l m)
    have T := R.lower (t _ z le_rfl) ((H.bound _ z).le.trans (e.shape.le _ le_rfl))
    have M : PosCopy (x n) (x 0) F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have Y := K _ _ _ (M.restrict l)
    rw [ma] at Y
    exact chain_descent hreg T Y (v.trans low)

include hreg in
theorem separate_of_short (D : Min1E a) (H : Short (o) a) : Separate a := by
  rintro n x y e R ⟨s,h,h'⟩ i j low
  rcases (e.shape.le _ j.le).eq_or_lt with eq|v
  · exact eq
  obtain ⟨k,K⟩ := H _ (v.trans low)
  exact (K (unbounded_at_cut hreg D e R h h' j low v k)).elim

theorem terminal_at {F : Finset Ω} (e : E n x y) (R : Reach a (y n))
    (pos : 0 < n) (j : a ≤ x n) (mem : ∀ i < n, x i ∈ F ∧ y i ∈ F)
    (low : ∀ u ∈ F, u < a) :
    At n x y a a := by
  have d := interval_type R low j (e.shape.le _ le_rfl) le_rfl
  exact (d n x y pos mem).mp (At.source e)

theorem carried (e : E n x y) (R : Reach a (y n)) (pos : 0 < n)
    (j : a ≤ x n) (low : ∀ i < n, y i < a)
    {f : Ω → Ω} (t : a ≤ f (x n)) (m : f (x n) ≤ f (y n)) (Q : Reach a (f (y n))) :
    E n (resetAt a f ∘ x) (resetAt a f ∘ y) := by
  classical
  let F := (Finset.range n).image x ∪ (Finset.range n).image y
  have u : ∀ i < n, x i ∈ F ∧ y i ∈ F :=
    fun _ k => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr k)),Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr k))⟩
  have b : ∀ r ∈ F, r < a := by
    intro r w
    rcases Finset.mem_union.mp w with w|w
    · obtain ⟨i,d,rfl⟩ := Finset.mem_image.mp w
      have i1 := Finset.mem_range.mp d
      exact (e.shape.le _ i1.le).trans_lt (low i i1)
    obtain ⟨i,d,rfl⟩ := Finset.mem_image.mp w
    exact low _ (Finset.mem_range.mp d)
  have A := terminal_at e R pos j u b
  have B := (interval_type Q b t m le_rfl n x y pos u).mpr A
  refine E.congr B ?_ ?_
  · intro i k
    rcases k.eq_or_lt with rfl|k
    · simp [resetAt,j.not_gt]
    simp [k.ne,resetAt,(e.shape.le _ k.le).trans_lt (low i k)]
  intro i k
  rcases k.eq_or_lt with rfl|k
  · simp [resetAt,(j.trans (e.shape.le _ le_rfl)).not_gt]
  simp [k.ne,resetAt,low i k]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.unbounded_at_cut
#print axioms LogicUnity.CrossRepo.JointPinsClosure.separate_of_short
#print axioms LogicUnity.CrossRepo.JointPinsClosure.carried

