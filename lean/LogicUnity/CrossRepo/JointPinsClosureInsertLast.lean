import LogicUnity.CrossRepo.JointPinsClosureRestoreEnd

/-!
# Inserting the forced last input

If all proper sources are below q, a marked last input can be
turned into an additional proper pair. The earlier pairs are kept.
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


open JointPinsSuccInsertInduction (insertAt insertAt_lt insertAt_self insertAt_gt)

theorem insert_last_inc (L : ∀ i j, i < j → j ≤ n → x i < x j)
    (P : ∀ i < n, x i < q) (K : q < x n) :
    ∀ i j, i < j → j ≤ n+1 → insertAt n q x i < insertAt n q x j := by
  intro i j h u
  rcases lt_trichotomy j n with g|rfl|g
  · rw [insertAt_lt (h.trans g),insertAt_lt g]
    exact L _ _ h g.le
  · rw [insertAt_lt h,insertAt_self]
    exact P _ h
  obtain rfl : j = n + 1 := by omega
  rw [insertAt_gt g]
  rcases (show i ≤ n by omega).eq_or_lt with rfl|k
  · rw [insertAt_self]
    exact K
  rw [insertAt_lt k]
  exact L _ _ k le_rfl

theorem insert_last (e : E n x y) (l : 0 < n) (k : q < x n)
    (L : ∀ i < n, x i < q) (u : q ≤ b) (s : b < y n)
    (V : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (b ∈ F → f b = q)) :
    E (n+1) (insertAt n q x) (insertAt n b y) := by
  classical
  have J (i) (j : i < n) : y i < b := by
    obtain ⟨f,H,Z⟩ := V {y i,b} (by
      intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      exacts [e.shape.right _ _ j le_rfl,s])
    have A := H.pin i j.le (by simp)
    have B := Z (by simp)
    by_contra! w
    rcases w.eq_or_lt with w|w
    · exact (L i j).ne (A.symm.trans ((congrArg f w.symm).trans B))
    exact (L _ j).not_gt (B.ge.trans_lt ((H.mono _ (by simp) _ (by simp) w).trans_eq A))
  have X : insertAt n q x (n+1) = x n := insertAt_gt (Nat.lt_succ_self _)
  have Y : insertAt n b y (n+1) = y n := insertAt_gt (Nat.lt_succ_self _)
  refine unfold_E.mpr ⟨⟨insert_last_inc e.shape.left L k,
    insert_last_inc e.shape.right J s,?_⟩,?_⟩
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [X,Y]
      exact e.shape.le _ le_rfl
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|j
    · rw [insertAt_self,insertAt_self]
      exact u
    rw [insertAt_lt j,insertAt_lt j]
    exact e.shape.le _ j.le
  intro F B
  rw [Y] at B
  obtain ⟨f,H,A⟩ := V F B
  refine ⟨f,H.mono,?_,?_,?_,H.keep⟩
  · rw [insertAt_lt l]
    exact H.fix
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [Y]
      exact fun z => (lt_irrefl _ (B _ z)).elim
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|j
    · rw [insertAt_self,insertAt_self]
      exact A
    rw [insertAt_lt j,insertAt_lt j]
    exact H.pin _ j.le
  rw [X]
  exact H.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.insert_last
