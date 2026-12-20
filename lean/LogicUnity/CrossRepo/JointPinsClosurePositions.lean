import LogicUnity.CrossRepo.JointPinsClosureHeads

/-!
# Where terminal recurrence must fail

At a stage gap, suppose there is no low point with arbitrarily long
motion chains at the stage-one roof. One finite low support then
has the following property. For each prescribed lower bound on the
new roof a copy loses a moving row on that support when the low
coordinates are restored. At least one of its proper right pins
lies at or beyond the first failed parameter. The conclusion allows
additional finite tests to be prescribed in advance.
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


variable {F : Finset Ω} {f : Ω → Ω}

def Restored (a : Ω) (n : ℕ) (x y : ℕ → Ω) (f : Ω → Ω) : Prop :=
  At n x y (f a) (f a)

theorem supported_loss (e : Fits a F n x y) (Z : a ∈ insert a F)
    (v : PosCopy a p (insert a F) f) (h : ¬Restored a n x y f) :
    ∃ i < n, p ≤ y i := by
  by_contra! b
  obtain ⟨u,t,s,d,_⟩ := e
  have on' (i) (j : i ≤ n) : x i ∈ insert a F ∧ y i ∈ insert a F := by
    rcases j.eq_or_lt with rfl|j
    · rw [t,s]; exact ⟨Z,Z⟩
    exact ⟨Finset.mem_insert_of_mem (d _ j).1,Finset.mem_insert_of_mem (d _ j).2⟩
  apply h
  refine (v.keep _ _ _ u on').congr ?_ ?_
  · intro i j
    rcases j.eq_or_lt with rfl|j
    · simp [t]
    rw [Function.update_of_ne j.ne]
    exact v.fix _ (on' _ j.le).1 ((u.shape.le _ j.le).trans_lt (b _ j))
  intro i j
  rcases j.eq_or_lt with rfl|j
  · simp [s]
  rw [Function.update_of_ne j.ne]
  exact v.fix _ (on' _ j.le).2 (b _ j)

theorem loss_positions (gap : S < C) (D : Separate S) :
    let p := leastFailParam hreg gap
    ∃ F : Finset Ω, (∀ z ∈ F, z < S) ∧
      ∀ G : Finset Ω, ∀ b < S, ∃ f, PosCopy S p (insert (S) (F ∪ G)) f ∧
        b < f (S) ∧ f (S) < S ∧
        ∃ n x y, Fits S F n x y ∧ (∃ i < n, p ≤ y i) ∧ ¬Restored S n x y f := by
  classical
  intro p
  have nt : ¬ TerminalOnce S := fun T =>
    gap.ne ((iterCore_eq_coreLimit_iff_core hreg 1).mpr (core_of_one_anchor hreg D T))
  unfold TerminalOnce at nt
  push Not at nt
  obtain ⟨F,U,L,H,bad⟩ := nt
  obtain ⟨t,w,A,z,r,k⟩ := level_between hreg F
  obtain ⟨B,i,_,Btest⟩ := A.test (z:=p) (S)
  obtain ⟨d,_,u,_,s,_⟩ := first_slide hreg gap
  refine ⟨F,L,?_⟩
  intro G b l
  let V := insert (S) (F ∪ G)
  let W := insert w (insert (S) U)
  let P := V ∪ (W ∪ B)
  have j : V ⊆ P := Finset.subset_union_left
  have J : W ⊆ P := Finset.subset_union_left.trans Finset.subset_union_right
  have K : B ⊆ P := Finset.subset_union_right.trans Finset.subset_union_right
  have m : S ∈ P := j (by simp [V])
  have a : w ∈ P := J (by simp [W])
  obtain ⟨f,Cp,_,R,_⟩ := s P (o) ((botElem_lt_leastFailParam hreg gap).trans_le u) b l
  refine ⟨f,Cp.restrict j,R _ m le_rfl,Cp.bound _ m,?_⟩
  have fw : t < f w := (Btest P K f Cp).trans_lt (Cp.mono _ (K i) _ a z)
  have Cw := Cp.restrict J
  have Y : PosCopy S w W f := by
    refine ⟨Cw.mono,?_,Cw.bound,Cw.keep⟩
    intro v n h
    rcases Finset.mem_insert.mp n with eq|n
    · exact (h.ne eq).elim
    rcases Finset.mem_insert.mp n with eq|n
    · exact (h.not_ge (r.le.trans_eq eq.symm)).elim
    exact (h.not_ge (r.le.trans (H _ n))).elim
  have fail : ¬ Repeats S F (f (S)) :=
    bad w r f Y (fun _ e => (k _ e (L _ e)).trans_lt fw)
  unfold Repeats at fail
  push Not at fail
  obtain ⟨n,x,y,e,g⟩ := fail
  have q : insert (S) F ⊆ P := fun _ h => j (by
    rcases Finset.mem_insert.mp h with rfl|h
    · simp [V]
    simp [V,h])
  exact ⟨n,x,y,e,supported_loss e (by simp) (Cp.restrict q) g,g⟩

theorem high_terminal_pin (gap : S < C) (H : Short (o) S) :
    ∃ n x y, E n x y ∧ x n = S ∧ y n = S ∧ (∃ j < n, x j < y j) ∧
      ∃ i < n, leastFailParam hreg gap ≤ y i := by
  obtain ⟨_,_,q⟩ := loss_positions hreg gap
    (separate_of_short hreg (min1E_iterCore hreg 1) H)
  obtain ⟨_,_,_,_,n,x,y,⟨e,j,k,_,h⟩,m,_⟩ :=
    q ∅ _ (JointPinsStageTwoTest.stageOne_ne_bot hreg)
  exact ⟨n,x,y,e,j,k,h,m⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.loss_positions
#print axioms LogicUnity.CrossRepo.JointPinsClosure.high_terminal_pin

