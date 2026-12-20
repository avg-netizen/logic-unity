import LogicUnity.CrossRepo.JointPinsClosureFirstMove

/-!
# The first motion at a limit of region starts

A finite support through the successor of d can be shifted down
one step. Send d to a sufficiently late region start below d
and the successor to d itself. A proper pair at d has no earlier
movement. Rows supported lower use invariance along the reach.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

theorem RegionLimit.prior (L : RegionLimit q d t c)
    (e : E n x y) (k : y n < c) (j : i < n)
    (l : d ≤ y i) (u : y i ≤ t) (h : s < i) (r : y s < d) :
    x s = y s := by
  classical
  obtain ⟨b,g,z,_,T⟩ := L.2 _ r
  have U := (e.shape.right _ _ h j.le).trans (e.shape.right _ _ j le_rfl)
  obtain ⟨f,H,V⟩ := T.fixed _ _ _ e k i j (z.le.trans l) u {y s} (by simpa using U)
  exact (H.pin _ (h.le.trans j.le) (by simp)).symm.trans (V _ (by simp) g.le)

theorem RegionLimit.first_keep (L : RegionLimit q d t c) (g : p ≤ t)
    (k : t < c) (w : d ⋖ p) (v : b < d) (R : Reach b p)
    (O : OrderOn F f) (F' : ∀ z ∈ F, z ≤ p)
    (B : ∀ z ∈ F, z < d → z < b) (J : ∀ z ∈ F, z < d → f z = z)
    (D : f d = b) (P : f p = d)
    (e : E n x y) (M : On F n x y) : E n (f ∘ x) (f ∘ y) := by
  have U := image_shape e.shape O M
  have Y := F' _ (M _ le_rfl).2
  have X := (e.shape.le _ le_rfl).trans Y
  have W (i) (j : i < n) := w.le_of_lt ((e.shape.right _ _ j le_rfl).trans_le Y)
  by_cases N : ∃ i < n, y i = d
  · obtain ⟨i,j,m⟩ := N
    have H := L.pass (w.le.trans g) e (Y.trans_lt (g.trans_lt k)) j m
    have h (r) (z : r ≤ n) : x r = y r := by
      rcases lt_trichotomy r i with u|rfl|u
      · exact L.prior e (Y.trans_lt (g.trans_lt k)) j m.ge
          (m.le.trans (w.le.trans g)) u ((e.shape.right _ _ u j.le).trans_eq m)
      · exact H.trans m.symm
      have V := H.symm.trans_lt (e.shape.left _ _ u z)
      have T : y r ≤ p := z.eq_or_lt.elim (fun m => (congrArg y m).le.trans Y)
        (fun m => (W _ m).trans w.le)
      exact le_antisymm (e.shape.le _ z) (T.trans (le_of_not_gt (w.2 V)))
    exact (E.refl U.left).congr (fun _ _ => rfl) (fun _ u => congrArg f (h _ u))
  have Z (i) (j : i < n) := (W i j).lt_of_ne fun m => N ⟨_,j,m⟩
  have Lx (i) (j : i < n) := (e.shape.le _ j.le).trans_lt (Z i j)
  have big (s) (h : d ≤ s) (m : s ≤ p) :
      b ≤ f s ∧ f s ≤ s := by
    rcases h.eq_or_lt with rfl|r
    · rw [D]
      exact ⟨le_rfl,v.le⟩
    obtain rfl := le_antisymm m (le_of_not_gt (w.2 r))
    rw [P]
    exact ⟨v.le,w.le⟩
  have yr : f (y n) ≤ y n :=
    (lt_or_ge (y n) d).elim (fun r => (J _ (M _ le_rfl).2 r).le) (fun r => (big _ r Y).2)
  have K (i) (j : i < n) : y i < f (y n) :=
    (J _ (M _ j.le).2 (Z _ j)).ge.trans_lt (U.right _ _ j le_rfl)
  rcases lt_or_ge (x n) d with a|a
  · have A := e.weaken le_rfl ((J _ (M _ le_rfl).1 a).ge.trans (U.le _ le_rfl))
      yr K (.inr rfl)
    rw [Function.update_eq_self] at A
    refine A.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
    · exact (J _ (M _ le_rfl).1 a).symm
    · exact (J _ (M _ h.le).1 (Lx _ h)).symm
    · simp
    rw [Function.update_of_ne h.ne]
    exact (J _ (M _ h.le).2 (Z _ h)).symm
  have T := R.lower (v.le.trans (a.trans (e.shape.le _ le_rfl))) Y
  rcases Nat.eq_zero_or_pos n with rfl|j
  · have r : Reach (f (x 0)) (f (y 0)) := by
      rcases a.eq_or_lt with h|h
      · rw [←h,D]
        exact R.lower ((big _ (a.trans (e.shape.le _ le_rfl)) Y).1) (yr.trans Y)
      have G := le_antisymm X (le_of_not_gt (w.2 h))
      have H := le_antisymm Y (G.ge.trans (e.shape.le _ le_rfl))
      rw [G,H]
      exact JointPinsCoreHardWalls.reach_refl _
    exact r.congr (by intro i u; interval_cases i; rfl) (by intro i u; interval_cases i; rfl)
  have A := shorten_terminal e j T (v.le.trans a)
    (fun _ m => B _ (M _ m.le).2 (Z _ m)) (big _ a X).1 (U.le _ le_rfl) yr
  refine E.congr A ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · simp
  · rw [Function.update_of_ne h.ne]
    exact (J _ (M _ h.le).1 (Lx _ h)).symm
  · simp
  rw [Function.update_of_ne h.ne]
  exact (J _ (M _ h.le).2 (Z _ h)).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.first_keep
