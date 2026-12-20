import LogicUnity.CrossRepo.JointPinsClosureIsolated

/-!
# Shortening terminal pairs next to an initial reach

When the successor occurs at the terminal pair, its copied value
can be reset to the successor. This uses the reach interval when
the proper entries lie strictly below its start. At an immediately
preceding pin the response itself is already bounded.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem shorten_terminal (e : E n x y) (pos : 0 < n) (R : Reach q (y n))
    (k : q ≤ x n) (l : ∀ i < n, y i < q) (s : q ≤ a) (j : a ≤ b) (u : b ≤ y n) :
    At n x y a b := by
  classical
  let F := (Finset.range n).image x ∪ (Finset.range n).image y
  have m : ∀ i < n, x i ∈ F ∧ y i ∈ F :=
    fun _ k => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr k)),Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr k))⟩
  have B : ∀ r ∈ F, r < q := by
    intro r w
    rcases Finset.mem_union.mp w with w|w
    · obtain ⟨i,d,rfl⟩ := Finset.mem_image.mp w
      have h := Finset.mem_range.mp d
      exact (e.shape.le _ h.le).trans_lt (l i h)
    obtain ⟨i,d,rfl⟩ := Finset.mem_image.mp w
    exact l _ (Finset.mem_range.mp d)
  exact (interval_type R B s j u n x y pos m).mpr (terminal_at e R pos k m B)

theorem shorten_after_pin (w : q ⋖ p) (e : E n x y)
    (j : i < n) (k : x i = q) (h : y i = q)
    (l : ∀ u < n, y u < p) : At n x y p p := by
  classical
  have pos : 0 < n := Nat.zero_lt_of_lt j
  have b := h.symm.trans_lt (e.shape.right _ _ j le_rfl)
  have r : p ≤ y n := le_of_not_gt (w.2 b)
  have G (u) (v : u < n) := (e.shape.le _ v.le).trans_lt (l u v)
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro u s z m
    rw [Function.update_of_ne (z.trans_le m).ne]
    rcases m.eq_or_lt with rfl|m
    · rw [Function.update_self]; exact G _ z
    rw [Function.update_of_ne m.ne]; exact e.shape.left _ _ z m.le
  · intro u s z m
    rw [Function.update_of_ne (z.trans_le m).ne]
    rcases m.eq_or_lt with rfl|m
    · rw [Function.update_self]; exact l _ z
    rw [Function.update_of_ne m.ne]; exact e.shape.right _ _ z m.le
  · intro u m
    rcases m.eq_or_lt with rfl|m
    · simp
    rw [Function.update_of_ne m.ne,Function.update_of_ne m.ne]; exact e.shape.le _ m.le
  intro F L
  rw [Function.update_self] at L
  obtain ⟨f,H⟩ := e.respond (insert q F) (by
    intro z k
    rcases Finset.mem_insert.mp k with rfl|k
    exacts [b,(L _ k).trans_le r])
  have m := Finset.subset_insert q F
  have Q := (H.pin i j.le (by simp [h])).trans k
  rw [h] at Q
  have Z : PosCopy (x n) (x 0) (insert q F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have T := Z.restrict m
  refine ⟨f,T.mono,?_,?_,?_,T.keep⟩
  · rw [Function.update_of_ne pos.ne]
    exact T.fix
  · intro u s
    rcases s.eq_or_lt with rfl|s
    · rw [Function.update_self]
      exact fun t => (lt_irrefl p (L _ t)).elim
    rw [Function.update_of_ne s.ne,Function.update_of_ne s.ne]
    exact fun t => H.pin u s.le (m t)
  intro z u
  rw [Function.update_self]
  rcases (w.le_of_lt (L _ u)).eq_or_lt with rfl|s
  · exact Q.trans_lt w.lt
  exact (H.mono _ (m u) _ (Finset.mem_insert_self _ _) s).trans (Q.trans_lt w.lt)

theorem shorten_equal (w : q ⋖ p) (e : E n x y) (R : Reach q (y n))
    (k : p ≤ x n) (l : ∀ i < n, y i < p)
    (K : ∀ i < n, y i = q → x i = q) : At n x y p p := by
  rcases Nat.eq_zero_or_pos n with rfl|r
  · exact (E.refl (n:=0) (x:=fun _ => p) (by omega)).congr
      (by intro i s;interval_cases i;simp) (by intro i s;interval_cases i;simp)
  by_cases h : ∃ i < n, y i = q
  · obtain ⟨i,j,t⟩ := h
    exact shorten_after_pin w e j (K i j t) t l
  exact shorten_terminal e r R (w.le.trans k) (fun i j =>
    (w.le_of_lt (l _ j)).lt_of_ne fun d => h ⟨i,j,d⟩) w.le le_rfl
      (k.trans (e.shape.le _ le_rfl))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.shorten_equal
