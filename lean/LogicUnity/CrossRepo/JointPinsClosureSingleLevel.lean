import LogicUnity.CrossRepo.JointPinsClosureBottomReset

/-!
# From prefix levels to single fixed point tests

When a proper occurrence of q can be strengthened to responses
fixing its entire prefix, testing the full prefix gives no additional
lower levels, provided the successor roof lies in the ambient range.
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


variable {δ : Ω}

theorem one_anchor_row (g : o < q) (l : q < t) (w : t ⋖ b)
    (K : ¬LowerTest q t t) :
    E 2 (triple (o) q t) (triple (o) q b) := by
  classical
  unfold LowerTest at K
  push Not at K
  refine unfold_E.mpr ⟨⟨(trip_shape g le_rfl l).left,(trip_shape g le_rfl
    (l.trans w.lt)).right,?_⟩,?_⟩
  · intro i h
    interval_cases i
    exacts [le_rfl,le_rfl,w.le]
  intro F low
  let B := insert t F
  have T : t ∈ B := Finset.mem_insert_self _ _
  have L (z) (m : z ∈ B) := (Finset.mem_insert.mp m).elim Eq.le
    (fun k => w.le_of_lt (low _ k))
  obtain ⟨G,V,a,r,f,H,Q,R⟩ := K B L
  have I : F ⊆ G := fun _ m => V (Finset.mem_insert_of_mem m)
  have P := bottom_reset hreg H
  let h := Function.update f (o) (o)
  have ht : h t < t := (show h t = f t from
    Function.update_of_ne (g.trans l).ne' _ _).trans_lt R
  have D := P.restrict I
  refine ⟨h,D.mono,fun z _ l => (no_bottom hreg z l).elim,?_,?_,D.keep⟩
  · intro i k m
    interval_cases i
    · exact Function.update_self ..
    · exact (show h q = f q from Function.update_of_ne g.ne' _ _).trans Q
    exact (lt_irrefl b (low _ m)).elim
  intro z m
  rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|s
  · exact ht
  exact (P.mono _ (I m) _ (V T) s).trans ht

include hreg in
theorem AnchorThrough.single (A : AnchorThrough q δ) (l : q < t) (w : t ⋖ b)
    (h : b < δ) (P : PrefixLevel q t) : LowerTest q t t := by
  classical
  rcases (botElem_le hreg q).eq_or_lt with r|r
  · obtain ⟨F,L,T⟩ := P
    refine ⟨F,L,?_⟩
    intro B I a c f H Z
    exact T _ I _ _ _ H (fun z _ k => by
      rw [le_antisymm k (r.ge.trans (botElem_le hreg _))]
      exact Z)
  by_contra K
  have E' := one_anchor_row hreg r l w K
  have J := A _ _ _ E' h 1 (by decide) rfl
  exact (prefix_level_iff l w).mp P (J.age E' l)

include hreg in
theorem Region.single (T : Region q t δ) (P : PrefixLevel q a)
    (l : q < a) (w : a ⋖ b) (h : b < δ) : LowerTest q a a := by
  have D : AnchorThrough q δ := fun _ _ _ e v i j K =>
    T.fixed _ _ _ e v i j K.ge (K.le.trans T.lt.le)
  exact D.single hreg l w h P

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AnchorThrough.single
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.single
