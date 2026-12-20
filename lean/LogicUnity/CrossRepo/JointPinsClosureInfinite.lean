import LogicUnity.CrossRepo.JointPinsClosurePair

/-!
# Infinitely many distinct lower outputs at one proper roof

For a mixed row and a later proper pin, consider all motions into
the left point at the left roof. Testing a finite set of them sends
the set, together with one extra point, back into this collection.
A specified pinned lower bound is preserved as well.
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


variable {i : ℕ}

include hreg in
theorem infinite_outputs_above (e : E n x y) (j : i < s) (k : s < n)
    (v : x i < y i) (d : a < x i) (P : PinnedBelowBelow (y n) a) :
    Set.Infinite {r | a < r ∧ Motion (o) (x s) r (x i)} := by
  classical
  intro H
  let U := H.toFinset
  have mem (r) : r ∈ U ↔ a < r ∧ Motion (o) (x s) r (x i) :=
    Set.Finite.mem_toFinset H
  let A := insert (x i) U
  obtain ⟨W,b,l,K⟩ := pin_test (d:=x 0) P
  let F := insert (o) (insert (x s) (insert (y s) (insert (y i) (A ∪ W))))
  have u : A ⊆ F := fun _ r => by simp [F,r]
  have z : W ⊆ F := fun _ r => by simp [F,r]
  have m : x i ∈ F := u (Finset.mem_insert_self _ _)
  have xs : x s ∈ F := by simp [F]
  have ys : y s ∈ F := by simp [F]
  have yi : y i ∈ F := by simp [F]
  have Z : o ∈ F := by simp [F]
  have t := e.shape.right _ _ k le_rfl
  have t' := v.trans (e.shape.right _ _ (j.trans k) le_rfl)
  obtain ⟨f,D⟩ := e.respond F (by
    intro r h
    simp only [F,A,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|rfl|rfl|rfl|(rfl|h)|h
    exacts [(botElem_le hreg _).trans_lt t,(e.shape.le _ k.le).trans_lt t,t,
      e.shape.right _ _ (j.trans k) le_rfl,t',((mem _).mp h).2.1.trans t',l _ h])
  have G : PosCopy (y n) (x 0) F f :=
    ⟨D.mono,D.fix,fun _ h => (D.bound _ h).trans_le (e.shape.le _ le_rfl),D.keep⟩
  have T := send_map hreg (pair_send hreg e j k.le v) G Z xs ys m yi
  have B := D.pin s k.le ys
  have Q := D.pin i (j.trans k).le yi
  rw [B,Q] at T
  have R := (D.mono _ m _ yi v).trans_eq Q
  have sub : A.image f ⊆ U := by
    intro y hy
    obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp hy
    have X := u h
    apply (mem _).mpr
    have h' : a < r := (Finset.mem_insert.mp h).elim
      (fun t => d.trans_eq t.symm) fun w => ((mem _).mp w).1
    refine ⟨(K _ z f G).trans_lt (D.mono _ (z b) _ X h'),?_⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact send_up hreg T R (T.shape.le 2 le_rfl) le_rfl (e.shape.left _ _ j k.le)
    have V := ((mem _).mp h).2
    have J := send_map hreg V.2 G Z xs xs X m
    exact send_up hreg (E.comp J T) ((D.mono _ X _ m V.1).trans R)
      (T.shape.le 2 le_rfl) le_rfl (e.shape.left _ _ j k.le)
  have inj : Set.InjOn f A := by
    intro r r' s s' eq
    rcases lt_trichotomy r s with h|h|h
    · exact ((D.mono _ (u r') _ (u s') h).ne eq).elim
    · exact h
    exact ((D.mono _ (u s') _ (u r') h).ne eq.symm).elim
  have bad := Finset.card_le_card sub
  have out : x i ∉ U := fun h => (lt_irrefl _) ((mem _).mp h).2.1
  rw [Finset.card_image_of_injOn inj,show A = insert (x i) U from rfl,Finset.card_insert_of_notMem out] at bad
  omega

include hreg in
theorem infinite_outputs (e : E n x y) (j : i < s) (k : s < n)
    (v : x i < y i) : Set.Infinite {r | Motion (o) (x s) r (x i)} := by
  obtain ⟨_,_,L⟩ := level_bottom hreg
  have g := (descend hreg e (JointPinsCoreHardWalls.reach_refl _) (j.trans k)
    (e.shape.right _ _ (j.trans k) le_rfl) v).lo
  have P := leastTop_pinnedBelowBelow L
    ((g.trans v).trans (e.shape.right _ _ (j.trans k) le_rfl))
  exact (infinite_outputs_above hreg e j k v g P).mono (fun _ h => h.2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.infinite_outputs_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.infinite_outputs
