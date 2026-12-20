import LogicUnity.CrossRepo.JointPinsClosureClusterShared
import LogicUnity.CrossRepo.JointPinsClosureClusterLower

/-!
# Lowering a diagram while fixing tested points below the first accumulation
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
variable (T : ClusterTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

theorem ClusterTests.lower
    (H : SharedReach d j a l) (Q : l ≤ t)
    (R : Reach j w) (L : j ≤ u) (K : u ≤ w)
    (W : ∀ z ∈ F, z ≤ w)
    (Z : ∀ G : Finset Ω, (∀ z ∈ G, z < c) →
      ∃ s f, PosCopy s d G f ∧ f d ≤ p ∧ p ≤ f p ∧ f u < j ∧ P j (f w)) :
    ∃ s f, PosCopy s j F f ∧ f u < j ∧ P j (f w) ∧ f w ≤ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let B := insert (max p a) (F.filter (· < j))
  have b₀ : B.Nonempty := Finset.insert_nonempty _ _
  have h₀ : B.max' b₀ < j := (Finset.mem_insert.mp (B.max'_mem b₀)).elim
    (fun e => e.trans_lt (max_lt T.smaller H.below)) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨b,g,h,A,T₀⟩ := D.tail _ h₀
  have t' := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have b₁ := (le_max_left _ _).trans_lt t'
  have b₂ := (le_max_right _ _).trans_lt t'
  have b₃ := T.base.trans_lt b₁
  obtain ⟨k,X⟩ := exists_covBy_of_noMaxOrder b
  have r := le_of_not_gt (X.2 h)
  have E := H.common _ b₃ h A
  have L' := L.trans K
  have B' := (H.top.2 H.to_limit).trans Q
  have D' := T₀.restrict b₃.le E (Q.trans_lt U.base.bound) Q
    (.inr X) (QuietObstruction.safe_succ hreg U
      ⟨_,pull_reach hreg M.choose_spec A b₃ X⟩ X (r.trans B'))
  obtain ⟨v,l₀,A',i,T'⟩ := T.earlier b b₁ h A
  let G := {o,d,p,b,k,j,u,w} ∪ F
  have z₀ (z) (m : z ∈ G) : z ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,D.low.le.trans L',T.smaller.le.trans L',h.le.trans L',
      r.trans L',L',K,le_rfl,W _ m]
  obtain ⟨s,f,Q',fd,fp,fu,fw⟩ := Z (G ∪ A') (fun _ m => (Finset.mem_union.mp m).elim
    (fun z => (z₀ _ z).trans_lt (T.low R)) (fun z => (i _ z).trans_lt l₀))
  have fb := T' Finset.subset_union_right Q' fd fp
  have P' := Q'.restrict (show G ⊆ G ∪ A' from Finset.subset_union_left)
  have J : j ∈ G := by simp [G]
  have U' : u ∈ G := by simp [G]
  have Y' : w ∈ G := by simp [G]
  have B₁ : b ∈ G := by simp [G]
  have fj := L.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fu)
    (fun z => (P'.mono _ J _ U' z).trans fu)
  have A₁ := b₂.le.trans (fb.trans (P'.mono _ B₁ _ J h).le)
  have fR : Reach (f j) (f w) := P'.keep _ _ _ R (fun _ _ => ⟨J,Y'⟩)
  have fL := H.sub A₁ fj.le fR
  have L₁ := H.top.2 (reach_trans H.to_limit R)
  have y₀ (z) (m : z ∈ G) : f z ≤ l := (z₀ _ m).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans fL) (fun k => (P'.mono _ m _ Y' k).le.trans fL)
  have Z' := D'.reset_le hreg U Q P' (by simp [G]) (by simp [G]) B₁ (by simp [G])
    fb (fd.trans (b₁.le.trans X.le)) (fun _ m => (z₀ _ m).trans L₁) y₀
  have Z₁ := Z'.restrict (show F ⊆ G from fun _ m => by simp [G,m])
  obtain ⟨z,G',I,_⟩ := D.cofinal _ h
  have rk := (le_of_not_gt (X.2 G')).trans_lt I
  have E₁ : restoreThrough k f u = f u := if_neg (rk.trans_le L).not_ge
  have E₂ : restoreThrough k f w = f w := if_neg (rk.trans_le L').not_ge
  refine ⟨_,_,⟨Z₁.mono,?_,Z₁.bound,Z₁.keep⟩,E₁.trans_lt fu,by rw [E₂]; exact fw,
    E₂.le.trans fL⟩
  intro z m q
  exact if_pos ((B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,q⟩))).trans
    (g.le.trans X.le))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.lower
