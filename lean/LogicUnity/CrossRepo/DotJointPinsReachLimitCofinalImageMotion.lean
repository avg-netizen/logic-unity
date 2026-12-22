import LogicUnity.CrossRepo.DotJointPinsReachLimitVariableImage
import LogicUnity.CrossRepo.JointPinsClosureMovingSup
import LogicUnity.CrossRepo.JointPinsRaiseMaximum

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalImageMotion
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitVariableImage
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b β d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- A bounded family of compression images in the same reach
class yields an exact motion at the immediate successor roof.
The response need not itself have exact image β: on this
clipped test w is the top, so reach lets its image be raised
to β without changing any other point. -/
theorem uniform_bounded_images_supply_successor_motion
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a < w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (Aβ : a ≤ β) (BW : β < w) (K : w ⋖ k)
    (Rw : Reach w l) (Images : UniformImage a w n x y (· ≤ β)) :
    Motion d k β w := by
  classical
  have DB := M.choose_spec.1.trans_le Aβ
  refine ⟨BW,unfold_E.mpr ⟨trip_shape DB BW.le K.lt,?_⟩⟩
  intro F FL
  let G := {d,w,l} ∪ F
  have FG : F ⊆ G := Finset.subset_union_right
  have WG : w ∈ G := by simp [G]
  have LG : l ∈ G := by simp [G]
  obtain ⟨f,Pos,Fd,_,FW,LL,Small⟩ := normalized_compression_at_variable_image hreg U M Q
    Top Lt Rows e V s R Yt AW.le WL L Md Marks Wm AW Images G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m
      exacts [DB.le.trans (BW.le.trans WL),WL,le_rfl,(K.le_of_lt (FL _ m)).trans WL])
  have RL : Reach (f w) l := LL ▸ Pos.keep _ _ _ Rw (fun _ _ => ⟨WG,LG⟩)
  have Rβ : Reach (f w) β := RL.lower FW (BW.le.trans WL)
  have FL' (z) (m : z ∈ F) : z ≤ w := K.le_of_lt (FL _ m)
  let g := Function.update f w β
  refine ⟨g,JointPinsRoom.OrderOn.top (Pos.restrict FG).mono FL' FW,?_,?_,?_,?_⟩
  · intro z m Z
    exact (Function.update_of_ne (Z.trans (DB.trans BW)).ne _ _).trans (Pos.fix _ (FG m) Z)
  · intro z Z m
    interval_cases z
    · exact (Function.update_of_ne (DB.trans BW).ne _ _).trans Fd
    · exact Function.update_self ..
    · exact (lt_irrefl _ (FL _ m)).elim
  · intro z m
    rcases (FL' _ m).eq_or_lt with rfl|Z
    · exact (show g z = β from Function.update_self ..).trans_lt (BW.trans K.lt)
    exact (show g z = f z from Function.update_of_ne Z.ne _ _).trans_lt ((Small _ (FG m) Z).trans (Aβ.trans_lt (BW.trans K.lt)))
  intro n x y e On
  exact (top_iff (Pos.restrict FG).mono FL' On Rβ).mpr
    (Pos.keep _ _ _ e (fun _ m => ⟨FG (On _ m).1,FG (On _ m).2⟩))

include hreg in
/-- The unattained least image is a real active reach
limit whenever the marked output reaches the stable horizon.
This supplies an active root, not just a supremum of ordinals. -/
theorem cofinal_image_limit_is_active
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a < w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (Aβ : a ≤ β) (BL : β ≤ l) (K : w ⋖ k) (KL : k ≤ l)
    (P : DirectPin a w k) (Rw : Reach w l)
    (Images : ∀ z < β, UniformImage a w n x y (fun u => z < u ∧ u < β)) :
    Reach β l ∧ ReachCofinal β β ∧ AnyMotion (o) d β := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have DB := da.trans_le Aβ
  have Each (z : Ω) (Z : z < β) : ∃ b, z < b ∧ b < β ∧ Reach b l ∧ AnyMotion (o) d b := by
    let F : Finset Ω := {d,a,w,k,l}
    have FL (x) (m : x ∈ F) : x ≤ l := by
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      exacts [da.le.trans (AW.le.trans WL),AW.le.trans WL,WL,KL,le_rfl]
    obtain ⟨f,Pos,FD,FA,⟨LZ,LB⟩,LL,Small⟩ := normalized_compression_at_variable_image hreg U M Q
      Top Lt Rows e V s R Yt AW.le WL L Md Marks Wm AW (Images _ Z) F FL
    have RA := P.map Pos (by simp [F]) (by simp [F]) (by simp [F])
    have Fa := Small a (by simp [F]) AW
    have Rh : Reach (f a) a := RA.reach.lower Fa.le FA
    have DF := FD.symm.trans_lt (Pos.mono _ (by simp [F]) _ (by simp [F]) da)
    have Act := (ChainActive.before hreg (.inr M) Rh DF.le).resolve_left DF.ne'
    exact ⟨f w,LZ,LB,LL ▸ Pos.keep _ _ _ Rw (fun _ _ => ⟨by simp [F],by simp [F]⟩),
      RA.active hreg Act (Pos.mono _ (by simp [F]) _ (by simp [F]) AW)⟩
  have Rβ : Reach β l := by
    apply reach_of_ages hreg ((botElem_le hreg _).trans_lt DB) BL
    intro z Z
    obtain ⟨b,ZB,BB,Rb,_⟩ := Each _ Z
    exact JointPinsLaneThresholds.E1_of_reach ZB BB.le BL Rb
  have Cof : ReachCofinal β β := by
    intro z Z
    obtain ⟨b,ZB,BB,Rb,_⟩ := Each _ Z
    exact ⟨b,ZB,BB,Rb.lower BB.le BL⟩
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder β
  refine ⟨Rβ,Cof,c,motion_at_sup hreg ((botElem_le hreg _).trans_lt U.limit.1) DB C ?_⟩
  intro z Z
  obtain ⟨b,ZB,BB,Rb,Mb⟩ := Each _ Z
  exact ⟨b,ZB,Rb.lower BB.le BL,Mb⟩

#print axioms uniform_bounded_images_supply_successor_motion
#print axioms cofinal_image_limit_is_active
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalImageMotion
