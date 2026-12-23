import LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl)
open JointPinsStageOne
open DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationShellTransition DotJointPinsAccumulationFrameLimit DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationFramePlateau
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationPlateauCompress

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a h : Ω}

/-- The only original-base-marked escape at a plateau with its unique
pin is its literal short roof. On a larger roof, testing the pin itself
would transport it into the plain ancestry if the limit moved down. -/
theorem plateau_row_or_literal_roof (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (P : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    {w k : Ω} (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (R : Reach a (y i)) (yt : y i ≤ t) (Md : Marked (Response n x y E E) (y n) d d) :
    (Marked (Response n x y E E) (y n) a a ∧ ∀ m ≤ n, x m ≤ a → x m = y m) ∨
      (y n = k ∧ y i = w) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Origins : ∀ a', PinnedFrom d a' a → Marked (Response n x y E E) (y n) a' a' :=
    fun _ T => (NP ⟨_,T⟩).elim
  obtain ⟨Floor,Fix⟩ := cofinal_origin_floor hreg C U M
    (PlainPrior.source_rows hreg P) e V si R yt Md Origins
  have Land : Marked (Response n x y E E) (y n) a (y i) :=
    ⟨{y i}, by simpa using e.shape.right _ _ si le_rfl,
      fun _ _ H S => Floor.trans_eq (H.pin _ si.le (S (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨u,⟨au,W⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | a ≤ w ∧ Marked (Response n x y E E) (y n) a w} ⟨y i,reach_le R,Land⟩
  have uy : u ≤ y i := le_of_not_gt (Min _ ⟨reach_le R,Land⟩)
  rcases au.eq_or_lt with rfl | au
  · refine .inl ⟨W,fun m sm xm => ?_⟩
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e W sm (E.symm ▸ FiniteLayer.base _)
    exact Fix _ sm L
  obtain ⟨v,Vv⟩ := exists_covBy_of_noMaxOrder u
  have Pin' := plateau_first_mark_pin hreg C M U (PlainPrior.source_rows hreg P)
    Good e V le_rfl si R yt au uy Vv Md Origins W (fun z az zw Z => Min _ ⟨az,Z⟩ zw)
  have da := M.choose_spec.1
  have at' := (reach_le Top.1).trans ht
  have Eu := plateau_pin_unique hreg U da at' P
    (show PinnedFrom d a u from ⟨da,au,_,Pin'⟩) (show PinnedFrom d a w from ⟨da,aw,_,Pin⟩)
  have wy : w ≤ y i := Eu.symm.trans_le uy
  have yY := e.shape.right _ _ si le_rfl
  have ky := le_of_not_gt (K.2 (wy.trans_lt yY))
  rcases ky.eq_or_lt with E' | L
  · exact .inr ⟨E'.symm,wy.eq_or_lt.resolve_right (fun g => K.2 g (yY.trans_eq E'.symm)) |>.symm⟩
  left
  have MarkA : Marked (Response n x y E E) (y n) a a := by
    obtain ⟨S,SL,ST⟩ := Md
    let T := {d,a,w,k,y i} ∪ S
    refine ⟨T, ?_, ?_⟩
    · intro z m
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl)|m
      exacts [da.trans (aw.trans (K.lt.trans L)),aw.trans (K.lt.trans L),K.lt.trans L,L,yY,SL _ m]
    intro F f Q I
    by_contra! Fa
    have dF := I (show d ∈ T by simp [T])
    have aF := I (show a ∈ T by simp [T])
    have wF := I (show w ∈ T by simp [T])
    have kF := I (show k ∈ T by simp [T])
    have yF := I (show y i ∈ T by simp [T])
    have Df := ST _ _ Q (Finset.subset_union_right.trans I)
    have Da := Df.trans_lt (Q.mono _ dF _ aF da)
    have Fx0 : Reach (f a) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨aF,yF⟩)
    have Fx : Reach (f a) (x i) := (Q.pin _ si.le yF) ▸ Fx0
    have PA := P _ Da Fa (Fx.lower Fa.le Floor)
    have Fw : f w ≤ x i := (wy.eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (Q.mono _ wF _ yF E).le)).trans_eq (Q.pin _ si.le yF)
    have Pc : PosCopy (x n) (x 0) F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
    have Pm := Pin.map Pc aF wF kF
    have Faw := Q.mono _ aF _ wF aw
    have Fk := (Q.bound _ kF).trans_le (e.shape.le _ le_rfl)
    have Md' : Marked (Response 1 (cons (f a) (fun _ => f k)) (cons (f w) (fun _ => f k)) E E)
        (f k) d d := by
      refine ⟨{d},fun z m => ?_,fun _ _ H I => (H.fix _ (I (by simp)) Da).ge⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact Da.trans (Faw.trans (Q.mono _ wF _ kF K.lt))
    have X := PA.row Pm (Fk.trans V) (i:=0) (by decide) Faw.le
      (Fw.trans ((e.shape.le _ si.le).trans yt)) Pm.reach Md'
    exact Faw.ne (X.2 0 (by decide) le_rfl)
  refine ⟨MarkA,fun m sm xm => ?_⟩
  rcases xm.eq_or_lt with Eq | L'
  · exact marked_finite e MarkA sm (Eq.symm ▸ FiniteLayer.base _)
  exact Fix _ sm L'

#print axioms plateau_row_or_literal_roof
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof
