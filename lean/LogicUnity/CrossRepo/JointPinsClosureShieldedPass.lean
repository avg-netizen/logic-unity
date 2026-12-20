import LogicUnity.CrossRepo.JointPinsClosureShieldedBound

/-!
# An ordinary passage below the original top with no action test on the earlier passages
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.early (g : v < t)
    (maximal : ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u) :
    c = t ∧ ∃ j, FiniteLayer v j ∧ Passage d a j t δ ∧ ShieldedLevel d a δ j := by
  obtain ⟨z,Y,T⟩ := D.bounded hreg g maximal
  by_cases M : ∀ x, AnyMotion (o) d x → x ≤ c → x ≤ u'
  · have V := D.within.trans D.inside
    have G := (D.start hreg).trans_le D.ordered
    rcases le_or_gt w' v with k|k
    · have L := D.shield hreg g k
      obtain ⟨W,R⟩ := D.band.shielded_end hreg D.stuck D.unique D.least D.first
        D.second G V M (D.roof_le.trans k) g.le (fun h => (h.not_ge D.inside).elim) L
      exact ⟨W,_,FiniteLayer.base _,R,L⟩
    have eq := (D.short.resolve_right k.not_ge).1
    subst edge
    have h := (D.stop hreg).le_of_lt k
    have E := le_antisymm D.within h
    have L := (FiniteLayer.base v).next (show v ⋖ w' from E ▸ D.stop hreg)
    have K := le_of_not_gt ((D.stop hreg).2 (D.within.trans_lt g))
    have H := D.tail_shield hreg g L le_rfl K (fun _ l => ((D.stop hreg).le_of_lt l).trans V)
    obtain ⟨W,R⟩ := D.band.shielded_end hreg D.stuck D.unique D.least D.first
      D.second G V M le_rfl K (fun h => ⟨le_antisymm V ((D.stop hreg).le_of_lt h),rfl⟩) H
    exact ⟨W,_,L,R,H⟩
  push Not at M
  obtain ⟨x,F,k,h⟩ := M
  have xu := D.before hreg F h
  let S' := {x | AnyMotion (o) d x ∧ x ≤ c}
  have U : z ∈ upperBounds S' := fun _ i => T _ i.1 i.2
  obtain ⟨m,W,P⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds S') ⟨_,U⟩
  have xm := W (show x ∈ S' from ⟨F,k⟩)
  have z' := le_of_not_gt (P _ U)
  have l := xu.trans_le xm
  have G := (Y.down z').resolve_left l.not_gt
  have E : m ∈ S' := by
    obtain ⟨n,G⟩ := G
    cases n with
    | zero => exact (l.ne (iterSucc_zero.mp G)).elim
    | succ n =>
      obtain ⟨s,_,p⟩ := G
      by_contra N
      exact P s (show s ∈ upperBounds S' from fun _ i =>
        p.le_of_lt ((W i).lt_of_ne fun e => N (e ▸ i))) p.lt
  obtain ⟨⟨w₁,Q⟩,V⟩ := E
  have A := D.stuck.immediate hreg Q
  have k' := le_of_not_gt (A.2 ((V.trans D.band.high).lt_of_ne fun t =>
    D.stuck.no_top hreg (t ▸ Q)))
  have H := D.tail_shield hreg g (G.next A) (D.cover hreg (l.trans A.lt)) k' (fun _ l => (A.le_of_lt l).trans V)
  obtain ⟨R,B⟩ := D.band.shielded_end hreg D.stuck D.unique D.least D.first Q
    ((D.start hreg).trans (D.ordered.trans_lt (h.trans_le xm))) V (fun _ j k => W ⟨j,k⟩) le_rfl k'
    (fun h => ⟨le_antisymm V (A.le_of_lt h),rfl⟩) H
  exact ⟨R,_,G.next A,B,H⟩

omit D in
theorem ProperBand.greatest_window (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : UniqueInputs hreg d a c)
    (N : ¬Passable (fun _ _ => True) d t δ) :
    ∃ b r u w v, ShieldedWindow hreg q d a p c t δ b r u w v ∧
      ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u := by
  have Y : ¬NearLayer a c :=
    fun V => B.infinite hreg U (V.resolve_left (B.step.le.trans B.low).not_gt)
  obtain ⟨b,k,L⟩ := layer_end Y
  have E : AnyMotion (o) d b := by
    by_cases Z : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b
    · rcases B.bounded_last hreg U M L k Z with ⟨z,r,T⟩|V
      · obtain rfl := T.eq_top hreg (finite_end_bound hreg U J).1
        exact (N ⟨_,_,T.passage hreg J,.inr trivial⟩).elim
      exact V
    push Not at Z
    obtain ⟨z,⟨s,T⟩,j,l⟩ := Z
    have R := (B.limit_liftable hreg U L k).terminal
      (Reach.lower B.top.1 (L.lt.trans l).le j) l.le
    exact R.pull_motion hreg l.le T (B.first.lt.trans L.lt)
  obtain ⟨s,Q⟩ := E
  obtain ⟨u,⟨w,H⟩,R⟩ := B.greatest_shield hreg U K J M L Q k
  obtain ⟨v,T⟩ := H.window hreg
  exact ⟨_,_,_,_,_,T,fun _ e => R e⟩

omit D in
theorem ProperBand.separated_top (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : SeparatedInputs hreg d a c)
    (N : ¬Passable (fun _ _ => True) d t δ) :
    c = t ∧ ∃ b r u w, ShieldedInterval hreg q d a p c t δ b r u w t := by
  obtain ⟨b,r,u,w,v,T',R⟩ := B.greatest_window hreg U M J (SpacedInputs.unique hreg (K.spaced hreg) M.1) N
  have T := T'.single hreg K
  rcases (T.upper hreg).eq_or_lt with h|h
  · subst v
    exact ⟨le_antisymm B.high T.inside,_,_,_,_,T⟩
  obtain ⟨_,_,_,V,_⟩ := T.early hreg h R
  exact (N ⟨_,_,V,.inr trivial⟩).elim

omit D in
theorem ProperBand.only_top (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages (fun _ _ => True) q d t δ)
    (N : ¬Passable (fun _ _ => True) d t δ) :
    c = t ∧ ∃ b r u w, ShieldedInterval hreg q d a p c t δ b r u w t :=
  B.separated_top hreg U M J (B.separated hreg U K M) N

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.early
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.only_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.greatest_window
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.separated_top
