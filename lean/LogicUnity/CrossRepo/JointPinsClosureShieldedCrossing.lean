import LogicUnity.CrossRepo.JointPinsClosureShieldedRestart

/-!
# Only the original top can be crossed above the shielded input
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

theorem ShieldedExit.after (M : Motion a l j k) (X : u ≤ j) (Y : k ≤ v) (wide : v < l) :
    w' ≤ k := by
  classical
  by_contra! g
  have Z := X.trans_lt (M.1.trans M.hi)
  have T : Marked (Response 2 (triple a j l) (triple a k l) E E) l u u := by
    refine ⟨{a,u,k},?_,?_⟩
    · intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [(D.start hreg).trans Z,Z,M.hi]
    intro F f P I
    have A : a ∈ F := I (by simp)
    have U : u ∈ F := I (by simp)
    have B : k ∈ F := I (by simp)
    have R : Reach (f u) (f k) := P.keep _ _ _
      ((D.reach hreg).lower (X.trans M.1.le) Y) (fun _ _ => ⟨U,B⟩)
    have fa : f a = a := P.pin 0 (by decide) A
    have fk : f k = j := P.pin 1 (by decide) B
    rw [fk] at R
    exact le_of_not_gt fun t => D.no_age hreg t
      ((R.lower t.le X).param (fa.symm.trans_lt (P.mono _ A _ U (D.start hreg))))
  have B' : ∃ y, y < l ∧ PairTest d u j y := by
    rcases le_or_gt w' v with h|h
    · exact ⟨_,h.trans_lt wide,D.blocks X (M.1.trans g)⟩
    have H := (D.short.resolve_right h.not_ge).2 X (M.1.trans_le ((D.outside hreg h).le_of_lt g))
    exact ⟨_,D.within.trans_lt wide,H⟩
  obtain ⟨_,q',z,g',k',⟨A,L,I⟩,Y⟩ := B'
  rcases le_or_gt k z with m|m
  · exact M.1.ne (Y M.2 (i:=1) (by decide) rfl m q')
  obtain ⟨B,N,W⟩ := T
  let F := {d,z,k} ∪ (A ∪ B)
  have D' : d ∈ F := by simp [F]
  have J : z ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  obtain ⟨f,H⟩ := M.2.respond F (by
    intro x p
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with (rfl|rfl|rfl)|p|p
    exacts [D.motion.1.trans Z,k'.trans_lt q',M.hi,(L _ p).trans_lt q',N _ p])
  have P : PosCopy l d F f := ⟨H.mono,fun _ m t => H.fix _ m (t.trans D.first.1),
    H.bound,H.keep⟩
  have G := I _ (fun _ m => by simp [F,m]) _ _ P (H.fix _ D' D.first.1)
    (W _ _ H (fun _ m => by simp [F,m]))
  exact (g'.trans G).not_gt ((H.mono _ J _ K m).trans_eq (show f k = j from H.pin 1 (by decide) K))

theorem ShieldedExit.crossing (M : Motion a l j k) (X : j ≤ v) (Y : v < l) (Z : l < δ) :
    w' < v ∧ u < j ∧ k < v ∧ Age a k v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder k
  have z := (D.level.blocks (age_motion M) X).lt_of_ne (by
    intro e
    exact h.lt.not_ge ((show PrefixLevel a k from e.symm ▸ D.level).blocks
      (motion_roof_age (M.trim h) h) M.1.le))
  have K := le_of_not_gt fun x => D.stays hreg M x (D.up hreg |>.le.trans Y.le) Z
  have L := K.trans_lt M.1
  have g := (le_of_not_gt (D.step.2 L)).trans_lt z
  have A := age_predecessor (D.start hreg) D.step D.age g
  have W := (D.after hreg M K z.le Y).trans_lt z
  refine ⟨W,K.lt_of_ne ?_,z,age_part hreg A L.le z.le le_rfl⟩
  intro EQ
  subst j
  classical
  let F : Finset Ω := {a,u,k}
  have X : a ∈ F := by simp [F]
  have U : u ∈ F := by simp [F]
  have Y : k ∈ F := by simp [F]
  obtain ⟨f,Q⟩ := M.2.respond F (by
    intro j m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans M.hi),M.1.trans M.hi,M.hi])
  have P : PosCopy l a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have fa : f a = a := Q.pin 0 (by decide) X
  have fk : f k = u := Q.pin 1 (by decide) Y
  have V := (age_part hreg A le_rfl M.1.le z.le).map P X U Y
  rw [fa,fk] at V
  exact D.no_age hreg ((P.mono _ U _ Y M.1).trans_eq fk) V

theorem ShieldedExit.cross_top (M : Motion a l j k) (X : j ≤ v) (Y : v < l) (Z : l < δ) :
    v = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨s',h'⟩ := exists_covBy_of_noMaxOrder s
  obtain ⟨g,G,z,A⟩ := D.crossing hreg M X Y Z
  have P := high_shorten M D.level A z Y h
  have R := D.local_restart hreg g h h'
  have N : ¬FixedBetween u v s' := fun J =>
    M.1.ne (J _ _ _ P.motion.2 h.lt h'.lt 1 (by decide) G X)
  obtain ⟨_,_,T,B⟩ := R.local_child hreg N
  exact (D.upper hreg).eq_or_lt.resolve_right fun l =>
    (finite_end_bound hreg D.stuck D.least).1 _ _ (T.sub.trans_lt l) _ B

theorem ShieldedExit.no_cross (z : v < t) (M : Motion a l j k)
    (X : j ≤ v) (Y : v < l) (Z : l < δ) : False :=
  z.ne (D.cross_top hreg M X Y Z)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.crossing
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.cross_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.no_cross
