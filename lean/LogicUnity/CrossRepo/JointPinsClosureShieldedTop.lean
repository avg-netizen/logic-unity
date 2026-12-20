import LogicUnity.CrossRepo.JointPinsClosureShieldedPass

/-!
# The sole obstruction to an ordinary passage has exactly one intervening start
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

theorem ShieldedExit.width (H : v = t) (k : l < δ) (g : j < l) : j ≤ v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',S'⟩ := exists_covBy_of_noMaxOrder t
  exact (S'.le_of_lt
    (g.trans_le (((finite_end_bound hreg D.stuck D.least).2 _ S').le_of_lt k))).trans_eq H.symm

theorem ShieldedExit.end_wide (H : v = t) : w' < v := by
  have h := D.within.lt_of_ne fun e => D.stuck.no_top hreg ((e.trans H) ▸ D.second)
  refine (le_of_not_gt fun g => (D.outside hreg g).2 h g).lt_of_ne ?_
  intro e
  apply D.stuck.moving
  intro n x y E h V i s g k
  exact (D.touch hreg E V
    (((e.trans H).trans_lt h).trans_le (E.shape.le _ le_rfl))
    (fun _ => D.width hreg H V) s g.le (k.trans_eq (e.trans H).symm)).1

theorem ShieldedExit.quiet_end (H : v = t)
    (e : E n x y) (l : w' < y n) (k : y n < δ)
    (s : i < n) (X : d ≤ x i) (Y : x i < u) : x i = y i :=
  (D.touch hreg e k l (fun _ => D.width hreg H k) s X (Y.le.trans (D.cut hreg).le)).1

theorem ShieldedExit.end_passage (H : v = t) : Passage a u w' t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wide := D.end_wide hreg H
  subst v
  obtain ⟨s',S'⟩ := exists_covBy_of_noMaxOrder t
  have P := D.local_restart hreg wide S'
    ((finite_end_bound hreg D.stuck D.least).2 _ S')
  refine ⟨(D.start hreg).le,P,?_,?_⟩
  · intro z g k R
    exact D.no_age hreg k ((R.lower k.le P.lt.le).param g)
  exact fun _ _ _ e l k _ s X => D.quiet_end hreg rfl e l k s (D.first.1.le.trans X)

theorem ShieldedExit.end_gap (H : v = t) (l : d < j) (m : j < u) (R : Reach j t) :
    j = a := by
  rcases lt_trichotomy j a with z|z|z
  · exact ((JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ l z (R.lower z.le D.band.first.bound.le)).elim
  · exact z
  exact ((D.end_passage hreg H).gap _ z m R).elim

theorem ShieldedExit.high_pair (H : v = t) (W : v ⋖ l) : ∃ x y, u < x ∧ HighPair a v l x y := by
  have G := D.stuck.moving
  unfold FixedBetween at G
  push Not at G
  obtain ⟨n,x,y,e,k,p,i,j,L,B,Z⟩ := G
  have T := D.end_passage hreg H
  have f := (e.shape.le _ j.le).lt_of_ne Z
  have Y := D.stuck.base.proper _ _ _ e p i j (D.stuck.limit.1.trans L).le B
  have h := (T.restart.upper.trans k).trans_le (e.shape.le _ le_rfl)
  have M := T.over e h p j
    (le_of_not_gt fun A => Z (D.quiet_end hreg H e h p j L.le (A.trans (D.start hreg)))) f Y
  have J := T.restart.fixed _ _ _ e p _ j (M.trans f).le Y h
  have P : FixThrough a n x y := by
    intro F low
    obtain ⟨f,H,R⟩ := J F low
    exact ⟨f,H,fun _ i t => R _ i (t.trans (D.start hreg).le)⟩
  have R := P.relative_motion e j ((D.start hreg).trans M) f
  have X := (H.le.trans_lt k).trans_le (e.shape.le _ le_rfl)
  obtain ⟨_,_,Y',A⟩ := D.crossing hreg R (B.trans_eq H.symm) X p
  exact ⟨_,_,M,high_shorten R D.level A Y' X W⟩

theorem ShieldedExit.top_passage (H : v = t) : TopPassage d a u w' t δ := by
  subst v
  exact ⟨D.end_passage hreg rfl,fun _ => D.end_gap hreg rfl,
    fun e k V i => D.quiet_end hreg rfl e k V i,fun _ => D.high_pair hreg rfl⟩

omit D in
theorem ordinary_failure_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w, δ ≤ S ∧ PriorPassages (fun _ _ => True) q d t δ ∧
      ¬Passable (fun _ _ => True) d t δ ∧
      ShieldedInterval hreg q d a p t t δ b r u w t ∧ TopPassage d a u w t δ := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base (fun _ _ => True) e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨rfl,b,r,z,w,T⟩ := B.only_top hreg U M J K N
  exact ⟨_,_,_,_,_,_,_,_,_,_,h,K,N,T,T.top_passage hreg rfl⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.width
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.end_wide
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.quiet_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.end_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.end_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.high_pair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.top_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ordinary_failure_in_gap
