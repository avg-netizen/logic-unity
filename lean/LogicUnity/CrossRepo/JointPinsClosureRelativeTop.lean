import LogicUnity.CrossRepo.JointPinsClosureRelativeRestart

/-!
# The first unsuccessful threshold still admits a full passage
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

variable {z' r' w' : Ω}

variable {s' u : Ω}

theorem PreparedEnd.short_motion (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (_e : E n x y) (k : c < y n) (j : i < n)
    (g : a < x i) (m : x i < y i) (l : y i ≤ c) (Q : FixThrough a n x y) :
    Motion a s' (x i) (y i) := by
  classical
  refine ⟨m,unfold_E.mpr ⟨trip_shape g m.le (l.trans_lt w.lt),?_⟩⟩
  intro F low
  let G := insert a (insert c (F ∪ {y i}))
  have A : a ∈ G := by simp [G]
  have B : c ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have V : F ⊆ G := fun _ s => by simp [G,s]
  have ac := (g.trans m).trans_le l
  obtain ⟨f,H,T⟩ := Q G (by
    intro z u
    simp only [G,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] at u
    rcases u with rfl|rfl|u|rfl
    exacts [ac.trans k,k,(w.le_of_lt (low _ u)).trans_lt k,l.trans_lt k])
  have P : PosCopy (x n) a G f := ⟨H.mono,fun _ m l => T _ m l.le,H.bound,H.keep⟩
  have S' := P.restrict V
  have R : Reach (f a) (f c) := P.keep _ _ _ (show Reach a c from D.band.top.1)
    (fun _ _ => ⟨A,B⟩)
  rw [T _ A le_rfl] at R
  have fc := D.band.top.2 R
  refine ⟨f,S'.mono,S'.fix,?_,?_,S'.keep⟩
  · intro s h u
    interval_cases s
    exacts [T _ A le_rfl,H.pin _ j.le Y,(lt_irrefl s' (low _ u)).elim]
  intro z h
  change f z < s'
  rcases (w.le_of_lt (low _ h)).eq_or_lt with z'|z'
  · exact ((congrArg f z').le.trans fc).trans_lt w.lt
  exact (P.mono _ (V h) _ B z').trans (fc.trans_lt w.lt)

theorem ControlledEnd.short_motion (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (_e : E n x y) (k : c < y n) (j : i < n)
    (g : a < x i) (m : x i < y i) (l : y i ≤ c) (Q : FixThrough a n x y) :
    Motion a s' (x i) (y i) :=
  (D.prepare hreg).short_motion hreg w _e k j g m l Q

theorem RelativeEnd.short_motion (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (_e : E n x y) (k : c < y n) (j : i < n)
    (g : a < x i) (m : x i < y i) (l : y i ≤ c) (Q : FixThrough a n x y) :
    Motion a s' (x i) (y i) :=
  (D.control hreg).short_motion hreg w _e k j g m l Q

theorem PreparedEnd.drop (D : PreparedEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (s : s' ⋖ u) (h : c < t) : ¬FixedBetween a c u := by
  intro H
  have B := D.band
  have U := D.stuck
  have ac := (D.le hreg).trans_lt (D.below hreg)
  have A : ProperCut (o) d c t δ := by
    refine ⟨D.first.1.trans ac,h.le,B.level,fun M =>
      ((D.up hreg).trans (D.below hreg)).not_ge (D.last _ M le_rfl),?_⟩
    intro n x y e k v i j g l M
    rcases lt_or_ge (x i) a with z|z
    · exact B.first.hold hreg e (ac.trans k).le v j g z M
    have Y := D.proper hreg e v j z l M
    rcases le_or_gt (x i) r with z'|z'
    · exact D.touch hreg e v ((D.below hreg).trans k) j g z' Y
    have T := D.fixed hreg w e ((D.below hreg).trans k) v (.inr h) j
      (z.trans (e.shape.le _ j.le)) Y
    have W : FixThrough d n x y := by
      intro F low
      obtain ⟨f,P,J⟩ := T F low
      exact ⟨f,P,fun _ i b => J _ i (b.trans D.first.1.le)⟩
    refine ⟨(e.shape.le _ j.le).eq_or_lt.resolve_right ?_,W⟩
    intro m
    have t' := (D.le hreg).trans_lt z'
    have N := D.short_motion hreg w e k j t' m Y T
    exact m.ne (H _ _ _ N.2 w.lt s.lt 1 (by decide) t' l)
  exact ac.asymm (B.first.upper _ A)

theorem ControlledEnd.drop (D : ControlledEnd hreg q d a p c t δ b w' r)
    (w : c ⋖ s') (s : s' ⋖ u) (h : c < t) : ¬FixedBetween a c u :=
  (D.prepare hreg).drop hreg w s h

theorem RelativeEnd.drop (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (w : c ⋖ s') (s : s' ⋖ u) (h : c < t) : ¬FixedBetween a c u :=
  (D.control hreg).drop hreg w s h

theorem PreparedEnd.eq_top (D : PreparedEnd hreg q d a p c t δ b w' r)
    (K : AbsoluteMinimum t) : c = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨v,s⟩ := exists_covBy_of_noMaxOrder z
  refine D.band.high.eq_or_lt.resolve_right ?_
  intro h
  obtain ⟨b',t',N,J⟩ := (D.local_restart hreg w s).local_child hreg (D.drop hreg w s h)
  exact K v _ (N.sub.trans_lt h) _ J

theorem ControlledEnd.eq_top (D : ControlledEnd hreg q d a p c t δ b w' r)
    (K : AbsoluteMinimum t) : c = t :=
  (D.prepare hreg).eq_top hreg K

theorem RelativeEnd.eq_top (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (K : AbsoluteMinimum t) : c = t :=
  (D.control hreg).eq_top hreg K

theorem PreparedEnd.restart (D : PreparedEnd hreg q d a p t t δ b w' r)
    (J : LeastObstructionBound δ) : RestartRegion a r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',w⟩ := exists_covBy_of_noMaxOrder t
  have k := (finite_end_bound hreg D.stuck J).2 _ w
  exact D.restricted hreg w D.stuck.base.bound le_rfl
    (fun _ h => Or.inl (k.le_of_lt h)) (fun _ _ h u => (h.not_ge u).elim)

theorem ControlledEnd.restart (D : ControlledEnd hreg q d a p t t δ b w' r)
    (J : LeastObstructionBound δ) : RestartRegion a r t δ :=
  (D.prepare hreg).restart hreg J

theorem RelativeEnd.restart (D : RelativeEnd hreg q d a p t t δ z' r' b w' r)
    (J : LeastObstructionBound δ) : RestartRegion a r t δ :=
  (D.control hreg).restart hreg J

theorem PreparedEnd.passage (D : PreparedEnd hreg q d a p t t δ b w' r)
    (J : LeastObstructionBound δ) : Passage d a r t δ := by
  refine ⟨D.first.1.le,D.restart hreg J,?_,?_⟩
  · intro z h v R
    exact (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ h v (R.lower v.le D.band.first.bound.le)
  intro n x y e k v i j g l
  have V := D.stuck.base.proper _ _ _ e v _ j (D.stuck.limit.1.le.trans g)
    (l.trans D.band.first.bound).le
  exact (D.touch hreg e v k j g (l.le.trans (D.le hreg)) V).1

theorem ControlledEnd.passage (D : ControlledEnd hreg q d a p t t δ b w' r)
    (J : LeastObstructionBound δ) : Passage d a r t δ :=
  (D.prepare hreg).passage hreg J

theorem RelativeEnd.passage (D : RelativeEnd hreg q d a p t t δ z' r' b w' r)
    (J : LeastObstructionBound δ) : Passage d a r t δ :=
  (D.control hreg).passage hreg J

theorem RelativeEnd.passable (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (J : LeastObstructionBound δ) : Passable InteriorFree d t δ := by
  obtain rfl := D.eq_top hreg (finite_end_bound hreg D.base.stuck J).1
  exact ⟨_,_,D.passage hreg J,.inr D.quiet⟩

theorem PreparedEnd.total (D : PreparedEnd hreg q d a p c t δ b w' r) :
    c = t ∧ Passage d a r t δ := by
  have J := D.least
  obtain rfl := D.eq_top hreg (finite_end_bound hreg D.stuck J).1
  exact ⟨rfl,D.passage hreg J⟩

theorem ControlledEnd.total (D : ControlledEnd hreg q d a p c t δ b w' r) :
    c = t ∧ Passage d a r t δ :=
  (D.prepare hreg).total hreg

theorem RelativeEnd.total (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) :
    c = t ∧ Passage d a r t δ :=
  (D.control hreg).total hreg

theorem RelativeEnd.exception (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) :
    ∃ x y, b ≤ x ∧ Motion a r x y ∧ y ⋖ r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have N : ¬MotionFree a r := fun Y =>
    D.base.fails ⟨_,_,(D.total hreg).2,.inr Y⟩
  unfold MotionFree at N
  push Not at N
  obtain ⟨u,x,y,M,l,_⟩ := N
  have R := l.eq_or_lt.resolve_right fun k => D.quiet _ _ _ M k
  subst u
  have g := le_of_not_gt fun s =>
    D.base.band.no_anchor_prior hreg D.base.stuck D.base.prior D.base.first D.base.layer
      D.base.next ⟨_,D.base.motion⟩ D.base.low s M
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder y
  have E := (le_of_not_gt (W.2 M.hi)).eq_or_lt.resolve_right
    (fun h => D.quiet _ _ _ (M.trim W) h)
  exact ⟨_,_,g,M,E ▸ W⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.eq_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.eq_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.total
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.total
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.exception

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.short_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.drop
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.eq_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.restart
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.total
