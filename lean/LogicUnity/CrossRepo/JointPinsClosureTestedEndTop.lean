import LogicUnity.CrossRepo.JointPinsClosureTestedEndRestart

/-!
# A tested last input yields a passage at the least obstruction bound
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


variable {s' u : Ω}

theorem TestedEndBand.short_motion (D : TestedEndBand hreg q d a p c t δ b r)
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

theorem TestedEndBand.drop (D : TestedEndBand hreg q d a p c t δ b r)
    (w : c ⋖ s') (s : s' ⋖ u) (h : c < t) : ¬FixedBetween a c u := by
  intro H
  have B := D.band
  have U := D.stuck
  have ac := (D.le hreg).trans_lt (D.below hreg)
  have A : ProperCut (o) d c t δ := by
    refine ⟨D.first.1.trans ac,h.le,B.level,fun M =>
      (D.step.lt.trans (D.below hreg)).not_ge (D.last _ M le_rfl),?_⟩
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

theorem TestedEndBand.eq_top (D : TestedEndBand hreg q d a p c t δ b r)
    (K : AbsoluteMinimum t) : c = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨v,s⟩ := exists_covBy_of_noMaxOrder z
  refine D.band.high.eq_or_lt.resolve_right ?_
  intro h
  obtain ⟨b',t',N,J⟩ := (D.local_restart hreg w s).local_child hreg (D.drop hreg w s h)
  exact K v _ (N.sub.trans_lt h) _ J

theorem TestedEndBand.restart (D : TestedEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ) : RestartRegion a r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',w⟩ := exists_covBy_of_noMaxOrder t
  have k := (finite_end_bound hreg D.stuck J).2 _ w
  exact D.restricted hreg w D.stuck.base.bound le_rfl
    (fun _ h => Or.inl (k.le_of_lt h)) (fun _ _ h u => (h.not_ge u).elim)

theorem TestedEndBand.passage (D : TestedEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ) : Passage d a r t δ := by
  refine ⟨D.first.1.le,D.restart hreg J,?_,?_⟩
  · intro z h v R
    exact (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
      _ h v (R.lower v.le D.band.first.bound.le)
  intro n x y e k v i j g l
  have V := D.stuck.base.proper _ _ _ e v _ j (D.stuck.limit.1.le.trans g)
    (l.trans D.band.first.bound).le
  exact (D.touch hreg e v k j g (l.le.trans (D.le hreg)) V).1

theorem TestedEndBand.passable (D : TestedEndBand hreg q d a p c t δ b r)
    (J : LeastObstructionBound δ) : Passable SpanTests d t δ := by
  obtain rfl := D.eq_top hreg (finite_end_bound hreg D.stuck J).1
  exact ⟨_,_,D.passage hreg J,.inr D.tests⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.eq_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.passable
