import LogicUnity.CrossRepo.JointPinsClosureAfterGreatest

/-!
# Passing the first failure with one extra step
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

theorem ProperBand.after_greatest_before (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : AnyMotion (o) d b) (v : b ≤ w) (s : w ≤ c) :
    ∃ u, b ≤ u ∧ u ≤ w ∧ AnyMotion (o) d u ∧
      ∀ z, AnyMotion (o) d z → z ≤ w → z ≤ u := by
  classical
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ w → z ≤ x}
  have Y : w ∈ A := fun _ _ h => h
  obtain ⟨u,J,H⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,Y⟩
  have g := J _ N v
  have h := le_of_not_gt (H _ Y)
  refine ⟨_,g,h,?_,J⟩
  by_contra T
  refine T (B.after_cofinal hreg U K M L N g (h.trans s) ?_)
  intro z k
  have Q : ¬∀ r, AnyMotion (o) d r → r ≤ w → r ≤ z := fun D => H _ D k
  push Not at Q
  obtain ⟨w,W,l,m⟩ := Q
  exact ⟨_,m,(J _ W l).lt_of_ne (fun e => T (e ▸ W)),W⟩

theorem ProperBand.after_following (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c)
    (W : AnyMotion (o) d w) (g : b ≤ w)
    (A : Age a w v) (T : PrefixLevel a v) (h : v < u) :
    ∃ s z, (s = v ∨ v ⋖ s ∧ AnyMotion (o) d v) ∧ s ⋖ z ∧
      z ≤ u ∧ AnyMotion (o) d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have y := g.trans A.le
  have X : ∃ s, (s = v ∨ v ⋖ s ∧ AnyMotion (o) d v) ∧ s < u ∧
      PrefixLevel a s ∧ ¬AnyMotion (o) d s := by
    by_cases J : AnyMotion (o) d v
    · obtain ⟨s,e⟩ := exists_covBy_of_noMaxOrder v
      have G := le_of_not_gt (e.2 h)
      have Z : ¬AnyMotion (o) d s := by
        rintro ⟨_,D⟩
        obtain ⟨_,V⟩ := J
        exact V.1.ne (U.quiet_at hreg D ((G.trans k).trans B.high) _ _ _ (V.trim e).2
          rfl 1 (by decide) U.limit.1.le)
      exact ⟨s,.inr ⟨e,J⟩,G.lt_of_ne (fun m => Z (m.symm ▸ R)),T.next e,Z⟩
    exact ⟨v,.inl rfl,h,T,J⟩
  obtain ⟨s,H,j,T',Z⟩ := X
  have Y : v ≤ s := H.elim Eq.ge (fun t => t.1.le)
  have s' := (y.trans Y).lt_of_ne (fun E => Z ⟨_,E ▸ N⟩)
  obtain ⟨z,E⟩ := exists_covBy_of_noMaxOrder s
  have G := le_of_not_gt (E.2 j)
  have q' := (le_of_not_gt ((U.immediate hreg N).2 s')).trans_lt E.lt
  have F' : AfterBound (n+1) a s := by
    intro t x y j D m p' A'
    have I : j ≤ v := H.elim (fun e => p'.le.trans_eq e) (fun u => u.1.le_of_lt p')
    have Q := D.1.trans (D.hi.trans_le m.le)
    exact B.after_reflect hreg U K M R k W (A.le.trans_lt h) A.lo D
      ((le_or_gt x w).imp_right fun t => age_part hreg A le_rfl t.le (Q.le.trans I))
      m (I.trans h.le) A'
  have V := B.short_liftable hreg U K M L N (F'.short hreg) (G.trans k) q' (F'.no_over hreg T') E T' Z
  have t := V.terminal (Reach.lower B.top.1 (V.lt.le.trans G) k) G
  obtain ⟨_,J⟩ := R
  exact ⟨s,z,H,E,G,t.pull_motion hreg G J (M.1.trans V.lt)⟩

theorem ProperBand.after_cover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (g : a ≤ v) (h : v < u) :
    PrefixLevel a v ∨ ∃ w, AnyMotion (o) d w ∧ Age a w v := by
  classical
  rcases lt_or_ge v b with l|l
  · exact .inl ((L.all _ l).resolve_left g.not_gt).level
  obtain ⟨w,m,w',W,J⟩ := B.after_greatest_before hreg U K M L ⟨_,N⟩ l (h.le.trans k)
  by_cases A : Age a w v
  · exact .inr ⟨_,W,A⟩
  have y := L.lt.trans_le m
  have X : ∃ z, w ≤ z ∧ z < v ∧ PrefixLevel a z := by
    by_contra! H
    exact A (age_no_level hreg y w' H)
  obtain ⟨s,⟨ws,sv,S'⟩,H⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | w ≤ z ∧ z < v ∧ PrefixLevel a z} X
  have T := age_no_level hreg y ws (fun _ z l p => H _ ⟨z,l.trans sv,p⟩ l)
  obtain ⟨s',z,D,E,_,V⟩ := B.after_following hreg U K M L N R k W m T S' (sv.trans h)
  have z' : v < z := by
    have H' : s ≤ s' := D.elim Eq.ge (fun r => r.1.le)
    exact lt_of_not_ge fun t => ((ws.trans H').trans_lt E.lt).not_ge (J _ V t)
  have q' := E.le_of_lt z'
  rcases D with rfl|⟨e,_⟩
  · exact (sv.not_ge q').elim
  have Q := le_antisymm q' (le_of_not_gt (e.2 sv))
  exact .inl (Q.symm ▸ S'.next e)

theorem ProperBand.after_no_age (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : v < u) (A : Age a v u) : False := by
  rcases B.after_cover hreg U K M L N R k A.lo.le h with V|⟨w,W,T⟩
  · exact h.not_ge (V.blocks A le_rfl)
  exact B.separate hreg U K M R k W (T.le.trans_lt h) (E.comp T A)

theorem ProperBand.bound_before_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : u ⋖ w) :
    AfterBound (n+1) a w := by
  intro s x y l D m p A
  have H := h.le_of_lt p
  have g := (D.1.trans (D.hi.trans_le m.le)).trans_le H
  obtain ⟨z,W,T⟩ := (B.after_cover hreg U K M L N R k D.lo.le g).resolve_left
    (fun V => D.1.not_ge (V.blocks (age_motion D) le_rfl))
  exact B.after_reflect hreg U K M R k W (T.le.trans_lt g) T.lo D (.inr T) m H A

theorem ProperBand.after_pass (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages (AfterBound n) q d t δ)
    (N : ¬Passable (AfterBound n) d t δ) :
    ∃ b r u w v, CappedEnd hreg q d a p c t δ b r u w v ∧
      c = t ∧ Passage d a v t δ ∧ AfterBound (n+1) a w ∧ Age a w v ∧
      AfterBound (n+1) a v ∧ ¬AfterBound n a w := by
  obtain ⟨b,r,u,w,D⟩ := B.capped_band hreg U M J K N
    (fun _ F _ _ _ _ M g l _ => F _ _ _ M (g.le.trans l.le))
    (fun _ => B.after_greatest hreg U K M)
  have T := B.bound_before_mover hreg U K M D.layer D.next ⟨_,D.motion⟩ D.low D.step
  obtain ⟨v,A,Y,H⟩ := D.after_cap hreg T
  have R := Y.total hreg
  exact ⟨_,_,_,_,_,Y,R.1,R.2,T,A,H,fun L => N ⟨_,_,R.2,.inr (L.transport A)⟩⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_greatest_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_following
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_no_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.bound_before_mover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_pass
