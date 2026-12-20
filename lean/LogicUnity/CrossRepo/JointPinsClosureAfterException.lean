import LogicUnity.CrossRepo.JointPinsClosureAfterCover

/-!
# Exact length and position of a failure for every finite bound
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

variable {i' : Ω}

theorem motion_roof_age (M : Motion a l i' j) (g : j ⋖ l) :
    Age a i' l := by
  apply E.comp (age_motion M)
  change Age a j l
  apply of_not_not
  rw [← prefix_level_iff (M.lo.trans M.1) g]
  classical
  rintro ⟨A,H,T⟩
  let F := insert j A
  obtain ⟨f,R⟩ := M.2.respond F (by
    intro s m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [g.lt,(H _ m).trans_lt g.lt])
  have Q : PosCopy l a F f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have X := T F (Finset.subset_insert _ _) _ _ _ Q (by
    intro s m v
    rcases v.eq_or_lt with rfl|v
    exacts [R.pin 0 (by decide) m,Q.fix _ m v])
  exact M.1.not_ge (X.trans_eq (show f j = i' from R.pin 1 (by decide)
    (show j ∈ F from Finset.mem_insert_self ..)))

theorem ProperBand.after_below (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d u) (h : u ≤ c)
    (V : AnyMotion (o) d r) (m : r < u)
    (D : Motion a l i' j) (g : Span n l k) (z : k ≤ r) (A : Age a l k) : False := by
  classical
  have y := D.1.trans (D.hi.trans_le (g.le.trans z))
  let F : Finset Ω := {k,r}
  obtain ⟨R,f,_,_,_,_,_,e,H,_,_,Q,_,_⟩ :=
    B.after_limit hreg U K M N h V m (D.lo.trans y) D (.inl y.le)
      g (z.trans m.le) A F (by
        intro t i
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with rfl|rfl
        exacts [z.trans m.le,m.le])
  exact e.not_lt (z.eq_or_lt.elim (fun i => (congrArg f i).trans_lt H)
    (fun i => (Q.mono _ (by simp [F]) _ (by simp [F]) i).trans H))

theorem ProperBand.after_exception (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (v : u ≤ c) (e : u ⋖ w)
    (D : Motion a l i' j) (g : Span n l k) (z : k < w) (A : Age a l k) :
    j ⋖ l ∧ IterSucc n l k ∧ k ⋖ u ∧ PrefixLevel a k ∧
      ∃ s, b ≤ s ∧ s ≤ i' ∧ AnyMotion (o) d s ∧ Age a s k := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have T := B.bound_before_mover hreg U K M L N R v e
  have X := T.immediate hreg D (D.hi.trans_le (g.le.trans z.le))
  have Z : Age a i' k := E.comp (motion_roof_age D X) A
  have h := D.1.trans (D.hi.trans_le g.le)
  have y := e.le_of_lt z
  have J : ¬AnyMotion (o) d k :=
    fun W => B.after_no_age hreg U K M L N W (y.trans v) h Z
  have V := y.lt_of_ne fun e => J (e.symm ▸ R)
  have F : PrefixLevel a k := by
    obtain ⟨k',p'⟩ := exists_covBy_of_noMaxOrder k
    apply (prefix_level_iff (A.lo.trans_le g.le) p').mpr
    exact fun W => T _ _ _ _ D ⟨_,g,p'.lt⟩ ((le_of_not_gt (p'.2 V)).trans_lt e.lt) (E.comp A W)
  obtain ⟨s,W,G⟩ := (B.after_cover hreg U K M L N R v D.lo.le (h.trans V)).resolve_left
    (fun P => h.not_ge (P.blocks Z le_rfl))
  have E : Age a s k := E.comp G Z
  have t' := le_of_not_gt fun q =>
    (G.le.trans_lt h).not_ge (((L.all _ q).resolve_left G.lo.not_gt).level.blocks E le_rfl)
  obtain ⟨s',x,H,Y,I,V'⟩ := B.after_following hreg U K M L N R v W t' E F V
  have C' := H.resolve_right fun P => J P.2
  subst s'
  have G' := I.eq_or_lt.resolve_right fun r' =>
    B.after_below hreg U K M R v V' r' D g Y.le A
  exact ⟨X,g.length fun q => T _ _ _ _ D q z A,G' ▸ Y,F,s,t',G.le,W,E⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.motion_roof_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_exception
