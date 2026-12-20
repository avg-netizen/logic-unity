import LogicUnity.CrossRepo.JointPinsClosureBandFixed

/-!
# A moving pair at the upper edge of the new reach interval

A marked row ending above the interval must have a moved
proper coordinate strictly inside the interval. Its motion
can be witnessed with the new start as first anchor and the
successor of the endpoint as roof.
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



variable {i : ℕ} {r : Ω}

variable {δ : Ω}

theorem ProperBand.move (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) :
    ∃ n x y i, E n x y ∧ c < y n ∧ y n < δ ∧ i < n ∧
      a < x i ∧ x i < y i ∧ y i ≤ c := by
  rcases B.high.eq_or_lt with rfl|h
  · have D := U.moving
    unfold FixedBetween at D
    push Not at D
    obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
    have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
    have m := (e.shape.le _ j.le).lt_of_ne k
    have s := l.trans_le (e.shape.le _ le_rfl)
    have M := B.mark hreg U e (B.low.trans_lt s) v j (g.trans m).le u
    have X := le_of_not_gt fun w => k (B.first.hold hreg e
      ((B.step.le.trans B.low).trans s.le) v j g.le w M).1
    exact ⟨_,_,_,_,e,s,v,j,B.over hreg U e v j (X.trans_lt m) u,m,u⟩
  by_contra! N
  have C' : ProperCut (o) d c t δ := by
    have ac := B.step.lt.trans_le B.low
    refine ⟨B.first.lt.trans ac,B.high,B.level,B.no_move hreg U ac le_rfl,?_⟩
    intro n x y e k v i j g l M
    rcases lt_or_ge (x i) a with p'|p'
    · exact B.first.hold hreg e (ac.trans k).le v j g p' M
    have Y := B.proper hreg U e v j p' l M
    refine ⟨(e.shape.le _ j.le).eq_or_lt.resolve_right ?_,B.fixed hreg U h e k v j p' Y⟩
    intro V
    exact Y.not_gt (N _ _ _ _ e k v j (B.over hreg U e v j (p'.trans_lt V) Y) V)
  exact (B.first.upper _ C').asymm (B.step.lt.trans_le B.low)

theorem ProperBand.motion (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) :
    ∃ x y, p < x ∧ y < c ∧ Motion a r x y := by
  obtain ⟨n,x,y,i,e,k,v,j,g,m,l⟩ := B.move hreg U
  have z := le_of_not_gt (B.step.2 g)
  have x' := z.lt_of_ne fun h => m.ne
    (B.through_step hreg U e v (B.low.trans_lt k) j g.le h.ge l).1
  have y' := l.lt_of_ne (by
    intro h
    obtain ⟨f,_,_,fc,fy⟩ := B.copy hreg U e k v j g l ∅ (by simp)
    exact m.ne (fy.symm.trans ((congrArg f h).trans (fc.trans h.symm))))
  refine ⟨x i,y i,x',y',m,unfold_E.mpr ⟨trip_shape g m.le (y'.trans w.lt),?_⟩⟩
  intro F low
  let G := insert c F
  have H : c ∈ G := Finset.mem_insert_self _ _
  have Z : F ⊆ G := Finset.subset_insert _ _
  have L : ∀ z ∈ G, z ≤ c := by
    intro z h
    rcases Finset.mem_insert.mp h with rfl|h
    exacts [le_rfl,w.le_of_lt (low _ h)]
  obtain ⟨f,K,fa,fc,fy⟩ := B.copy hreg U e k v j g l G L
  have J := K.restrict Z
  refine ⟨f,J.mono,J.fix,?_,?_,J.keep⟩
  · intro s h u
    interval_cases s
    exacts [fa,fy,(lt_irrefl r (low _ u)).elim]
  intro z h
  change f z < r
  rcases (L _ (Z h)).eq_or_lt with s|s
  exacts [((congrArg f s).trans fc).trans_lt w.lt,((K.mono _ (Z h) _ H s).trans_eq fc).trans w.lt]

theorem band_in_gap (gap : S < C) :
    ∃ q d a p c t r x y, RestartObstruction q d t S ∧
      ProperBand (o) d a p c t S ∧ c ⋖ r ∧ p < x ∧ y < c ∧
      Motion (o) p d a ∧ Motion a r x y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,U⟩ := obstruction_in_gap hreg gap
  obtain ⟨a,L⟩ := U.proper_end hreg
  obtain ⟨p,c,B⟩ := L.band hreg U
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨x,y,g,l,N⟩ := B.motion hreg U w
  exact ⟨q,d,a,p,c,t,r,x,y,U,B,w,g,l,L.motion hreg U B.step,N⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.band_in_gap
