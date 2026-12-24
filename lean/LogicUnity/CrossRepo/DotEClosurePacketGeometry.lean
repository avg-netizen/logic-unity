import LogicUnity.CrossRepo.DotEClosureSubcapCover
import LogicUnity.CrossRepo.JointPinsClosureHorizonStop
namespace LogicUnity.CrossRepo.DotEClosurePacketGeometry
set_option linter.unusedSectionVars false
open JointPinsClosure DotEClosureSubcapCover

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsFiniteGapRigidity JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
  JointPinsClosureLimitHorizon SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
  DotJointPinsReachLimitRestoreOrigin

variable {n i : ℕ} {x y : ℕ → Ω} {m u : Ω}

structure PacketRoofBand (hreg:OmegaRegular Ω) (d r a w k c l t δ : Ω) : Prop where
  below : ProtectedBelow (botElem hreg) d r t δ
  cofinal : PacketCover hreg d r
  pin : ∃ b, b < r ∧ PinInterval d b
  roof : InteriorRoof (botElem hreg) d r a w k c t δ
  reach : Reach r l
  bound : l ≤ t
  past : c < l
  tail : FiniteLayer c l
  active : AnyMotion (botElem hreg) d r

theorem PacketRoofBand.longer (B : PacketRoofBand hreg d r a w k c l t δ) : r < l :=
  B.roof.above.trans (B.roof.roof_lt.trans B.past)

structure PacketNestedRoof (hreg:OmegaRegular Ω) (d r a w k c l t δ : Ω) : Prop extends PacketRoofBand hreg d r a w k c l t δ where
  top : SourceGeometry (botElem hreg) d d r t δ l
  noAge : ∀ z, l < z → ¬Age d r z

namespace PacketRoofBand
variable (B : PacketRoofBand hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ)
include B

theorem before_tail (vl : v ≤ l) (H : ReachCofinal v v) : v ≤ c := by
  by_contra! cv
  obtain ⟨n,Z⟩ := B.tail.lower cv.le vl
  cases n with
  | zero => exact cv.ne (iterSucc_zero.mp Z)
  | succ n =>
    obtain ⟨u,_,K⟩ := Z
    exact H.no_step ⟨u,K⟩

include U
theorem local_closed (rv : r < v) (vc : v ≤ c) (R : Reach v j) : j ≤ c := by
  have T := B.roof.local_seal hreg U B.below.low
  exact T.test.isolates T.low T.reach rv vc R

theorem cover : PacketCover hreg d l := by
  intro v dv vl M p Pin j pj R
  rcases lt_trichotomy v r with vr | rfl | rv
  · exact B.cofinal _ dv vr M p Pin j pj R
  · obtain ⟨a,_,_,_,va,_,Q,_,_⟩ := Pin
    exact (B.below.no_cofinal (Q.cofinal va)).elim
  obtain ⟨a,p₀,w₀,k₀,va,pb,Q,aw,wk,kb,J,L⟩ := Pin
  have H := Q.cofinal va
  have jc := B.local_closed hreg U rv (B.before_tail hreg vl.le H) R
  have ma := Q.active hreg M va
  have K := (B.roof.immediate hreg U B.below.low) (rv.le.trans va.le) ma J.reach
    (J.motion ((botElem_le hreg _).trans_lt (dv.trans va)) aw) (pj.trans_le jc)
  exact K.2 wk kb

theorem cover_next (K : l ⋖ j) : PacketCover hreg d j := by
  intro u du uj M p Pin v pv R
  have PP := Pin
  obtain ⟨a,p₀,w₀,k₀,ua,pb,Q,aw,wk,kb,J,L⟩ := Pin
  exact B.cover hreg U _ du ((B.before_tail hreg (K.le_of_lt uj) (Q.cofinal ua)).trans_lt B.past)
    M _ PP _ pv R

theorem parent (K : c ⋖ j) (jl : j ≤ l) : ReachParent r j := by
  have rj := B.roof.above.trans (B.roof.roof_lt.trans K.lt)
  exact ⟨rj, B.reach.lower rj.le jl, fun _ rv vj R =>
    K.lt.not_ge (B.local_closed hreg U rv (K.le_of_lt vj) R)⟩

end PacketRoofBand

namespace PacketNestedRoof
variable (B : PacketNestedRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ)
include B

theorem closed (dv : d < v) (vl : v ≤ l) (R : Reach v j) : j ≤ l := by
  rcases lt_or_ge v r with vr | rv
  · exact (B.below.closed dv vr R).le.trans B.top.longer.le
  exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower rv vl) R)

include U
theorem roof_test : BlockThrough d d c l :=
  ((B.roof.relative_roof hreg U B.below.low).enlarge B.past.le).compose
    (blockThrough_of_protected_limit hreg B.below B.top.top.1 B.noAge)

theorem level : ActiveLevel (o) d l := by
  obtain ⟨b,br,Q⟩ := B.pin
  have R := (U.limit.reach hreg U.lt.le).2.lower
    (B.below.low.trans B.top.longer).le B.top.bound
  exact PacketCover.active hreg (B.cover hreg U) Q (br.trans B.top.longer) R le_rfl
    ((B.roof_test hreg U).finite B.tail le_rfl)

end PacketNestedRoof

namespace PacketRoofBand
variable (B : PacketRoofBand hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
include B U

/-- No active image strictly between the base and the last point. -/
theorem active_stop (Mv : ChainActive (o) d v) (vl : v < l) (lm : l < m) :
    ChainStop d d v m := by
  obtain ⟨b,br,Q⟩ := B.pin
  have R := (U.limit.reach hreg U.lt.le).2.lower
    (B.below.low.trans B.longer).le B.bound
  obtain ⟨A,L,T⟩ := PacketCover.exclude hreg (B.cover hreg U) Q (br.trans B.longer) R
  refine ⟨A,fun _ h => (L _ h).trans_lt lm,?_⟩
  intro F s f S P Z
  by_contra! df
  have M := (Mv.before hreg Z df.le).resolve_left df.ne'
  exact (T S P M).not_gt ((reach_le Z).trans_lt vl)

/-- A moved base reaching the new part of the interval has to be strictly
inside it. At the final point even this is impossible. -/
theorem upgrade_stop (rv : r ≤ v) (vl : v ≤ l) (lm : l < m)
    (H : v ≤ c → ChainStop d r v m) : ChainStop d d v m := by
  classical
  obtain ⟨p,pc,Q⟩ := B.roof.base_pin hreg U
  have al := B.roof.roof_lt.trans B.past
  have da := B.roof.active.choose_spec.1
  have W : ChainStop d r v m ∨ c < v :=
    (le_or_gt v c).imp_left H
  have Aux : ∃ A : Finset Ω, (∀ z ∈ A, z < m) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f →
      Reach (f d) v → f d ≤ r ∨ c < v := by
    rcases W with ⟨A,L,X⟩ | E
    · exact ⟨A,L,fun _ _ _ S P R => .inl (X S P R)⟩
    exact ⟨∅,by simp,fun _ _ _ _ _ _ => .inr E⟩
  obtain ⟨A,L,T⟩ := Aux
  refine ⟨{d,a,p} ∪ A,?_,?_⟩
  · intro z h
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl) | h
    exacts [da.trans (al.trans lm),al.trans lm,pc.trans_lt (B.past.trans lm),L _ h]
  intro F s f S P R
  by_contra! df
  have C := (Q.map P (S (by simp)) (S (by simp)) (S (by simp))).cofinal
    (P.mono _ (S (by simp)) _ (S (by simp)) da)
  have rf := (B.below.source_above rv df R).lt_of_ne
    (fun e => B.below.no_cofinal (e.symm ▸ C))
  rcases T (Finset.subset_union_right.trans S) P R with fr | E
  · exact rf.not_ge fr
  exact E.not_ge (B.local_closed hreg U rf (B.before_tail hreg ((reach_le R).trans vl) C) R)

include J in
theorem stop (dv : d ≤ v) (vl : v ≤ l) (lm : l < m) : ChainStop d d v m := by
  rcases lt_or_ge v r with vr | rv
  · exact B.below.stop dv vr B.longer.le (.inl lm)
  apply B.upgrade_stop hreg U rv vl lm
  intro V
  rcases rv.eq_or_lt with rfl | rv
  · exact .base _ _ _
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder c
  have jl := le_of_not_gt (K.2 B.past)
  have jm := jl.trans_lt lm
  apply stop_from_first_inactive hreg U (B.parent hreg U K jl) (.inr B.active) rv
    (V.trans_lt K.lt) (jl.trans B.bound) jm.le (.inl jm)
  · intro z _ zv M
    obtain ⟨A,L,T⟩ := B.active_stop hreg U M (zv.trans_lt (V.trans_lt B.past)) lm
    exact ⟨A,L,fun _ _ _ S P R => (T S P R).trans B.below.low.le⟩
  intro b rb N R Inactive u _ M P
  have D := B.roof
  have bc := ((reach_le R).trans V).lt_of_ne
    (fun e => N ⟨_,e.symm ▸ D.second⟩)
  have bk := (D.second.le_of_lt bc).lt_of_ne (fun e => N ⟨_,e.symm ▸ D.first⟩)
  have bw := D.first.le_of_lt bk
  obtain ⟨s,Z⟩ := (D.immediate hreg U B.below.low).geometry hreg U B.below J
    D.bound b rb.le bc N _ M P
  have sw : s < w := by
    by_contra! h
    have RR := (show Reach b s from Z.top.1).lower bw h
    have db := B.below.low.trans rb
    exact Inactive ((ChainActive.before hreg (.inr (D.pin.active hreg D.active D.lt)) RR db.le).resolve_left db.ne')
  exact ⟨s, Z.top, local_source_relative hreg U Z (sw.trans (D.first.lt.trans D.second.lt)) M.low Inactive⟩


end PacketRoofBand

namespace PacketNestedRoof
variable (B : PacketNestedRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
include B U

/-- Agreement from a fixed base uses the last two points together. On any
sufficient test the image of the limit reaches the image of the last point.
Closure bounds that image, and the relative roof test bounds the preceding
image from below. -/
theorem agree (e : E n x y) (L : l < y n) (s : i < n)
    (rx : r ≤ x i) (xl : x i ≤ l) (Z : FixThrough d n x y) : x i = y i := by
  classical
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have dr := B.below.low
  have dx := dr.trans_le rx
  have dl := dr.trans B.top.longer
  have yl := ((B.level hreg U).to_prefixLevel dl.le).blocks
    (age_motion (Z.relative_motion e s dx m)) xl
  have xc : x i ≤ c := by
    by_contra! cx
    obtain ⟨A,H,T⟩ := (B.roof_test hreg U).finite (B.tail.lower cx.le xl) xl
    let G := {d,x i,y i} ∪ A
    obtain ⟨f,P,X⟩ := Z G (by
      intro z h
      simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (rfl | rfl | rfl) | h
      exacts [dl.trans L,xl.trans_lt L,yl.trans_lt L,(H _ h).trans_lt L])
    have fd := X d (by simp [G]) le_rfl
    have C : PosCopy (x n) d G f := ⟨P.mono,fun _ h g => X _ h g.le,P.bound,P.keep⟩
    have fx := T _ Finset.subset_union_right _ _ C fd fd.ge
    have yG : y i ∈ G := by simp [G]
    exact fx.not_gt ((P.mono _ (by simp [G]) _ yG m).trans_eq (P.pin _ s.le yG))
  have D := B.roof
  have Q := U.quiet_at hreg (D.pin.active hreg D.active D.lt).choose_spec
    ((D.first.le.trans D.second.le).trans D.bound)
  refine m.ne ((D.local_seal hreg U dr).hold hreg Q (U.limit.1.trans dr) e s
    (U.limit.1.trans dx) xc ?_)
  intro F H
  obtain ⟨A,AL,T⟩ := B.roof_test hreg U
  obtain ⟨m',Step⟩ := B.tail
  have Fin := finite_interval Step
  let G := {q,d,r,c,l,y i} ∪ (A ∪ (F ∪ Fin.toFinset))
  obtain ⟨f,P,X⟩ := Z G (by
    intro z h
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | h | h | h
    exacts [U.limit.1.trans (dl.trans L),dl.trans L,B.top.longer.trans L,B.past.trans L,L,
      yl.trans_lt L,(AL _ h).trans_lt L,(H _ h).trans_lt (B.past.trans L),
      (Fin.mem_toFinset.mp h).2.trans_lt L])
  have dG : d ∈ G := by simp [G]
  have rG : r ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have iG : y i ∈ G := by simp [G]
  have fd := X _ dG le_rfl
  have fy := P.pin _ s.le iG
  have df := fd.symm.trans_lt (P.mono _ dG _ rG dr)
  have fr := (P.mono _ rG _ iG (rx.trans_lt m)).trans_eq fy
  have R : Reach (f r) (f l) := P.keep 0 _ _ B.top.top.1 (fun _ _ => ⟨rG,lG⟩)
  have fl := B.closed hreg df (fr.le.trans xl) R
  have C : PosCopy (x n) d G f :=
    ⟨P.mono,fun _ h g => X _ h g.le,P.bound,P.keep⟩
  have Icc : ∀ z, c ≤ z → z ≤ l → z ∈ G := by
    intro z cz zl
    have zF := Fin.mem_toFinset.mpr (show z ∈ Set.Icc c l from ⟨cz,zl⟩)
    simp [G,zF]
  have fc := le_antisymm (backwards_steps Step P.mono Icc fl)
    (T _ (fun _ m => by simp [G,m]) _ _ C fd fd.ge)
  have C' : PosCopy (x n) q G f :=
    ⟨P.mono,fun _ h g => X _ h (g.trans U.limit.1).le,P.bound,P.keep⟩
  have S : insert (y i) F ⊆ G := fun _ m => (Finset.mem_insert.mp m).elim
    (fun h => by simp [G,h]) (fun h => by simp [G,h])
  exact ⟨f,C'.restrict S,X _ (by simp [G]) U.limit.1.le,fy,fc⟩

include J in
theorem fixed (e : E n x y) (V : y n < δ) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (dx : d ≤ x i) (xl : x i ≤ l) : x i = y i := by
  rcases lt_or_ge (x i) r with xr | rx
  · exact B.below.fixed e V (B.top.longer.trans L).le Md s dx xr
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have N : ¬FixThrough d n x y := fun Z => m.ne (B.agree hreg U e L s rx xl Z)
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx) (xl.trans B.top.bound)
  obtain ⟨A,H,T⟩ := B.stop hreg U J dx xl L
  obtain ⟨_,_,P,df,_,R,_⟩ := rising_replies hreg U e V s (dx.trans_lt m) Y Md N A H
  exact df.not_ge (T (Finset.Subset.refl _) P R)

include J in
theorem strict : l < t := by
  refine B.top.bound.lt_of_ne fun EqTop => ?_
  obtain ⟨n,x,y,i,e,H,V,s,G,m,Y⟩ := QuietObstruction.high_witness U
  have W := H.trans_le (e.shape.le _ le_rfl)
  have Z := (U.minimal.local_lower hreg U.base e H V s (U.limit.1.trans G) m Y).1
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
      (G.trans m).le Y N).motion).2 Z W
  exact m.ne (B.fixed hreg U J e V (EqTop.trans_lt W) Md s G.le ((m.le.trans Y).trans_eq EqTop.symm))

include J in
theorem through : ProtectedThroughAct (o) d l t δ :=
  ⟨⟨(B.below.low.trans B.top.longer).le,B.strict hreg U J,
    (B.level hreg U).to_prefixLevel (B.below.low.trans B.top.longer).le,
    fun _ _ => B.closed hreg,fun _ _ _ dv vl x y => B.stop hreg U J dv vl (x.trans y),
    fun _ _ _ _ => B.fixed hreg U J⟩,B.level hreg U⟩

end PacketNestedRoof


end LogicUnity.CrossRepo.DotEClosurePacketGeometry
