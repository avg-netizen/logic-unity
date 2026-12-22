import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorCompress

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalAnchor
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAnchorCompress DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p r j q t δ v l c w k : Ω}

include hreg in
theorem cofinal_anchor_first_bound_pin
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t) (D : d ≤ p)
    (Pivot : SourcePivot d p c r) (CJ : c ≤ j) (rv : r < v) (VC : v < c)
    (M : AnyMotion (o) d v) (Q : ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (R : Reach v w) (VW : v < w) (K : w ⋖ k)
    (Earlier : EarlierSourceTests (o) d v t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a → AnchoredBefore d r a j)
    (Y : ClusterBound d r v w j)
    (N : ∀ z, v ≤ z → z < w → ¬ClusterBound d r v z j) :
    DirectPin v w k := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact VW.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [VW.le,le_rfl]
  intro F LF
  have L (a) (m : a ∈ F) := K.le_of_lt (LF _ m)
  obtain ⟨s,g,Pos,FW,FL,Small⟩ :=
    compress_before_first_cluster_bound hreg U A B D Pivot CJ rv VC M Q Top R VW Earlier Rows Old Y N L
  let f := Function.update g w v
  have O : OrderOn F f := by
    intro a m z n G
    have LT := G.trans_le (L _ n)
    rw [show f a = g a from Function.update_of_ne LT.ne _ _]
    rcases (L _ n).eq_or_lt with E|E
    · subst z
      rw [show f w = v from Function.update_self ..]
      exact Small _ m LT
    rw [show f z = g z from Function.update_of_ne E.ne _ _]
    exact Pos.mono _ m _ n G
  refine ⟨f,O,?_,?_,?_,?_⟩
  · intro a m h
    exact (Function.update_of_ne (h.trans VW).ne _ _).trans (Pos.fix _ m h)
  · intro i r m
    interval_cases i
    · exact Function.update_self ..
    exact (lt_irrefl k (LF _ m)).elim
  · intro a m
    rcases (L _ m).eq_or_lt with E|E
    · subst a
      exact (show f w = v from Function.update_self ..).trans_lt (VW.trans K.lt)
    exact (show f a = g a from Function.update_of_ne E.ne _ _).trans_lt
      ((Small _ m E).trans (VW.trans K.lt))
  intro n x y e On
  have R' : Reach (f w) (g w) := (show f w = v from Function.update_self ..).symm ▸
    (show Reach v l from Top.1).lower FW FL
  apply (top_iff O L On R').mp
  rw [Function.update_idem,Function.update_eq_self]
  exact Pos.keep _ _ _ e On

include hreg in
theorem marker_at_cofinal_root_of_first_pin
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t) (D : d ≤ p)
    (Pivot : SourcePivot d p c r) (rv : r < v) (VC : v < c) (CJ : c ≤ j)
    (M : AnyMotion (o) d v) (Q : ReachCofinal v v) (Top : IsGreatest {z | Reach v z} l)
    (R : Reach v w) (VW : v < w) (K : w ⋖ k) (Pin : DirectPin v w k)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a → AnchoredBefore d r a j)
    (Y : ClusterBound d r v w j)
    (Bound : ∃ m < v, ∀ a, PinnedFrom d a v → a ≤ m) :
    AnchoredBefore d r v j := by
  classical
  have pv := Pivot.low.trans_lt rv
  have vj := VC.trans_le CJ
  obtain ⟨l₀,_,Lj,Room⟩ := A.room pv vj
  have ll := (Room v pv le_rfl l Top.1).trans_lt Lj
  have Rk := quiet_outgoing_roof_reached hreg U Q M (vj.le.trans B) Pin VW K
  have kj := (Top.2 Rk).trans_lt ll
  obtain ⟨m,mv,MB⟩ := Bound
  obtain ⟨cut,_,cv,Tail⟩ := final_top_class hreg Top
    (fun a g H w R => (Room _ g H _ R).trans Lj.le) pv
  obtain ⟨u,g,uv,Ru⟩ := Q _ (max_lt (max_lt rv cv) mv)
  have ru := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt g)
  have cu := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt g)
  have mu := (le_max_right _ _).trans_lt g
  have du := (D.trans Pivot.low).trans_lt ru
  have Uu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  obtain ⟨a,aj,A',AL,AT⟩ := Old _ ru uv Ru Uu
  obtain ⟨F,FL,FT⟩ := Y
  let G₀ := {u,v,w,k} ∪ (A' ∪ F)
  have GJ (z) (m : z ∈ G₀) : z < j := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m|m
    exacts [uv.trans (VW.trans (K.lt.trans kj)),VW.trans (K.lt.trans kj),K.lt.trans kj,kj,
      (AL _ m).trans_lt aj,FL _ m]
  have Ne : G₀.Nonempty := ⟨v,by simp [G₀]⟩
  refine ⟨G₀.max' Ne,GJ _ (G₀.max'_mem Ne),G₀,fun _ m => G₀.le_max' _ m,?_⟩
  intro G s f I Pos FD FR
  apply le_of_not_gt
  intro Bad
  have Fu := AT (fun _ m => I (by simp [G₀,m])) Pos FD FR
  have Fw := FT (fun _ m => I (by simp [G₀,m])) Pos FD FR
  have Fv := Pos.mono _ (I (by simp [G₀])) _ (I (by simp [G₀])) uv
  have P := Pin.map Pos (I (by simp [G₀])) (I (by simp [G₀])) (I (by simp [G₀]))
  have FVW := Pos.mono _ (I (by simp [G₀])) _ (I (by simp [G₀])) VW
  have DF := du.trans_le Fu |>.trans Fv
  have Rv := P.reach.lower Bad.le Fw
  have Ftop := Tail _ (cu.trans_le Fu |>.trans Fv) Rv
  have Wv := (show Reach v l from Top.1).lower Fw (Ftop.2 P.reach)
  have Origin : PinnedFrom d (f v) v := (show PinnedFrom d (f v) (f w) from
    ⟨DF,FVW,_,P⟩).trim hreg Bad Wv
  exact (mu.trans_le Fu |>.trans Fv).not_ge (MB _ Origin)

include hreg in
theorem cofinal_band_anchor_of_bounded_origins
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t) (D : d ≤ p)
    (Pivot : SourcePivot d p c r) (CJ : c ≤ j) (rv : r < v) (VC : v < c)
    (M : AnyMotion (o) d v) (Q : ReachCofinal v v)
    (Top : IsGreatest {z | Reach v z} l) (L : AnchoredBefore d r l j)
    (Earlier : EarlierSourceTests (o) d v t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Old : ∀ a, r < a → a < v → Reach a v → AnyMotion (o) d a → AnchoredBefore d r a j)
    (Bound : ∃ m < v, ∀ a, PinnedFrom d a v → a ≤ m) :
    AnchoredBefore d r v j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vl := reach_le (show Reach v l from Top.1)
  obtain ⟨a,aj,F,FL,FT⟩ := L
  have LH : ClusterBound d r v l j :=
    ⟨F,fun _ m => (FL _ m).trans_lt aj,fun {_ _ _} I P D R => vl.trans (FT I P D R)⟩
  obtain ⟨w,⟨vw,Y⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | v ≤ w ∧ ClusterBound d r v w j} ⟨l,vl,LH⟩
  have wL := le_of_not_gt (Min _ ⟨vl,LH⟩)
  rcases vw.eq_or_lt with rfl|vw
  · exact Y.anchor (VC.trans_le CJ)
  have Rv : Reach v w := (show Reach v l from Top.1).lower vw.le wL
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
  have Pin := cofinal_anchor_first_bound_pin hreg U A B D Pivot CJ rv VC M Q Top Rv vw K Earlier Rows Old Y
    (fun z h k F => Min _ ⟨h,F⟩ k)
  exact marker_at_cofinal_root_of_first_pin hreg U A B D Pivot rv VC CJ M Q Top Rv vw K Pin Old Y Bound

#print axioms cofinal_anchor_first_bound_pin
#print axioms marker_at_cofinal_root_of_first_pin
#print axioms cofinal_band_anchor_of_bounded_origins
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalAnchor
