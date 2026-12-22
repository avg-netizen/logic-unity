import LogicUnity.CrossRepo.DotJointPinsReachLimitSource

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHorizon
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitRebase DotJointPinsReachLimitMark
open DotJointPinsReachLimitSource
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v p w k l : Ω}

/-- At a cofinal flat roof, an outgoing pin at an immediate successor
puts its roof in reach as well. The proof lowers the pinned top after
an arbitrary finite positive response. -/
theorem outgoing_roof_reached (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (L : j ≤ t)
    (Y : DirectPin j w k) (K : w ⋖ k) (H : j < w) :
    Reach j k := by
  classical
  have A := U.limit.flat L U.base.bound (U.quiet_at hreg D.active.choose_spec L)
  have db := D.pin.low.trans D.pin.lt
  have R := reach_trans (U.limit.reach hreg U.lt.le).2 (reach_refl t)
  have dj := R.lower db.le L
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => H.le.trans K.le⟩,?_⟩
  intro F LF
  let G := insert w F
  have WG : w ∈ G := Finset.mem_insert_self _ _
  have FG : F ⊆ G := Finset.subset_insert _ _
  have Gk (z) (m : z ∈ G) : z < k :=
    (Finset.mem_insert.mp m).elim (fun e => e.trans_lt K.lt) (LF _)
  obtain ⟨f,Q⟩ := Y.respond G Gk
  have FW : f w = j := Q.pin 0 (by decide) WG
  have fG (z) (m : z ∈ G) : f z ≤ j := ((K.le_of_lt (Gk _ m)).eq_or_lt.elim
    (fun a => (congrArg f a).le.trans_eq FW) (fun a => (Q.mono _ m _ WG a).le.trans_eq FW))
  let Z := G.image f
  let M := insert d (Z.filter (· < j))
  have NE := Finset.insert_nonempty d (Z.filter (· < j))
  have Mj : M.max' NE < j := (Finset.mem_insert.mp (M.max'_mem NE)).elim
    (fun e => e.trans_lt db) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨r,h,s,_⟩ := D.cofinal _ Mj
  have P := A.down dj (F:=Z) (fun z zZ => by
    obtain ⟨a,aG,rfl⟩ := Finset.mem_image.mp zZ
    exact fG _ aG)
    (fun z zZ h' => (M.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨zZ,h'⟩))).trans_lt h)
    ((M.le_max' _ (Finset.mem_insert_self _ _)).trans h.le) s
  let f' := Function.update id j r ∘ f
  have fg (z) (m : z ∈ F) : f z ∈ Z := Finset.mem_image_of_mem _ (FG m)
  refine ⟨f',fun _ a _ c g => P.mono _ (fg _ a) _ (fg _ c) (Q.mono _ (FG a) _ (FG c) g),
    ?_,?_,fun _ m => P.bound _ (fg _ m),?_⟩
  · intro z m zJ
    have eq := Q.fix _ (FG m) zJ
    change Function.update id j r (f z) = z
    rw [eq,Function.update_of_ne zJ.ne]
    rfl
  · intro a h m
    obtain rfl : a = 0 := by omega
    exact (lt_irrefl k (LF _ m)).elim
  intro n x y e m
  exact P.keep _ _ _ (Q.keep _ _ _ e (fun _ i => ⟨FG (m _ i).1,FG (m _ i).2⟩))
    (fun _ i => ⟨fg _ (m _ i).1,fg _ (m _ i).2⟩)

theorem twin_horizon_mark (U : QuietObstruction q d t δ)
    (T : TwinGuard (o) d b v p l t δ)
    (R : IsGreatest {z | Reach v z} l) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ l) ∧ ∀ ⦃F s f⦄, A ⊆ F → PosCopy s b F f →
      f b = b → v ≤ f v → l ≤ f l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have Fix := T.fix_below hreg U c (fun _ h => Cc.le_of_lt h)
  have vL := T.step.le.trans T.high
  obtain ⟨A,AL,AT⟩ := max_level hreg ((botElem_le hreg _).trans_lt (T.pin.low.trans T.pin.lt)) R
  let G := {d,b,v,p,l} ∪ A
  have LG (z) (m : z ∈ G) : z ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [T.pin.low.le.trans (T.pin.lt.le.trans vL),T.pin.lt.le.trans vL,vL,T.high,le_rfl,AL _ m]
  refine ⟨G,LG,?_⟩
  intro F s f I P B V
  have P' := P.restrict I
  have pG : p ∈ G := by simp [G]
  have lG : l ∈ G := by simp [G]
  have vG : v ∈ G := by simp [G]
  have P0 := le_of_not_gt (T.step.2 (V.trans_lt (P'.mono _ vG _ pG T.step.lt)))
  apply le_of_not_gt
  intro L
  have FL (z) (m : z ∈ G) : f z ≤ l := (LG _ m).eq_or_lt.elim
    (fun e => ((congrArg f e).trans_lt L).le) (fun e => ((P'.mono _ m _ lG e).trans L).le)
  have Rp : PosCopy s p G (restoreThrough p f) := by
    refine ⟨restore_order P'.mono pG P0,fun _ _ h => if_pos h.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z p with h|h
      · exact (show restoreThrough p f z = z from if_pos h).trans_lt
          (h.trans_lt (P0.trans_lt (P'.bound _ pG)))
      exact (show restoreThrough p f z = f z from if_neg h.not_ge).trans_lt (P'.bound _ m)
    intro n x y e h
    have z := (h _ le_rfl).2
    exact T.keep hreg U e h P' (by simp [G]) (by simp [G]) B pG P0
      (LG _ z) (FL _ z) ((LG _ z).trans_lt Cc.lt) Fix
  have A' := AT _ (fun _ m => by simp [G,m]) _ _ _ Rp
    (fun _ _ h => if_pos (h.trans T.step.le))
  rcases T.high.eq_or_lt with e|e
  · exact L.not_ge (e ▸ P0)
  exact L.not_ge (A'.trans_eq (show restoreThrough p f l = f l from if_neg e.not_ge))

#print axioms outgoing_roof_reached
#print axioms twin_horizon_mark

end LogicUnity.CrossRepo.DotJointPinsReachLimitHorizon

