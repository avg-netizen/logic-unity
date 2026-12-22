import LogicUnity.CrossRepo.DotJointPinsReachLimitImageClip
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighRows

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitHighImageClass
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitImageClip
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- No exact lower image below the first marked output can
belong to the terminal reach class in a high interior row.
This excludes every such image, not just the original source. -/
theorem high_interior_excludes_terminal_class_exact_image
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (High : t < x n) (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (AB : a ≤ b) (BW : b < w) (BT : Reach b t) :
    ¬UniformImage a w n x y (· = b) := by
  classical
  intro Exact
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have WL := WY.trans (Top.2 R)
  have Ra := (show Reach a l from Top.1).lower AB (BW.le.trans WL)
  have Rt := reach_trans Ra BT
  have LT := Lt.antisymm' (Top.2 Rt)
  have H := High.trans_le (e.shape.le _ le_rfl)
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder t
  have CY := le_of_not_gt (C.2 H)
  have da := M.choose_spec.1
  have DB := da.trans_le AB
  have Wt := WL.trans Lt
  have W := Wt.trans_lt C.lt
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_compression_at_exact_image hreg U M Q Top Lt Earlier Rows e V s R Yt
      AW.le WL (Lt.trans_lt H) Md Marks Wm AB BW AW Exact F LF
  have Move : Motion d c b w := by
    refine ⟨BW,unfold_E.mpr ⟨trip_shape DB BW.le W,?_⟩⟩
    intro F FL
    let G := insert l F
    have S : F ⊆ G := Finset.subset_insert _ _
    have lg : l ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,L,Fd,_,Fw,Fl⟩ := Lower G (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun H => (C.le_of_lt (FL _ H)).trans_eq LT))
    refine ⟨f,fun _ m _ p => L.mono _ (S m) _ (S p),fun _ m => L.fix _ (S m),?_,?_,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (FL _ m)).elim]
    · intro z m
      rcases ((C.le_of_lt (FL _ m)).trans_eq LT).eq_or_lt with E|E
      · exact ((congrArg f E).trans Fl).trans_lt (Lt.trans_lt C.lt)
      exact ((L.mono _ (S m) _ lg E).trans_eq Fl).trans (Lt.trans_lt C.lt)
    intro n x y E On
    exact L.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  obtain ⟨F,FL,FT⟩ := Md
  let G := ({d,a,w,k} : Finset Ω) ∪ F
  have GL' (z) (m : z ∈ G) : z < y n := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [da.trans (AW.trans (Wt.trans_lt H)),AW.trans (Wt.trans_lt H),Wt.trans_lt H,KY,FL _ m]
  obtain ⟨A,f,Resp,I,_,Fw,Small⟩ := Exact G GL'
  have aG : a ∈ A := I (by simp [G])
  have wG : w ∈ A := I (by simp [G])
  have kG : k ∈ A := I (by simp [G])
  have Pos : PosCopy (x n) (x 0) A f := ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩
  have Fd := FT _ _ Resp (Finset.subset_union_right.trans I)
  have Fa := Small a (by simp [G]) AW
  have Pin := P.map Pos aG wG kG
  have Rb : Reach (f a) b := Fw ▸ Pin.reach
  have DA := Fd.trans_lt (Pos.mono _ (I (by simp [G])) _ aG da)
  have Act := (ChainActive.before hreg (.inr M) (Rb.lower Fa.le AB) DA.le).resolve_left DA.ne'
  have Mb := Fw ▸ Pin.active hreg Act (Pos.mono _ aG _ wG AW)
  exact (lt_irrefl b) (U.minimal.above_quiet hreg U.base Move.2 C.lt (CY.trans_lt V)
    (i:=1) (by decide) (U.limit.1.trans DB) BW Wt (U.quiet_at hreg Mb.choose_spec (BW.le.trans Wt)) BT)

#print axioms high_interior_excludes_terminal_class_exact_image
end LogicUnity.CrossRepo.DotJointPinsReachLimitHighImageClass
