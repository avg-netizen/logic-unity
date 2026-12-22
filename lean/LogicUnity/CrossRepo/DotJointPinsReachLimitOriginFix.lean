import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStep

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOriginFix
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginStep
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ l k c : Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

theorem keep_fixed_origin_step (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (K : b ⋖ k) (R : Reach b l) (B : l ≤ t) (P : PosCopy s' b F f)
    (D₀ : d ∈ F) (B₀ : b ∈ F) (K₀ : k ∈ F) (Fb : f b = b)
    (e : E n x y) (m : On F n x y) (Y : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (Fix : TwinFix d b b k c) : E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  let P' : PosCopy s' d F f := ⟨P.mono,fun _ m h => P.fix _ m (h.trans D.low),
    P.bound,P.keep⟩
  exact keep_origin_step hreg U D A Act K R B P' D₀ B₀ K₀
    (P.fix _ D₀ D.low) Fb.ge
    (Fb.symm ▸ source_row_from_plain_tail hreg U D A Act)
    (fun h => (h.ne Fb.symm).elim) e m Y V W Fix
    (fun H Same No => keep_root_pin hreg e m P K₀
      (le_of_not_gt (K.2 (Fb.ge.trans_lt (P.mono _ B₀ _ K₀ K.lt)))) H Same
      (fun h => (No h).elim))

theorem fix_through_plain_origin_step (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (K : b ⋖ k) (Top : IsGreatest {z | Reach b z} l) (B : l ≤ t)
    (E : ∀ z < c, z ≤ l) : TwinFix d b b k c := by
  classical
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro n x y i e h v s g Md Mb Root
    have Y := E _ v
    have eps := (Y.trans B).trans_lt U.base.bound
    have Same := same_through_origin_next D K e eps s g
      ((e.shape.right _ _ s le_rfl).le.trans (Y.trans B))
      (Reach.lower Top.1 g ((e.shape.right _ _ s le_rfl).le.trans Y)) Md Mb
    obtain ⟨o',oi,ox,ok⟩ := Root
    have Eq := Same _ oi.le ok
    have yk : y o' ≤ k := Eq.symm ▸ ok
    obtain ⟨M,ML,MM⟩ := Mb
    intro F LF
    let G := {d,b,k,y o'} ∪ F
    let H := G ∪ M
    have GH : G ⊆ H := Finset.subset_union_left
    have FG : F ⊆ G := Finset.subset_union_right
    have FH := FG.trans GH
    have lowG (z : Ω) (a : z ∈ G) : z < y n := by
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with (rfl|rfl|rfl|rfl)|a
      exacts [D.low.trans (K.lt.trans h),K.lt.trans h,h,
        e.shape.right _ _ oi le_rfl,LF _ a]
    obtain ⟨f,P⟩ := e.respond H (fun _ a => (Finset.mem_union.mp a).elim (lowG _) (ML _))
    have fb0 := MM _ _ P Finset.subset_union_right
    have bp : b ∈ H := GH (by simp [G])
    have yop : y o' ∈ H := GH (by simp [G])
    have fY := (P.pin _ oi.le yop).trans Eq
    have fb : f b = b := by
      rcases (ox.trans_eq Eq).eq_or_lt with t|t
      · exact (congrArg f t).trans (fY.trans t.symm)
      have r := (P.mono _ bp _ yop t).trans_eq fY
      exact fb0.antisymm' (K.le_of_lt (r.trans_le yk))
    have P' : PosCopy (x n) (x 0) G f :=
      ⟨fun _ m _ p => P.mono _ (GH m) _ (GH p),fun _ m => P.fix _ (GH m),
        fun _ m => P.bound _ (GH m),fun _ _ _ e a =>
          P.keep _ _ _ e (fun _ r => ⟨GH (a _ r).1,GH (a _ r).2⟩)⟩
    obtain ⟨f',R,SameF⟩ := D.rebase hreg U Act Top B P'
      (by simp [G]) (by simp [G]) fb K (by simp [G]) (fun _ m => (lowG _ m).le.trans Y)
    have fb' := (SameF _ le_rfl).trans fb
    have kF : k ∈ G := by simp [G]
    have bF : b ∈ G := by simp [G]
    have dF : d ∈ G := by simp [G]
    have Fk : k ≤ f' k := le_of_not_gt (K.2 (fb'.ge.trans_lt (R.mono _ bF _ kF K.lt)))
    have XN : k < x n := lt_of_not_ge fun r => h.not_ge ((Same _ le_rfl r).symm.le.trans r)
    have X₀ : x 0 ≤ k := (Nat.zero_le o').eq_or_lt.elim
      (fun t => (congrArg x t).le.trans ok) (fun t => (e.shape.left _ _ t oi.le).le.trans ok)
    let out := restoreThrough k f'
    refine ⟨out,⟨fun _ m _ p => restore_order R.mono kF Fk _ (FG m) _ (FG p),?_,?_,?_,?_⟩,
      fun _ _ a => if_pos a⟩
    · exact fun z m a => if_pos (a.le.trans X₀)
    · intro a r m
      by_cases L : y a ≤ k
      · exact (show out (y a) = y a from if_pos L).trans (Same _ r ((e.shape.le _ r).trans L)).symm
      have yk := lt_of_not_ge L
      exact (show out (y a) = f' (y a) from if_neg L).trans
        ((SameF _ (K.lt.trans yk).le).trans (P.pin _ r (FH m)))
    · intro z m
      rcases le_or_gt z k with a|a
      · exact (show out z = z from if_pos a).trans_lt (a.trans_lt XN)
      exact (show out z = f' z from if_neg a.not_ge).trans_lt (R.bound _ (FG m))
    intro n' x' y' e' a
    have yF := FG (a _ le_rfl).2
    have yL := lowG _ yF
    have fL := (R.bound _ yF).le.trans ((e.shape.le _ le_rfl).trans Y)
    exact keep_fixed_origin_step hreg U D A Act K Top.1 B R dF bF kF fb' e'
      (fun _ r => ⟨FG (a _ r).1,FG (a _ r).2⟩)
      (yL.le.trans Y) fL yL (ih _ v (fun _ L => L.le.trans Y))

#print axioms keep_fixed_origin_step
#print axioms fix_through_plain_origin_step

end LogicUnity.CrossRepo.DotJointPinsReachLimitOriginFix

