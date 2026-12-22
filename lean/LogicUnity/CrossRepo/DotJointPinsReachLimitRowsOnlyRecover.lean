import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepOuterMotion
import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRecover
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitMark DotJointPinsReachLimitPlan
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPivot DotJointPinsReachLimitPlanFixed
open DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitRowsOnlyRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j w k : Ω}

theorem recover_outgoing_from_greatest_from_rows (Pin : PinnedFrom d b j)
    (Max : ∀ a, PinnedFrom d a j → a ≤ b)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : Motion b k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) :
    DirectPin j w k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.1.le,le_rfl]
  intro F LF
  let A := insert b (F.filter (· < j))
  have Ne := Finset.insert_nonempty b (F.filter (· < j))
  have L : A.max' Ne < j := (Finset.mem_insert.mp (A.max'_mem Ne)).elim
    (fun e => e.trans_lt Pin.lt) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨v,G,B,Rv,NC,Inherit⟩ := compatible_child_cofinal hreg U ((reach_le R).trans V) Act Q _ L
  have bv := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G
  have dv := Pin.low.trans bv
  have Mv := (ChainActive.before hreg (.inr Act) Rv dv.le).resolve_left dv.ne'
  obtain ⟨p,W⟩ := exists_covBy_of_noMaxOrder v
  have pj : p < j := (le_of_not_gt (W.2 B)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ W⟩
  have Rw := reach_trans Rv R
  have kδ := U.room V K
  have BD := QuietObstruction.anchored hreg U Pin.low.le H kδ V
  let C := {d,b,v,p,w} ∪ F
  have CL (a) (m : a ∈ C) : a ≤ w := by
    simp only [C,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [(dv.trans (B.trans H.1)).le,(Pin.lt.trans H.1).le,(B.trans H.1).le,
      (pj.trans H.1).le,le_rfl,K.le_of_lt (LF _ m)]
  obtain ⟨P⟩ := repair_from_rows_only hreg U Mv W (pj.le.trans H.1.le) Rw V (Rows _ B (no_step_of_reach Rv B) Mv)
    (fun _ L => Rows _ (L.trans B))  (c:=k) C CL
  have PL (a) (m : a ∈ P.test) : a ≤ w := (P.test_range _ m).elim (CL _) (fun L =>
    L.trans (pj.trans H.1).le)
  let S := insert v P.guard
  have Mark (a) (m : a ∈ S) : Marked (Response 2 (triple b j k) (triple b w k) E E) k a a := by
    have T : Compatible d a v ∧ AnyMotion (o) d a := (Finset.mem_insert.mp m).elim
      (fun e => e.symm ▸ ⟨Compatible.refl _ _,Mv⟩) (P.guard_sound _)
    have av := T.1.le
    have R := reach_trans T.1.reach Rw
    obtain ⟨Mk,_⟩ := (Rows _ (av.trans_lt B) (no_step_of_reach (reach_trans T.1.reach Rv) (av.trans_lt B)) T.2 H.2 kδ (i:=1) (by decide)
        (reach_le R) V R BD).resolve_right (by
      rintro ⟨_,_,c,g,PC,N⟩
      have cb := Max _ (PC.trim hreg (g.trans_lt (av.trans_lt B)) ‹Reach j w›)
      exact N ⟨{c},by intro z m; obtain rfl := Finset.mem_singleton.mp m; change z < k; exact cb.trans_lt ((Pin.lt.trans H.1).trans K.lt),
        fun _ _ T S => by
          have C := S (Finset.mem_singleton_self _)
          exact cb.eq_or_lt.elim (fun e => e.symm ▸ (T.pin 0 (by decide) (e ▸ C)).ge)
            (fun e => (T.fix _ C e).ge)⟩)
    exact Mk.here
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  let G' := P.test ∪ J
  have PG : P.test ⊆ G' := Finset.subset_union_left
  have CG : C ⊆ G' := P.contains.trans PG
  have FG : F ⊆ G' := (show F ⊆ C from Finset.subset_union_right).trans CG
  obtain ⟨f,Cp⟩ := H.2.respond G' (fun a m => (Finset.mem_union.mp m).elim
    (fun m => (PL _ m).trans_lt K.lt) (JL _))
  have fv := JT _ _ Cp Finset.subset_union_right _ (Finset.mem_insert_self _ _)
  have vp : v ∈ G' := CG (by simp [C])
  have pp : p ∈ G' := CG (by simp [C])
  have wp : w ∈ G' := CG (by simp [C])
  have bp : b ∈ G' := CG (by simp [C])
  have dp : d ∈ G' := CG (by simp [C])
  have Fp : p ≤ f p := le_of_not_gt (W.2 (fv.trans_lt (Cp.mono _ vp _ pp W.lt)))
  have Fw : f w = j := Cp.pin 1 (by decide) wp
  have Fb : f b = b := Cp.pin 0 (by decide) bp
  have Pos : PosCopy k d G' f := ⟨Cp.mono,fun _ m L => Cp.fix _ m (L.trans Pin.low),Cp.bound,Cp.keep⟩
  have OM : OriginMoves d v P.test f := by
    intro a m H
    rcases H with T|⟨rfl,C⟩
    · have cb := Max _ (Inherit _ T)
      have Fix : f a = a := cb.eq_or_lt.elim (fun e => e.symm ▸ Fb) (Cp.fix _ (PG m))
      exact ⟨Fix.ge,fun E => (E.ne Fix.symm).elim⟩
    exact (NC C).elim
  have RI : RowsAtImages (o) d v t δ P.test f := by
    intro a m H
    rcases H with T|⟨rfl,C⟩
    · have cb := Max _ (Inherit _ T)
      have Fix : f a = a := cb.eq_or_lt.elim (fun e => e.symm ▸ Fb) (Cp.fix _ (PG m))
      exact Fix.symm ▸ Rows _ (T.lt.trans B) T.cofinal.no_step (T.above hreg Mv)
    exact (NC C).elim
  let g := restoreThrough p f
  refine ⟨g,fun _ a _ m => restore_order Cp.mono pp Fp _ (FG a) _ (FG m),?_,?_,?_,?_⟩
  · intro z m zL
    exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m,zL⟩))).trans (G.le.trans W.le))
  · intro i r m
    interval_cases i
    · exact (show g w = f w from if_neg (pj.trans H.1).not_ge).trans Fw
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    unfold g restoreThrough
    split
    · exact LF _ m
    exact Cp.bound _ (FG m)
  intro n x y e m
  exact P.preserve (Pos.restrict PG) (fun _ m => K.le_of_lt (Cp.bound _ (PG m)))
    (Cp.fix _ dp Pin.low) (fun _ m => JT _ _ Cp Finset.subset_union_right _ (Finset.mem_insert_of_mem m))
    OM RI e (fun _ r => ⟨Finset.mem_union_right _ (m _ r).1,Finset.mem_union_right _ (m _ r).2⟩)
    (LF _ (m _ le_rfl).2)

#print axioms recover_outgoing_from_greatest_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRecover
