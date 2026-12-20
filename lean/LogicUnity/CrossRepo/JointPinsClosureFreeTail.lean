import LogicUnity.CrossRepo.JointPinsClosureLayerMapKeep

/-!
# Every finite movement to the rigid point allows all lower anchors

The induction is on the input of a movement. Choose an additional
point below q whose image lies above the low part of the test. The
finite interval above q can then be compressed without moving any
test value below q, using the earlier anchor extensions.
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


open JointPinsSuccInsertInduction (CanSlideUp)

include hreg in
theorem free_tail (D : LongRigid (o) q) (A : CanSlideUp c p)
    (w : q ⋖ p) (U : FiniteLayer q b) : FreeTail (o) q b := by
  classical
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro a s M r l
    refine ⟨M.1,unfold_E.mpr ⟨trip_shape l M.1.le s.lt,?_⟩⟩
    intro F low
    have L (z) (h : z ∈ F) := s.le_of_lt (low _ h)
    let B := insert r (F.filter (· < q))
    have m : B.Nonempty := Finset.insert_nonempty _ _
    let z := B.max' m
    have k : z < q := (Finset.mem_insert.mp (B.max'_mem m)).elim
      (fun h => h.trans_lt l) (fun h => (Finset.mem_filter.mp h).2)
    have V := D.2 _ U
    have I := U.elim fun _ h => finite_interval h
    obtain ⟨d,g,f,H,P,K⟩ := motion_low_high hreg D.1 V M k
      (F:=I.toFinset) (fun _ j => (I.mem_toFinset.mp j).2.trans_lt s.lt)
    have G : LayerMap hreg q b d a F (insert d I.toFinset) f :=
      ⟨H,fun _ u v => Finset.mem_insert_of_mem (I.mem_toFinset.mpr ⟨u,v⟩),g,
        Finset.mem_insert_self _ _,P,fun _ u v =>
          (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨u,v⟩))).trans_lt K,
        L,M.1⟩
    refine ⟨lowerPart q f,G.mono hreg,fun _ _ v => if_pos (v.trans l),?_,?_,?_⟩
    · intro i j e
      interval_cases i
      · exact if_pos l
      · exact (show lowerPart q f b = f b from if_neg M.1.not_gt).trans P
      exact (lt_irrefl a (low _ e)).elim
    · intro u h
      change lowerPart q f u < a
      rcases lt_or_ge u q with v|v
      · exact (show lowerPart q f u = u from if_pos v).trans_lt (v.trans (M.1.trans s.lt))
      exact (show lowerPart q f u = f u from if_neg v.not_gt).trans_lt
        ((G.high hreg h v).2.trans_lt (M.1.trans s.lt))
    exact fun _ _ _ e m => G.keep hreg D U A w (fun _ u => ih _ u) e m

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.free_tail
