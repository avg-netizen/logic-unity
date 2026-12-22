import LogicUnity.CrossRepo.JointPinsClosureClearFrame

/-!
# Finite tests on any interval with bounded reach maxima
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

/-- At the maximum horizon c, every lower input is protected.
Only the maxima of accumulated inputs need to fit in c. -/
def PinRoom (b p v c : Ω) :=
  ∀ a, p < a → a ≤ v → InputLimit b a → ∀ w, Reach a w → w ≤ c

theorem LocalStamp.last (H : LastAt b v) (g : b ≤ p) (u : p < v)
    (K : v ⋖ k) (B : k ≤ c) (T : DirectPin b v k)
    (I : ∀ w l, p < w → w < v → DirectPin b w l → LocalStamp b p w c) :
    LocalStamp b p v c := by
  classical
  suffices Z : ∃ w, p ≤ w ∧ w < v ∧ LocalStamp b p w c ∧
      ∀ z l, p < z → z < v → DirectPin b z l → z ≤ w by
    obtain ⟨w,h,a,⟨A,L,M⟩,Y⟩ := Z
    refine ⟨{b,p,w,v,k} ∪ A,?_,?_⟩
    · intro z i
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with (rfl|rfl|rfl|rfl|rfl)|i
      exacts [g.trans (u.le.trans (K.le.trans B)),u.le.trans (K.le.trans B),
        a.le.trans (K.le.trans B),K.le.trans B,B,L _ i]
    intro F s f W R X D
    have V : v ∈ F := W (by simp)
    have d := M (fun _ m => W (by simp [m])) R X D
    have E := T.map R (W (by simp)) V (W (by simp))
    rw [X] at E
    have m := d.trans_lt (R.mono _ (W (by simp)) _ V a)
    exact le_of_not_gt fun l => m.not_ge (Y _ _ (h.trans_lt m) l E)
  by_cases M : ∃ w l, p < w ∧ w < v ∧ DirectPin b w l
  · obtain ⟨w,l,s,a,P⟩ := M
    obtain ⟨r,d,_,r',Q,L⟩ := H _ _ (g.trans_lt s) a P
    have R := s.trans_le (L _ _ (g.trans_lt s) a P)
    exact ⟨r,R.le,r',I _ _ R r' Q,fun _ _ h q => L _ _ (g.trans_lt h) q⟩
  exact ⟨_,le_rfl,u,.base _ _ _,fun _ _ h q P => (M ⟨_,_,h,q,P⟩).elim⟩

theorem ClearFrame.stamp (U : QuietObstruction q d t δ) (D : ClearFrame (o) d j t δ)
    (M : AnyMotion (o) d b) (G : b ≤ p) (H : p < v) (X : v < j)
    (P : PinnedFrom d b v) (K : v ⋖ k) (B : k ≤ c) (R : PinRoom b p v c) :
    LocalStamp b p v c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  induction v using WellFoundedLT.induction generalizing k with
  | ind v ih =>
    have Y (w l) (a : p < w) (r : w < v) (T : DirectPin b w l) : LocalStamp b p w c := by
      obtain ⟨q,L⟩ := exists_covBy_of_noMaxOrder w
      have V := le_of_not_gt (L.2 r)
      exact ih w r a (r.trans X) ⟨P.low,G.trans_lt a,_,T⟩ L (V.trans (K.le.trans B))
        (fun _ g h => R _ g (h.trans r.le))
    by_cases N : InputLimit b v
    · obtain ⟨l,T,Z⟩ := D.twin hreg U M N X K
      apply Z.stamp hreg U T (R v H le_rfl N l T.1)
      intro x h
      obtain ⟨u,_,s,l,_,F⟩ := N.near _ (max_lt H h)
      exact ⟨u,(le_max_right _ _).trans s.le,l,Y _ _ ((le_max_left _ _).trans_lt s) l F⟩
    exact LocalStamp.last (D.last hreg U M X.le N) G H K B
      (P.pin.choose_spec.pull (reach_refl _) P.lt K) Y

#print axioms LocalStamp.last
#print axioms ClearFrame.stamp

end LogicUnity.CrossRepo.JointPinsClosure
