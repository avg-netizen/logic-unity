import LogicUnity.CrossRepo.JointPinsClosureInputPair

/-!
# The precise threshold for a finite test at the first input limit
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

/-- Cofinality of strict inputs which have no immediate predecessor. -/
structure LimitInputs (b j : Ω) : Prop where
  lt : b < j
  near : ∀ x < j, ∃ v k, x < v ∧ v < j ∧ b < v ∧ ¬Step v ∧ DirectPin b v k

theorem LimitInputs.limit (H : LimitInputs b j) : InputLimit b j := by
  refine ⟨H.lt,?_⟩
  intro x h
  obtain ⟨v,k,s,g,l,_,P⟩ := H.near _ h
  exact ⟨v,k,s,g,l,P⟩

include hreg in
theorem InputLimit.stamp (T : InputLimit b j) (K : j ⋖ k) (Y : DirectPin b j k)
    (R : Reach j k) (N : ¬LimitInputs b j)
    (H : ∀ v l, b < v → v < j → v ⋖ l → DirectPin b v l → PinStamp b v l) :
    PinStamp b j k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B : ¬∀ x < j, ∃ v k, x < v ∧ v < j ∧ b < v ∧ ¬Step v ∧ DirectPin b v k :=
    fun h => N ⟨T.lt,h⟩
  push Not at B
  obtain ⟨x,h,Z⟩ := B
  obtain ⟨v,_,g,s,q,P⟩ := T.near _ h
  obtain ⟨l,L⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨A,U,D⟩ := H _ _ q s L (P.pull (reach_refl _) q L)
  refine ⟨{b,v,j,k} ∪ A,?_,?_⟩
  · intro a i
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl)|i
    exacts [T.lt.le.trans K.le,s.le.trans K.le,K.le,le_rfl,
      (U _ i).trans ((le_of_not_gt (L.2 s)).trans K.le)]
  intro F a c f I Q X
  have M : b ∈ F := I (by simp)
  have J : j ∈ F := I (by simp)
  have W : k ∈ F := I (by simp)
  have r := D (fun _ i => I (by simp [i])) Q X
  have V := Y.map Q M J W
  rw [X] at V
  have C' : Reach (f j) (f k) := Q.keep _ _ _ R (fun _ _ => ⟨J,W⟩)
  exact le_of_not_gt fun a => Z _ _ ((g.trans_le r).trans (Q.mono _ (I (by simp)) _ J s)) a
    (X.symm.trans_lt (Q.mono _ M _ J T.lt)) (no_step_of_reach C' (Q.mono _ J _ W K.lt)) V

variable (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
variable (D : FirstInput (botElem hreg) d b j) (B : j < t)
include hreg U J D B

theorem FirstInput.lower (X : LimitInputs b j) (K : j ⋖ k) (L : ∀ z ∈ F, z ≤ k) :
    ∃ f, PosCopy j j F f ∧ f b = b ∧ f j < j ∧ f j ⋖ f k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert b (F.filter (· < j))
  have N := Finset.insert_nonempty b (F.filter (· < j))
  have a : A.max' N < j := (Finset.mem_insert.mp (A.max'_mem N)).elim
    (fun e => e.trans_lt X.lt) (fun s => (Finset.mem_filter.mp s).2)
  obtain ⟨v,_,g,h,s,Z,P⟩ := X.near _ a
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder v
  have I (z) (m : z ∈ F) (p : z < j) : z < v :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,p⟩))).trans_lt g
  let f := Function.update (Function.update id j v) k w
  have T : f j = v := (Function.update_of_ne K.lt.ne _ _).trans (Function.update_self ..)
  have V : f k = w := Function.update_self ..
  have U' (z) (p : z < j) : f z = z :=
    (Function.update_of_ne (p.trans K.lt).ne _ _).trans (Function.update_of_ne p.ne _ _)
  exact ⟨f,D.pair hreg U J B K s h Z W (P.pull (reach_refl _) s W) L I U' T V,
    U' _ X.lt,T.trans_lt h,by rwa [T,V]⟩

theorem FirstInput.stamp_iff (K : j ⋖ k) :
    PinStamp b j k ↔ ¬LimitInputs b j := by
  constructor
  · rintro ⟨A,L,H⟩ X
    obtain ⟨f,P,Y,g,_⟩ := D.lower hreg U J B X K L
    exact g.not_ge (H (Finset.Subset.refl _) P Y)
  intro X
  have T := D.limit
  have R := QuietObstruction.next hreg U (D.active hreg U J B.le) B.le T.no_step K
  exact T.stamp hreg K (D.direct hreg U J B.le K) R X
    (fun _ _ g s W P => stamp_below hreg (D.prior _ T.lt D.moves) s P g W)

#print axioms InputLimit.stamp
#print axioms FirstInput.lower
#print axioms FirstInput.stamp_iff

end LogicUnity.CrossRepo.JointPinsClosure
