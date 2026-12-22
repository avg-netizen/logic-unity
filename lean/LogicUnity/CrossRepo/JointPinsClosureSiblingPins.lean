import LogicUnity.CrossRepo.JointPinsClosureEdgeFlat

/-!
# Finite tests for several pinned children of one parent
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

/-- At every cut having an earlier input, the set of earlier
strict inputs has a last member. -/
def LastInput (p : Ω) :=
  ∀ v w k, p < w → w < v → DirectPin p w k →
    ∃ r l, p < r ∧ r < v ∧ DirectPin p r l ∧
      ∀ u a, p < u → u < v → DirectPin p u a → u ≤ r

structure SiblingPins (p : Ω) : Prop where
  parent : ∀ ⦃v k⦄, DirectPin p v k → p < v → ReachParent p v
  last : LastInput p

def EarlierSiblings (z d j : Ω) :=
  ∀ p < j, AnyMotion z d p → SiblingPins p

include hreg in
theorem SinglePin.siblings (T : SinglePin p) : SiblingPins p := by
  refine ⟨fun {_ _} H g => T.parent hreg H g,?_⟩
  intro v w k s b H
  exact ⟨w,k,s,b,H,fun _ _ g _ P => (T P g H s).le⟩

theorem EarlierSingle.siblings (T : EarlierSingle (o) d j) : EarlierSiblings (o) d j :=
  fun p h M => (T p h M).siblings hreg

/-- This criterion is local. There is no uniform bound on the
number of strict pins across different starts. -/
theorem LastInput.of_finite (F : Finset Ω)
    (H : ∀ w k, p < w → DirectPin p w k → w ∈ F) : LastInput p := by
  classical
  intro v w k g b T
  let S' := F.filter (fun a => p < a ∧ a < v ∧ ∃ l, DirectPin p a l)
  have m : S'.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨H _ _ g T,g,b,k,T⟩⟩
  obtain ⟨_,G,B,l,Y⟩ := Finset.mem_filter.mp (S'.max'_mem m)
  exact ⟨_,l,G,B,Y,fun _ _ h a Z =>
    S'.le_max' _ (Finset.mem_filter.mpr ⟨H _ _ h Z,h,a,_,Z⟩)⟩

/-- A finite copy fixing the parent cannot lower this input. -/
def PinStamp (p v k : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧ ∀ ⦃F s b f⦄, A ⊆ F → PosCopy s b F f →
    f p = p → v ≤ f v

include hreg in
theorem LastInput.stamp (T : LastInput p) (Y : DirectPin p v k) (g : p < v)
    (K : v ⋖ k) : PinStamp p v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  induction v using WellFoundedLT.induction generalizing k with
  | ind v ih =>
    suffices H : ∃ A : Finset Ω, (∀ z ∈ A, z ≤ k) ∧
        ∀ ⦃F s b f⦄, A ⊆ F → PosCopy s b F f → f p = p →
          ∀ w l, p < w → w < v → DirectPin p w l → w < f v by
      obtain ⟨A,L,W⟩ := H
      refine ⟨{p,v,k} ∪ A,?_,?_⟩
      · intro z i
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with (rfl|rfl|rfl)|i
        exacts [g.le.trans K.le,K.le,le_rfl,L _ i]
      intro F s b f I P X
      have p' : p ∈ F := I (by simp)
      have v' : v ∈ F := I (by simp)
      have Z := Y.map P p' v' (I (by simp))
      rw [X] at Z
      exact le_of_not_gt fun h => lt_irrefl _ (W (fun _ m => I (by simp [m])) P X _ _
        (X.symm.trans_lt (P.mono _ p' _ v' g)) h Z)
    by_cases M : ∃ w l, p < w ∧ w < v ∧ DirectPin p w l
    · obtain ⟨w,l,s,b,H⟩ := M
      obtain ⟨r,a,G,B,Q,E⟩ := T _ _ _ s b H
      obtain ⟨c,C'⟩ := exists_covBy_of_noMaxOrder r
      obtain ⟨A,L,Z⟩ := ih _ B (Q.pull (reach_refl _) G C') G C'
      refine ⟨{r,v} ∪ A,?_,?_⟩
      · intro z i
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with (rfl|rfl)|i
        exacts [B.le.trans K.le,K.le,(L _ i).trans ((le_of_not_gt (C'.2 B)).trans K.le)]
      intro F s b f I P X w l h V R
      exact (E _ _ h V R).trans_lt ((Z (fun _ m => I (by simp [m])) P X).trans_lt
        (P.mono _ (I (by simp)) _ (I (by simp)) B))
    exact ⟨∅,by simp,fun {_ _ _ _} _ _ _ _ _ h a P => (M ⟨_,_,h,a,P⟩).elim⟩

#print axioms SinglePin.siblings
#print axioms LastInput.of_finite
#print axioms LastInput.stamp

end LogicUnity.CrossRepo.JointPinsClosure
