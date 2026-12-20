import LogicUnity.CrossRepo.JointPinsClosureBandSpacing

/-!
# Fixing an anchor with a finite test on one moving input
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

def AnchorGuard (d a b r v : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ r) ∧
    ∀ F, A ⊆ F → ∀ s f, PosCopy s d F f → f b ≤ v → f d = d → f a ≤ a

theorem InputGuard.anchor (K : InputGuard d a b r v) : AnchorGuard d a b r v := by
  obtain ⟨A,L,T⟩ := K
  exact ⟨A,L,fun _ I _ _ H m => (T _ I _ _ H m).1⟩

theorem ProperBand.guarded_promote (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ)
    (J' : AnchorGuard d a b r v) (h : b ≤ r)
    (e : E n x y) (v' : y n < δ) (u : r < y n) (j : i < n)
    (g : a ≤ x i) (l : (b ≤ y i ∧ x i ≤ v) ∨ y n ≤ v) (k : y i ≤ c)
    (T : FixThrough d n x y) : FixThrough a n x y := by
  classical
  have z := B.first.lt.trans_le (g.trans (e.shape.le _ j.le))
  have G := z.trans (e.shape.right _ _ j le_rfl)
  intro F low
  let R := insert d (F.filter (· < a))
  have m : R.Nonempty := Finset.insert_nonempty _ _
  have t' : R.max' m < a := (Finset.mem_insert.mp (R.max'_mem m)).elim
    (fun e => e.trans_lt B.first.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b',g',w,C'⟩ := B.first.below _ t'
  have T' := JointPinsClosureStuckLimit.ProperCut.promote_quiet hreg C' U.toQuietBoundary
    (JointPinsClosureStuckLimit.ProperCut.restore_quiet hreg C' U
      ((e.shape.le _ le_rfl).trans v'.le)) e v' (w.trans (g.trans_lt (e.shape.left _ _ j le_rfl))) T
  obtain ⟨A,L,K⟩ := J'
  let W := insert d (insert a (insert b (insert (y i) (F ∪ A))))
  have D : d ∈ W := by simp [W]
  have X : a ∈ W := by simp [W]
  have B' : b ∈ W := by simp [W]
  have Y : y i ∈ W := by simp [W]
  have I : F ⊆ W := fun _ m => by simp [W,m]
  obtain ⟨f,H,J⟩ := T' W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|m|m
    exacts [G,(g.trans (e.shape.le _ j.le)).trans_lt (e.shape.right _ _ j le_rfl),
      h.trans_lt u,e.shape.right _ _ j le_rfl,low _ m,(L _ m).trans_lt u])
  have V : PosCopy (x n) d W f :=
    ⟨H.mono,fun _ i t => J _ i (t.le.trans C'.low.le),H.bound,H.keep⟩
  have fd := J _ D C'.low.le
  have fb : f b ≤ v := by
    rcases l with l|l
    · have t : f b ≤ f (y i) := l.1.eq_or_lt.elim (fun w => (congrArg f w).le)
        (fun w => (H.mono _ B' _ Y w).le)
      exact (t.trans_eq (H.pin _ j.le Y)).trans l.2
    exact (H.bound _ B').le.trans ((e.shape.le _ le_rfl).trans l)
  have fa := K _ (fun _ m => by simp [W,m]) _ _ V fb fd
  have fa' : a ≤ f a := by
    have L : Reach (f a) (f (y i)) := H.keep _ _ _ (Reach.lower B.top.1
      (g.trans (e.shape.le _ j.le)) k) (fun _ _ => ⟨X,Y⟩)
    rw [H.pin _ j.le Y] at L
    exact le_of_not_gt fun y' =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero
        _ (fd.symm.trans_lt (H.mono _ D _ X B.first.lt)) y' (L.lower y'.le g)
  have V' := V.restrict I
  refine ⟨f,⟨V'.mono,fun _ i => H.fix _ (I i),fun _ k i => H.pin _ k (I i),
    V'.bound,V'.keep⟩,?_⟩
  intro z i h
  rcases h.eq_or_lt with rfl|h
  · exact le_antisymm fa fa'
  exact J _ (I i) ((R.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,h⟩))).trans g'.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputGuard.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guarded_promote
