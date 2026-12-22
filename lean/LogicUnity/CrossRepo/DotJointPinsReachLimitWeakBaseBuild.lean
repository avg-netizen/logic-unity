import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBaseKeep
import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
import LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBaseBuild
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitAncestorCatalog
open DotJointPinsReachLimitPacketKeep DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitPlanBuild DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBaseKeep
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ u k l c r w p : Ω}

def MarkedFixAt (z d u r k l c t δ : Ω) :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → k < y n → y n < c → y n ≤ l →
    i < n → Reach u (y i) → y i ≤ t → y n < δ →
    Marked (Response n x y E E) (y n) d d → SourceMark d u n x y → (∀ m ≤ n, x m ≤ u → x m = y m) →
    RootPin r k n x → FixThrough k n x y

/-- Put the finitely many exceptional origins and one earlier compatible
packet together. The earlier packet is needed only for an all-marked
row with no proper input in the protected final interval. -/
theorem make_weak_packet (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Earlier : EarlierSourceTests (o) d u t δ)
    (Fix : MarkedFixAt (o) d u r k l c t δ)
    (CP : Compatible d w u) (PK : p ≤ k)
    (Origins : ∀ a, NeedsPin d w a → NeedsPin d u a)
    {F : Finset Ω} (FL : ∀ z ∈ F, z ≤ l)
    (Low : ∀ z ∈ F, z < r → z ≤ p)
    (L : WeakRepairPacket (o) d w p l c t δ F) :
    ∃ Q : WeakRepairPacket (o) d u k l c t δ F, ∀ a ∈ Q.guard, a = u ∨ a ∈ L.guard := by
  classical
  obtain ⟨G,FG,Gall,GA⟩ := finite_ancestor_packet F d u
  let H := L.test ∪ (G ∪ {q,d,u,k})
  let S := insert u L.guard
  have pH : L.test ⊆ H := Finset.subset_union_left
  have GH : G ⊆ H := Finset.subset_union_left.trans Finset.subset_union_right
  have FH := L.contains.trans pH
  have qH : q ∈ H := by simp [H]
  have dH : d ∈ H := by simp [H]
  have uH : u ∈ H := by simp [H]
  have kH : k ∈ H := by simp [H]
  refine ⟨⟨H,S,FH,?_,?_,?_,?_⟩,fun _ m => Finset.mem_insert.mp m⟩
  · intro a aS
    exact (Finset.mem_insert.mp aS).elim (fun E => E ▸ uH) (fun m => pH (L.guard_mem m))
  · intro a m
    simp only [H,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with m|m|rfl|rfl|rfl|rfl
    · exact (L.test_range _ m).imp id (fun h => h.trans PK)
    · exact (Gall _ m).imp id (fun H => (H.elim Eq.le (fun P => P.lt.le)).trans K.le)
    exacts [.inr (U.limit.1.le.trans (M.choose_spec.1.le.trans K.le)),.inr (M.choose_spec.1.le.trans K.le),.inr K.le,.inr le_rfl]
  · intro a m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨Compatible.refl _ _,M⟩
    obtain ⟨C,A⟩ := L.guard_sound _ m
    exact ⟨C.trans CP,A⟩
  intro s f P fL Fd Marks Moves Images n x y e On C
  have Fu := Marks _ (Finset.mem_insert_self _ _)
  refine keep_with_lowered_base hreg U M RS Rows Earlier K R T P qH dH uH kH Fd Fu
    e (fun _ m => ⟨FH (On _ m).1,FH (On _ m).2⟩) (FL _ (On _ le_rfl).2)
    (fL _ (FH (On _ le_rfl).2)) (fun a Qa NA => ?_) ?_
  · have aH := GH (GA _ _ _ e On _ NA)
    have N : NeedsPin d u a := NA.1.elim (fun E => .inr ⟨E,E ▸ Qa⟩) Or.inl
    exact ⟨aH,(Moves _ aH N).1,(Moves _ aH N).2,Images _ aH N⟩
  intro i iN g h Md S Same
  by_cases Root : RootPin r k n x
  · obtain ⟨a,ha,lower,ka⟩ := Root
    have FK := le_of_not_gt (K.2 (Fu.trans_lt (P.mono _ uH _ kH K.lt)))
    have x0 := (Nat.zero_le a).eq_or_lt.elim
      (fun E => (congrArg x E).le.trans ka) (fun E => (e.shape.left _ _ E ha.le).le.trans ka)
    have Xn := lt_of_not_ge fun E => h.not_ge ((Same _ le_rfl E).symm.le.trans E)
    have BV := (e.shape.right _ _ iN le_rfl).le.trans ((FL _ (On _ le_rfl).2).trans T)
    have F := Fix e h C (FL _ (On _ le_rfl).2) iN (R.lower g ((e.shape.right _ _ iN le_rfl).le.trans (FL _ (On _ le_rfl).2)))
      BV (((FL _ (On _ le_rfl).2).trans T).trans_lt U.base.bound) Md S (fun _ g h => Same _ g (h.trans K.le)) ⟨a,ha,lower,ka⟩
    exact mapped_suffix hreg P e (fun _ m => ⟨FH (On _ m).1,FH (On _ m).2⟩)
      F kH kH le_rfl FK Xn x0 (fun _ m => Same _ m.le)
      (fun _ _ _ E A B _ _ => through_head E (A.trans B.symm) (FK.trans_eq A.symm))
  · have LowX (i) (m : i ≤ n) (L' : x i ≤ k) : x i ≤ p := by
      have S := m.lt_of_ne (fun E => h.not_ge ((congrArg y E.symm).le.trans
        ((Same _ m L').symm.le.trans L')))
      exact Low _ (On _ m).1 (lt_of_not_ge (fun a => Root ⟨i,S,a,L'⟩))
    have LowY (i) (m : i ≤ n) (L' : y i ≤ k) : y i ≤ p :=
      (Same _ m ((e.shape.le _ m).trans L')).symm.le.trans (LowX _ m ((e.shape.le _ m).trans L'))
    have P' := L.preserve (P.restrict pH) (fun _ m => fL _ (pH m)) Fd
      (fun _ m => Marks _ (Finset.mem_insert_of_mem m))
      (fun _ m Q => Moves _ (pH m) (Origins _ Q))
      (fun _ m Q => Images _ (pH m) (Origins _ Q)) e On C
    refine P'.congr ?_ ?_
    · intro i m
      change restoreThrough p f (x i) = restoreThrough k f (x i)
      by_cases X : x i ≤ k
      · exact (if_pos (LowX _ m X)).trans (if_pos X).symm
      exact (if_neg (fun e => X (e.trans PK))).trans (if_neg X).symm
    · intro i m
      change restoreThrough p f (y i) = restoreThrough k f (y i)
      by_cases X : y i ≤ k
      · exact (if_pos (LowY _ m X)).trans (if_pos X).symm
      exact (if_neg (fun e => X (e.trans PK))).trans (if_neg X).symm

end LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBaseBuild
