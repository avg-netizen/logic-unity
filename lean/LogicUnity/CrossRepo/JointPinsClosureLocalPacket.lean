import LogicUnity.CrossRepo.JointPinsClosureLocalReset

/-!
# Finite tests for restoring all pins below a specified bound

The construction follows Dot’s RowsOnlyWeakBaseKeep and RowsOnlyWeakBaseBuild.
Both the source and its image have roofs at most l. In particular, rows at
the upper endpoint κ never enter, even in the exceptional branch.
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
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}

theorem local_restore_ancestral_exception (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (S : OriginOrSelf d u a)
    (K : u ⋖ k) (e : E n x y) (m : On F n x y) (iN : i < n)
    (K' : k < y n) (V : y n ≤ t) (V' : f (y n) ≤ t)
    (Imm : y i ⋖ y n) (T : DirectPin a (y i) (y n)) (X : RootException d a n x y i)
    (P : PosCopy s' d F f) (aF : a ∈ F) (kF : k ∈ F)
    (R : k ≤ f k) (B : a ≤ f a)
    (Rise : a < f a → PinnedFrom d a (f a))
    (Lκ : f (y n) < κ) (Rows : SourceRow (o) d (f a) t κ) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  have Act := S.elim (fun e => e.symm ▸ M) (fun P => P.above hreg M)
  have ak := (S.elim (fun e => e.le) (fun P => P.lt.le)).trans K.le
  have A := T.map P aF (m _ iN.le).2 (m _ le_rfl).2
  have fY := P.mono _ aF _ (m _ iN.le).2 X.motion.1
  have H := local_source_row_forces_pin_step hreg U A (Act.choose_spec.1.le.trans B) fY V' Lκ Rows
  have new : DirectPin a (f (y i)) (f (y n)) := by
    rcases B.eq_or_lt with e|e
    · exact e.symm ▸ A
    exact direct_pin_trans (Rise e).pin.choose_spec A H e fY
  have wk := (Imm.le_of_lt K').lt_of_ne fun e =>
    QuietObstruction.safe_succ hreg U M K (K'.le.trans V)
      (e ▸ T.active hreg Act X.motion.1)
  exact X.restore iN e m P.mono kF R ak wk H new

theorem local_keep_with_lowered_base_from_rows (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (R : SourceRow (o) d u t κ)
    (A : SourceRowsBefore (o) d u t κ)
    (K : u ⋖ k) (Lκ : l < κ) (ReachL : Reach u l) (T : l ≤ t)
    (P : PosCopy s' d F f) (qF : q ∈ F) (dF : d ∈ F) (uF : u ∈ F) (kF : k ∈ F)
    (Fd : f d ≤ d) (Fu : u ≤ f u)
    (e : E n x y) (m : On F n x y) (Y : y n ≤ l) (V : f (y n) ≤ l)
    (Anc : ∀ a, ReachCofinal a a → LeastUnmarkedAncestor d u (n,x,y) a →
        a ∈ F ∧ a ≤ f a ∧ (a < f a → PinnedFrom d a (f a)) ∧ SourceRow (o) d (f a) t κ)
    (Fixed : ∀ i, i < n → u ≤ y i → k < y n →
      Marked (Response n x y E E) (y n) d d → SourceMark d u n x y → (∀ i ≤ n, x i ≤ k → x i = y i) →
      E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y)) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  classical
  have FK := le_of_not_gt (K.2 (Fu.trans_lt (P.mono _ uF _ kF K.lt)))
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  by_cases G : ∃ i < n, u ≤ y i
  · obtain ⟨i,s,g⟩ := G
    have yT := Y.trans T
    have yi := (e.shape.right _ _ s le_rfl).le.trans Y
    have eps := yT.trans_lt U.base.bound
    have fT := V.trans T
    have Ri := ReachL.lower g yi
    by_cases Md : Marked (Response n x y E E) (y n) d d
    · rcases local_split_with_least_ancestor_from_rows hreg M R A e (Y.trans_lt Lκ) s Ri (yi.trans T) Md
        with ⟨Marks,Eq⟩|⟨a,Origin,Q,Imm,Pin,Root,No⟩
      · exact Fixed _ s g h Md Marks (source_agrees_through_next K e Marks Eq)
      obtain ⟨aF,Fa,Rise,Row⟩ := Anc _ Q No
      exact local_restore_ancestral_exception hreg U M Origin K e m s h yT fT Imm Pin Root P aF kF FK Fa Rise (V.trans_lt Lκ) Row
    have X := QuietObstruction.exceptional hreg U e eps s (M.choose_spec.1.le.trans g)
      (yi.trans T) Md
    have H := U.immediate hreg X.motion
    have Pin := (QuietObstruction.direct hreg U X.motion yT).map P dF (m _ s.le).2 (m _ le_rfl).2
    have Fd' : f d = d := Fd.eq_or_lt.resolve_right (by
      intro Low
      have QF : q < f d := (P.fix _ qF U.limit.1).symm.trans_lt (P.mono _ qF _ dF U.limit.1)
      have Fyi : u ≤ f (y i) := Fu.trans (g.eq_or_lt.elim (fun eq => (congrArg f eq).le)
        (fun L => (P.mono _ uF _ (m _ s.le).2 L).le))
      have Dn := (M.choose_spec.1.trans_le Fyi).trans (P.mono _ (m _ s.le).2 _ (m _ le_rfl).2
        (e.shape.right _ _ s le_rfl))
      have Eq : f d = f (y i) := U.quiet 1 _ _ Pin Dn.le (fT.trans_lt U.base.bound)
        0 (by decide) QF.le Low
      exact (P.mono _ dF _ (m _ s.le).2 X.motion.1).ne Eq)
    rw [Fd'] at Pin
    have fd := Fd'.symm.trans_lt (P.mono _ dF _ (m _ s.le).2 X.motion.1)
    have Imm := U.immediate hreg (Pin.motion ((botElem_le hreg _).trans_lt U.limit.1) fd)
    have Safe := QuietObstruction.safe_succ hreg U M K (h.le.trans yT)
    have wk := (H.le_of_lt h).lt_of_ne fun e => Safe ⟨_,e ▸ X.motion⟩
    exact X.restore s e m P.mono kF FK (M.choose_spec.1.le.trans K.le) wk Imm Pin
  push Not at G
  have H := FK.trans_lt (P.mono _ kF _ (m _ le_rfl).2 h)
  exact restore_lower ((FiniteLayer.base u).next K) e m h G
    (ReachL.lower (K.le.trans h.le) Y) (ReachL.lower (K.le.trans H.le) V) H
    (restore_order P.mono kF FK) (P.keep _ _ _ e m) kF FK P.mono

theorem local_make_weak_packet_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (K : u ⋖ k) (KL : k ≤ l) (Lκ : l < κ) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t κ) (Rows : SourceRowsBefore (o) d u t κ)
    (Fix : DotJointPinsReachLimitWeakBaseBuild.MarkedFixAt (o) d u r k l c t κ)
    (CP : Compatible d w u) (PK : p ≤ k)
    (Origins : ∀ a, NeedsPin d w a → NeedsPin d u a)
    {F : Finset Ω} (FL : ∀ z ∈ F, z ≤ l)
    (Low : ∀ z ∈ F, z < r → z ≤ p)
    (L : WeakRepairPacket (o) d w p l c t κ F) :
    ∃ Q : WeakRepairPacket (o) d u k l c t κ F, ∀ a ∈ Q.guard, a = u ∨ a ∈ L.guard := by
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
  refine local_keep_with_lowered_base_from_rows hreg U M RS Rows K Lκ R T P qH dH uH kH Fd Fu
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
      BV ((FL _ (On _ le_rfl).2).trans_lt Lκ) Md S (fun _ g h => Same _ g (h.trans K.le)) ⟨a,ha,lower,ka⟩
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

#print axioms local_restore_ancestral_exception
#print axioms local_keep_with_lowered_base_from_rows
#print axioms local_make_weak_packet_from_rows

end LogicUnity.CrossRepo.JointPinsClosure
