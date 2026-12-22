import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ u k l c : Ω}

theorem simultaneous_mark_support {n : ℕ} {x y : ℕ → Ω}
    (S : Finset Ω) (H : ∀ a ∈ S, Marked (Response n x y E E) (y n) a a) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < y n) ∧
      ∀ F f, Response n x y E E F f → A ⊆ F → ∀ a ∈ S, a ≤ f a := by
  classical
  choose f L M using H
  let g := fun a => if h : a ∈ S then f a h else ∅
  refine ⟨S.biUnion g,?_,?_⟩
  · intro z m
    obtain ⟨a,H,Z⟩ := Finset.mem_biUnion.mp m
    have E : z ∈ f a H := by simpa only [g,dif_pos H] using Z
    exact L _ _ _ E
  intro F f' P A a m
  exact M a m _ _ P (fun z Z => A (Finset.mem_biUnion.mpr ⟨a,m,by simpa only [g,dif_pos m] using Z⟩))

/-- The marked subrow at a cofinal root is handled by the repair
packets for smaller roofs, not by a uniqueness hypothesis on origins. -/
theorem marked_fix_from_smaller_plans (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (R : SourceRow (o) d u t δ)
    (Earlier : SourceRowsBefore (o) d u t δ)
    (K : u ⋖ k) (T : l ≤ t) (Rl : Reach u l)
    (Smaller : ∀ z < c, RepairPlans (o) d u k l z t δ) :
    MarkedFixAt (o) d u u k l c t δ := by
  classical
  intro n i x y e h C yl s ReachY By V Md Marks Agree Root
  have du := M.choose_spec.1
  have Same := source_agrees_through_next K e Marks Agree
  obtain ⟨a,ha,ua,ak⟩ := Root
  have Eq := Same _ ha.le ak
  have x0 := (Nat.zero_le a).eq_or_lt.elim
    (fun t => (congrArg x t).le.trans ak) (fun t => (e.shape.left _ _ t ha.le).le.trans ak)
  have Xn := lt_of_not_ge fun t => h.not_ge ((Same _ le_rfl t).symm.le.trans t)
  intro F LF
  have kl := h.le.trans yl
  obtain ⟨P⟩ := Smaller _ C F (fun _ m => (LF _ m).le.trans yl)
  let S := P.guard ∪ P.test.filter (NeedsPin d u)
  have Mark (z) (Z : z ∈ S) : Marked (Response n x y E E) (y n) z z := by
    rcases Finset.mem_union.mp Z with m|m
    · obtain ⟨C,M'⟩ := P.guard_sound _ m
      rcases C.le.eq_or_lt with rfl|L
      · exact Marks.here
      exact control_marked hreg C (Earlier L M' C.reach) e V s By ReachY Md Marks
    rcases (Finset.mem_filter.mp m).2 with P|⟨rfl,_⟩
    · exact Marks.prior _ P
    exact Marks.here
  obtain ⟨J,JL,JT⟩ := simultaneous_mark_support S Mark
  obtain ⟨r,B0,nz,rd,LFd,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s
    (du.le.trans (reach_le ReachY)) By P.test
  obtain ⟨D,DL,DT⟩ := Md
  obtain ⟨U₁,UL,UT⟩ := Marks.here
  let C' := {o,r,d,u,k,y a,y i} ∪ P.test
  let G := C' ∪ (A ∪ (D ∪ (J ∪ U₁)))
  have sub : C' ⊆ G := Finset.subset_union_left
  have PC : P.test ⊆ C' := Finset.subset_union_right
  have PG := PC.trans sub
  have pL (z) (m : z ∈ P.test) : z < y n :=
    (P.test_range _ m).elim (LF _) (fun t => t.trans_lt h)
  have LL (z) (m : z ∈ C') : z < y n := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _ |>.trans_lt (du.trans (K.lt.trans h)),rd.trans (du.trans (K.lt.trans h)),
      du.trans (K.lt.trans h),K.lt.trans h,h,e.shape.right _ _ ha le_rfl,e.shape.right _ _ s le_rfl,pL _ m]
  obtain ⟨f,Q⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union] at m
    rcases m with m|m|m|m|m
    exacts [LL _ m,AL _ m,DL _ m,JL _ m,UL _ m])
  have fr := AT _ _ Q (fun _ m => by simp [G,m])
  have fd := DT _ _ Q (fun _ m => by simp [G,m])
  have fu := UT _ _ Q (fun _ m => by simp [G,m])
  have Cfor (z) (m : z ∈ S) := JT _ _ Q (fun _ m => by simp [G,m]) _ m
  have UC : u ∈ C' := by simp [C']
  have aC : y a ∈ C' := by simp [C']
  have fA := (Q.pin _ ha.le (sub aC)).trans Eq
  have fixu : f u = u := by
    rcases (ua.trans_eq Eq).eq_or_lt with H|H
    · exact (congrArg f H).trans (fA.trans H.symm)
    have L := (Q.mono _ (sub UC) _ (sub aC) H).trans_eq fA
    exact fu.antisymm' (K.le_of_lt (L.trans_le (Eq.symm ▸ ak)))
  let Pos : PosCopy (x n) (x 0) C' f := ⟨fun _ m _ p => Q.mono _ (sub m) _ (sub p),
    fun _ m => Q.fix _ (sub m),fun _ m => Q.bound _ (sub m),
    fun _ _ _ e m => Q.keep _ _ _ e (fun _ r => ⟨sub (m _ r).1,sub (m _ r).2⟩)⟩
  have dC : d ∈ C' := by simp [C']
  have EC (z) (m : z ∈ C') (zd : z < d) : z ≤ r := by
    simp only [C',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ zd).elim,(du.not_gt zd).elim,((du.trans K.lt).not_gt zd).elim,
      ((du.le.trans ua).trans_eq Eq).not_gt zd |>.elim, (du.le.trans (reach_le ReachY)).not_gt zd |>.elim,
      LFd _ m zd]
  have N := normalize_before_later_origin hreg U du Earlier M Pos (by simp [C']) dC Rl T
    (fun _ m => (LL _ m).le.trans yl) (fun _ m => (Pos.bound _ m).le.trans ((e.shape.le _ le_rfl).trans yl))
    B0 nz rd (by simp [C']) EC fr UC le_rfl fd
    ((Pos.mono _ dC _ UC du).trans_eq fixu) fixu.ge
  let g := restoreThrough d f
  have gd : g d = d := if_pos le_rfl
  have same (a) (m : d < a) : g a = f a := if_neg m.not_ge
  have gu : g u = u := (same _ du).trans fixu
  have imgBounds (z) (m : z ∈ P.test) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [(pL _ m).le.trans yl,(Pos.bound _ (PC m)).le.trans ((e.shape.le _ le_rfl).trans yl)]
  have Mk (z) (m : z ∈ P.guard) : z ≤ g z :=
    (Cfor _ (Finset.mem_union_left _ m)).trans_eq (same _ (P.guard_sound _ m).2.choose_spec.1).symm
  have OM : OriginMoves d u P.test g := by
    intro z m Pin
    rcases Pin with Anc|⟨rfl,_⟩
    · have Gz := Cfor _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,Or.inl Anc⟩))
      have R : Reach (g z) (g u) := N.keep _ _ _ Anc.reach (fun _ _ => ⟨PC m,UC⟩)
      exact ⟨Gz.trans_eq (same _ Anc.low).symm,fun h => Anc.trim hreg h (gu ▸ R)⟩
    exact ⟨gu.ge,fun h => (h.ne gu.symm).elim⟩
  have RI : RowsAtImages (o) d u t δ P.test g := by
    intro z m Pin
    rcases Pin with Anc|⟨rfl,_⟩
    · have H := (N.mono _ (PC m) _ UC Anc.lt).trans_eq gu
      have Ru : Reach (g z) (g u) := N.keep _ _ _ Anc.reach (fun _ _ => ⟨PC m,UC⟩)
      have R' : Reach (g z) u := gu ▸ Ru
      have dm := Anc.low.trans_le (OM _ m (.inl Anc)).1
      exact Earlier H ((ChainActive.before hreg (.inr M) R' dm.le).resolve_left dm.ne') R'
    exact gu.symm ▸ R
  let g' := restoreThrough k g
  have kC : k ∈ C' := by simp [C']
  have gk : k ≤ g k := le_of_not_gt (K.2 (gu.ge.trans_lt (N.mono _ UC _ kC K.lt)))
  refine ⟨g',⟨fun _ m _ r => restore_order N.mono kC gk _ (PC (P.contains m)) _ (PC (P.contains r)),?_,?_,?_,?_⟩,
    fun _ _ a => if_pos a⟩
  · exact fun z m a => if_pos (a.le.trans x0)
  · intro a r m
    rcases le_or_gt (y a) k with h|h
    · exact (show g' (y a) = y a from if_pos h).trans (Same _ r ((e.shape.le _ r).trans h)).symm
    exact (show g' (y a) = g (y a) from if_neg h.not_ge).trans
      ((same _ (du.trans (K.lt.trans h))).trans (Q.pin _ r (PG (P.contains m))))
  · intro z m
    rcases le_or_gt z k with h|h
    · exact (show g' z = z from if_pos h).trans_lt (h.trans_lt Xn)
    exact (show g' z = g z from if_neg h.not_ge).trans_lt (N.bound _ (PC (P.contains m)))
  · intro n x' y' e' O
    exact P.preserve (N.restrict PC) imgBounds gd Mk OM RI e'
      (fun _ m => ⟨(O _ m).1,(O _ m).2⟩) (LF _ (O _ le_rfl).2)

#print axioms marked_fix_from_smaller_plans
end LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
