import LogicUnity.CrossRepo.JointPinsClosureReflectInterval
import LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
import LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
import LogicUnity.CrossRepo.JointPinsClosureCrossing
import LogicUnity.CrossRepo.JointPinsClosureLayerCases
import LogicUnity.CrossRepo.JointPinsClosureRootExterior

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitCapObstruction
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitEarlyGeometry
open DotJointPinsReachLimitHeight DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitNormalizeStop DotJointPinsReachLimitGeometryOriginCap
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d q t δ p j v l k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem prefix_level_trans_finite (P : PrefixLevel a l) (F : FiniteLayer l v) : PrefixLevel a v := by
  obtain ⟨m,L⟩ := F
  induction m generalizing v with
  | zero => exact (iterSucc_zero.mp L) ▸ P
  | succ m ih =>
    obtain ⟨w,H,K⟩ := L
    exact (ih H).next K

include hreg in
theorem actual_move_crosses_each_own_cap
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (B : j ≤ t)
    (H : ActualMove (o) d p j t δ n i x y)
    (F : FiniteLayer v (x i)) (Cap : ActualCap (o) d p v j t δ l) :
    l < y i := by
  apply lt_of_not_ge
  intro Y
  rcases Cap.geometry with ⟨_,Top,Row⟩|⟨a,b,_,Ma,Rb,Nb,G⟩
  · have VY := F.le.trans (H.move.le)
    rcases Row H.row H.bound H.index VY H.inside ((show Reach v l from Top.1).lower VY Y) H.baseMarked with
      ⟨Mark,_⟩|Esc
    · exact H.move.ne (marked_finite H.row Mark.here H.index.le F)
    obtain ⟨u,Uv,P,Q⟩ := Esc.unmarked
    exact H.noEscape ⟨Esc.step,Esc.active,u,Uv.trans (F.le.trans H.left.le),P,Q⟩
  exact H.move.ne ((G.row.ordinary hreg Nb (Ma.low.trans_lt G.parent.lt)).quiet hreg U J
    (Ma.low.trans_lt G.parent.lt) Nb G.top (Cap.room.trans_le B) H.row H.bound H.index
    ((reach_le Rb).trans F.le) Y (Cap.room.trans_le H.roof))

include hreg in
theorem actual_move_cannot_cross_prefix_below_d
    (U : QuietObstruction q d t δ) (H : ActualMove (o) d p j t δ n i x y)
    (DP : d ≤ p) (DA : a < d) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  rintro ⟨F,FL,Pin⟩
  let G := {l,y i} ∪ F
  have roof := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f,R,Pos,_⟩ := U.local_respond H.row H.bound H.index
    ((DP.trans H.parent).trans H.move.le) H.inside H.baseMarked G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl)|m
      exacts [LY.trans roof,roof,(FL _ m).trans_lt (LY.trans roof)])
  have LL := Pin _ Finset.subset_union_right _ _ _ Pos (fun _ m z => Pos.fix _ m (z.trans_lt DA))
  exact LX.not_gt (LL.trans_lt
    ((Pos.mono _ (by simp [G]) _ (by simp [G]) LY).trans_eq (R.pin _ H.index.le (by simp [G]))))

include hreg in
/-- On a crossing row the normalized test copy fixes even d,
not only the strict prefix below it. A raised image of d
has a source row: the stop puts it at or below the parent,
and reach to j excludes a step. -/
theorem actual_move_cannot_cross_prefix_through_d
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y)
    (DA : a ≤ d) (LX : x i ≤ l) (LY : l < y i) :
    ¬PrefixLevel a l := by
  classical
  rintro ⟨F,FL,Pin⟩
  obtain ⟨T,TL,TT⟩ := geometry_stops_at_every_earlier_output hreg U A D B Earlier Rows
    H.parent H.left H.roof H.openRoof
  let F₀ := {o,d,l} ∪ F
  let G := F₀ ∪ ({y i} ∪ T)
  have DL := D.low.trans (H.parent.trans LX)
  have LT := LY.le.trans H.inside
  have Roof := H.row.shape.right _ _ H.index le_rfl
  have F₀L (z) (m : z ∈ F₀) : z ≤ l := by
    simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,DL,le_rfl,FL _ m]
  obtain ⟨f,R,Pos,Fd⟩ := U.local_respond H.row H.bound H.index
    (DL.trans LY.le) H.inside H.baseMarked G (by
      intro z m
      simp only [G,Finset.mem_union,Finset.mem_singleton] at m
      rcases m with m|rfl|m
      exacts [(F₀L _ m).trans_lt (LY.trans Roof),Roof,TL _ m])
  have JG : F₀ ⊆ G := Finset.subset_union_left
  have d0 : d ∈ F₀ := by simp [F₀]
  have o0 : o ∈ F₀ := by simp [F₀]
  have l0 : l ∈ F₀ := by simp [F₀]
  have yG : y i ∈ G := by simp [G]
  have FX := R.pin _ H.index.le yG
  have SmallL := (Pos.mono _ (JG l0) _ yG LY).trans_eq FX
  have Bounds (z) (m : z ∈ F₀) : f z ≤ l := by
    rcases (F₀L _ m).eq_or_lt with E|E
    · exact E.symm ▸ SmallL.le.trans LX
    exact ((Pos.mono _ (JG m) _ (JG l0) E).trans SmallL).le.trans LX
  have ReachD := (U.limit.reach hreg U.lt.le).2
  have Rf : Reach (f d) (x i) := FX ▸ Pos.keep _ _ _ (ReachD.lower (DL.trans LY.le) H.inside)
    (fun _ _ => ⟨JG d0,yG⟩)
  have Fp := TT (fun _ m => by simp [G,m]) Pos Rf
  have Rp := Rf.lower Fp H.parent
  have FJ := Fp.trans_lt A.lt
  have Rj := reach_trans Rp A.reach
  have Normal : PosCopy (x n) d F₀ (restoreThrough d f) := by
    rcases Fd.eq_or_lt with E|E
    · have Q := Pos.restrict JG
      have Eq (z) (m : z ∈ F₀) : f z = restoreThrough d f z := by
        rcases lt_trichotomy z d with LO|rfl|HI
        · exact (Q.fix _ m LO).trans (if_pos LO.le).symm
        · exact E.symm.trans (if_pos le_rfl).symm
        exact (if_neg HI.not_ge).symm
      refine ⟨fun z m w W H => (Eq _ m).symm.trans_lt ((Q.mono _ m _ W H).trans_eq (Eq _ W)),
        fun _ _ H => if_pos H.le,fun z m => (Eq z m).symm.trans_lt (Q.bound _ m),?_⟩
      intro n x y e On
      exact (Q.keep _ _ _ e On).congr (fun i I => Eq _ (On _ I).1) (fun i I => Eq _ (On _ I).2)
    have M := (ChainActive.before hreg D Rp E.le).resolve_left E.ne'
    exact normalize_stop_base hreg U (ReachD.lower DL LT) LT (Pos.restrict JG)
      o0 d0 F₀L Bounds M (Rows _ FJ (no_step_of_reach Rj FJ) M)
  have LL := Pin _ Finset.subset_union_right _ _ _ Normal
    (fun _ m z => if_pos (z.trans DA))
  have Dl : d < l := D.low.trans_lt (H.parent_strict.trans_le LX)
  have Ll' : l ≤ f l := LL.trans_eq (if_neg Dl.not_ge : restoreThrough d f l = f l)
  exact LX.not_gt (Ll'.trans_lt SmallL)

include hreg in
theorem cap_of_actual_move_has_least_prefix_parameter
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (B : j ≤ t)
    (A : ReachParent p j) (D : ChainActive (o) d p)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y)
    (PV : p < v) (F : FiniteLayer v (x i)) (Cap : ActualCap (o) d p v j t δ l)
    (K : l ⋖ k) :
    l < y i ∧ ∃ c, d < c ∧ c ≤ v ∧ PrefixLevel c l ∧
      (∀ a < c, Age a l k) := by
  classical
  have LY := actual_move_crosses_each_own_cap hreg U J B H F Cap
  have Can (a) (DA : a ≤ d) : ¬PrefixLevel a l := by
    intro L
    rcases le_or_gt (x i) l with X|X
    · exact actual_move_cannot_cross_prefix_through_d hreg U A D B Earlier Rows H DA X LY L
    have P := prefix_level_trans_finite L (F.suffix Cap.long X.le)
    exact actual_move_cannot_cross_prefix_through_d hreg U A D B Earlier Rows H DA le_rfl H.move P
  have PL : PrefixLevel v l := by
    rcases Cap.geometry with ⟨Mv,Top,Row⟩|⟨a,b,PA,Ma,Rb,Nb,G⟩
    · exact max_level hreg ((botElem_le hreg _).trans_lt Mv.choose_spec.1) Top
    obtain ⟨T,TL,TT⟩ := max_level hreg ((botElem_le hreg _).trans_lt (Ma.low.trans_lt G.parent.lt)) G.top
    exact ⟨T,TL,fun A I s q f Z W => TT A I s q f Z (fun z m h => W _ m (h.trans (reach_le Rb)))⟩
  obtain ⟨c,C,Min⟩ := (@wellFounded_lt Ω _ _).has_min {w | PrefixLevel w l} ⟨v,PL⟩
  have CV := le_of_not_gt (Min _ PL)
  refine ⟨LY,c,lt_of_not_ge (fun E => Can _ E C),CV,C,?_⟩
  intro a A
  exact of_not_not (fun No => Min _ ((prefix_level_iff (A.trans_le (CV.trans Cap.long)) K).mpr No) A)

/-- At the successor of a crossed cap, the last reach source
m is strictly below the owner of the cap. The least prefix
parameter cannot be the owner: its strictly earlier Ages
would otherwise make the owner reach the successor. -/
structure CapSeam (d p v l k : Ω) : Prop where
  seam : ∃ m u c, p ≤ m ∧ ReachParent m k ∧ m ≤ c ∧ d < c ∧ c < u ∧ u ≤ v ∧
    IsGreatest {z | Reach u z} l ∧ PrefixLevel c l ∧ (∀ a < c, Age a l k) ∧
    (m < c → ¬Reach c l)

include hreg in
theorem actual_move_cap_has_parameter_seam
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (B : j ≤ t)
    (A : ReachParent p j) (D : ChainActive (o) d p)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y)
    (PV : p < v) (F : FiniteLayer v (x i)) (Cap : ActualCap (o) d p v j t δ l)
    (K : l ⋖ k) : l < y i ∧ CapSeam d p v l k := by
  classical
  obtain ⟨LY,c,DC,CV,Lev,AgeBelow⟩ := cap_of_actual_move_has_least_prefix_parameter
    hreg U J B A D Earlier Rows H PV F Cap K
  obtain ⟨u,Uv,DU,Top⟩ : ∃ u, u ≤ v ∧ d < u ∧ IsGreatest {z | Reach u z} l := by
    rcases Cap.geometry with ⟨M,R,_⟩|⟨a,b,_,Ma,Rb,_,G⟩
    · exact ⟨v,le_rfl,M.choose_spec.1,R⟩
    exact ⟨b,reach_le Rb,Ma.low.trans_lt G.parent.lt,G.top⟩
  have PL := max_level hreg ((botElem_le hreg _).trans_lt DU) Top
  have CU : c ≤ u := le_of_not_gt fun X => ((prefix_level_iff (X.trans_le (CV.trans Cap.long)) K).mp PL)
    (AgeBelow _ X)
  have KP := le_of_not_gt (K.2 LY)
  have PK := PV.trans (Cap.long.trans_lt K.lt)
  obtain ⟨m,PM,MK⟩ := reach_parent_of_gap hreg (H.reach.lower PK.le KP) PK
    (fun Q => Q.no_step ⟨l,K⟩)
  have ML := K.le_of_lt MK.lt
  have MC : m ≤ c := le_of_not_gt fun CM => ((prefix_level_iff (CM.trans_le ML) K).mp Lev)
    (age_part hreg (MK.reach.param CM) ML K.le le_rfl)
  have Extend (R : Reach c l) : Reach c k := by
    apply reach_of_ages hreg ((botElem_le hreg _).trans_lt DC) (CV.trans (Cap.long.trans K.le))
    intro a L
    exact E.comp (R.param L) (AgeBelow _ L)
  have Uc : c < u := CU.lt_of_ne fun Eq => K.lt.not_ge (Top.2 (Eq ▸ Extend (Eq.symm ▸ Top.1)))
  exact ⟨LY,⟨m,u,c,PM,MK,MC,DC,Uc,Uv,Top,Lev,AgeBelow,
    fun MC R => MK.gap _ MC (CV.trans_lt (Cap.long.trans_lt K.lt)) (Extend R)⟩⟩

#print axioms actual_move_crosses_each_own_cap
#print axioms actual_move_cannot_cross_prefix_through_d
#print axioms cap_of_actual_move_has_least_prefix_parameter
#print axioms actual_move_cap_has_parameter_seam
end LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
