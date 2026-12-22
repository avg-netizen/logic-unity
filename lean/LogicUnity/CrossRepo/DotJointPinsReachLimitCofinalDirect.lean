import LogicUnity.CrossRepo.DotJointPinsReachLimitOuterMotion

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitMark DotJointPinsReachLimitPlan
open DotJointPinsReachLimitOuterMotion DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem cofinal_motions_supply_outgoing (I : o < j) (H : j < w) (K : w ⋖ k)
    (C : ∀ a < j, ∃ b, a < b ∧ b < j ∧ Motion b k j w) : DirectPin j w k := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.le,le_rfl]
  intro F LF
  let A := insert (o) (F.filter (· < j))
  have Ne := Finset.insert_nonempty (o) (F.filter (· < j))
  have L : A.max' Ne < j := (Finset.mem_insert.mp (A.max'_mem Ne)).elim
    (fun e => e.trans_lt I) (fun e => (Finset.mem_filter.mp e).2)
  obtain ⟨b,G,B,M⟩ := C _ L
  let F' := insert w F
  have S : F ⊆ F' := Finset.subset_insert _ _
  obtain ⟨f,P⟩ := M.2.respond F' (fun _ m => (Finset.mem_insert.mp m).elim
    (fun e => e.trans_lt K.lt) (LF _))
  refine ⟨f,fun _ m _ z => P.mono _ (S m) _ (S z),?_,?_,
    fun _ m => P.bound _ (S m),fun _ _ _ e m => P.keep _ _ _ e (fun _ t => ⟨S (m _ t).1,S (m _ t).2⟩)⟩
  · intro z m L
    exact P.fix _ (S m) ((A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,L⟩))).trans_lt G)
  · intro i u m
    interval_cases i
    · exact P.pin 1 (by decide) (Finset.mem_insert_self _ _)
    exact (lt_irrefl _ (LF _ m)).elim

theorem cofinal_origins_outgoing_at_first_mark (Act : AnyMotion (o) d j)
    (C : ∀ a < j, ∃ b, a < b ∧ PinnedFrom d b j)
    (Q : ReachCofinal j j) (U : QuietObstruction q d t δ)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    DirectPin j w k := by
  apply cofinal_motions_supply_outgoing hreg (lt_of_le_of_lt (botElem_le hreg _) Act.choose_spec.1) h K
  intro a L
  obtain ⟨b,G,Pin⟩ := C _ L
  exact ⟨b,G,Pin.lt,all_origin_rise hreg Pin Q Act U Earlier Rows e V s R B h W K Md Marks Y N⟩

#print axioms cofinal_motions_supply_outgoing
#print axioms cofinal_origins_outgoing_at_first_mark
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
