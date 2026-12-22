import LogicUnity.CrossRepo.DotJointPinsReachLimitTerminalSubstitution
import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleLongKeep
import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleInput
import LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSpineLast
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitFlexibleInput
open DotJointPinsReachLimitFlexiblePairKeep DotJointPinsReachLimitFlexibleLongKeep DotJointPinsReachLimitFlexiblePrefix
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a c k u h l : Ω} {n : ℕ} {x y : ℕ → Ω}
variable {F : Finset Ω} {f : Ω → Ω}

open DotJointPinsReachLimitFlexibleSpine DotJointPinsReachLimitTerminalSubstitution
open DotJointPinsReachLimitFlexibleOutput
open DotJointPinsReachLimitPivot

include hreg in
/-- The short hinge extends throughout the shared reach horizon,
allowing arbitrary-width outward rows whose primary hinge is the
last proper input and the outgoing output is terminal. The Age
alternative also forces terminality. The successor itself may not move outward. -/
theorem flexible_spine_copy_with_last_outward_input
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Cof : ∀ z < a, ∃ u, z < u ∧ PinnedFrom d u a)
    (K : a ⋖ k) (KL : k ≤ l) (T : l ≤ t)
    (Top : IsGreatest {z | Reach a z} l)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (B : ∀ z ∈ F, z ≤ l)
    (AtLast : ∀ n x y i, E n x y → On F n x y → i + 1 = n →
      x i = a → x i < y i → k < y n → (y i ⋖ y n ∨ Age a k (x n)))
    (NoOut : ∀ n x y i, E n x y → On F n x y → i < n → k < y n →
      (x i = a ∧ i + 1 < n ∨ x i = k) → x i = y i) :
    ∃ u h s f, u < a ∧ Reach u a ∧ u ⋖ h ∧ h < a ∧ f a = u ∧ f k = h ∧
      (∀ z < a, f z = z) ∧ (∀ z, k < z → f z = z) ∧ PosCopy s a F f := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have da := M.choose_spec.1
  have AT := K.le.trans (KL.trans T)
  have Room (b) (D : d < b) (BA : b ≤ a) (z) (R : Reach b z) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D).le (BA.trans AT)) R)
  obtain ⟨cut,dc,ca,Tail⟩ := final_top_class hreg Top Room da
  let F₀ := F.filter (· ≤ k)
  obtain ⟨G,_,_,Catalog⟩ := finite_ancestor_packet F₀ d a
  let Anc := G.filter (fun b => PinnedFrom d b a)
  let A := insert cut (Anc ∪ F.filter (· < a))
  have AN := Finset.insert_nonempty cut (Anc ∪ F.filter (· < a))
  have AA : A.max' AN < a := (Finset.mem_insert.mp (A.max'_mem AN)).elim
    (fun E => E.trans_lt ca) (fun m => (Finset.mem_union.mp m).elim
      (fun m => (Finset.mem_filter.mp m).2.lt) (fun m => (Finset.mem_filter.mp m).2))
  obtain ⟨u,Uv,Pin⟩ := Cof _ AA
  have ua := Pin.lt
  have Ru := Pin.reach
  have C := Compatible.origin hreg Pin
  have cu := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt Uv
  have du := dc.trans_lt cu
  have Mu := (ChainActive.before hreg (.inr M) Ru du.le).resolve_left du.ne'
  have Ul : Reach u l := (Tail _ cu Ru).1
  have Uk := Ul.lower (ua.le.trans K.le) KL
  obtain ⟨h,H⟩ := exists_covBy_of_noMaxOrder u
  have HA := (le_of_not_gt (H.2 ua)).lt_of_ne (fun E => Q.no_step ⟨_,E ▸ H⟩)
  have Na := Q.no_step
  let f := Function.update (Function.update id a u) k h
  have FA : f a = u := (Function.update_of_ne K.lt.ne _ _).trans (Function.update_self ..)
  have FK : f k = h := Function.update_self ..
  have Id (z) (A : z ≠ a) (K : z ≠ k) : f z = z :=
    (Function.update_of_ne K _ _).trans (Function.update_of_ne A _ _)
  have Before (z) (m : z ∈ F) (L : z < a) : z < u :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨m,L⟩)))).trans_lt Uv
  have Lower (z) : f z ≤ z := by
    by_cases E : z = a
    · subst z; exact FA.le.trans ua.le
    by_cases E' : z = k
    · subst z; exact FK.le.trans (HA.le.trans K.le)
    exact (Id _ E E').le
  have Ord : OrderOn F f := by
    intro x m y n L
    rcases lt_trichotomy y k with Hk|Ey|Hk
    · rcases (K.le_of_lt Hk).eq_or_lt with Ey|Ya
      · subst y
        exact (Id _ L.ne (L.trans K.lt).ne).trans_lt ((Before _ m L).trans_eq FA.symm)
      exact (Id _ (L.trans Ya).ne (L.trans Hk).ne).trans_lt
        (L.trans_eq (Id _ Ya.ne Hk.ne).symm)
    · subst y
      rcases (K.le_of_lt L).eq_or_lt with Ex|Xa
      · subst x; exact FA.trans_lt (H.lt.trans_eq FK.symm)
      exact (Id _ Xa.ne L.ne).trans_lt (((Before _ m Xa).trans H.lt).trans_eq FK.symm)
    exact (Lower _).trans_lt (L.trans_eq (Id _ (K.lt.trans Hk).ne' Hk.ne').symm)
  have Short : PosCopy a a F₀ f := by
    apply flexible_pair_keep hreg U M Mu (K.lt.trans_le (KL.trans T)) K Na ua
      (no_step_of_reach Ru ua) H (fun _ m => (Finset.mem_filter.mp m).2)
      (fun _ m L => Before _ (Finset.mem_filter.mp m).1 L)
      (fun _ L => Id _ L.ne (L.trans K.lt).ne) FA FK
    intro n x y i e On s YA YK
    rcases row_at_input_successor_cases hreg U M (K.lt.trans_le (KL.trans T)) Earlier Ac Rows K Na e s YA YK
      with Ex|Ex|Eq
    · exact .inl Ex
    · obtain ⟨b,P,Least,Ex⟩ := Ex
      have bG := Catalog _ _ _ e On _ Least
      have bU := (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨bG,P⟩)))).trans_lt Uv
      exact .inr (.inl ⟨b,bU,Ex,P.pin.choose_spec.pull Ru bU H⟩)
    exact .inr (.inr Eq)
  obtain ⟨s,Ss⟩ := exists_covBy_of_noMaxOrder l
  refine ⟨u,h,s,f,ua,Ru,H,HA,FA,FK,fun _ L => Id _ L.ne (L.trans K.lt).ne,
    fun _ L => Id _ (K.lt.trans L).ne' L.ne',⟨Ord,fun _ _ L => Id _ L.ne (L.trans K.lt).ne,
      fun _ m => (Lower _).trans_lt ((B _ m).trans_lt Ss.lt),?_⟩⟩
  intro n x y e On
  rcases le_or_gt (y n) k with L|L
  · exact Short.keep _ _ _ e (fun i z => by
      have Y := z.eq_or_lt.elim (fun E => (congrArg y E).le) (fun H => (e.shape.right _ _ H le_rfl).le)
      exact ⟨Finset.mem_filter.mpr ⟨(On _ z).1,(e.shape.le _ z).trans (Y.trans L)⟩,
        Finset.mem_filter.mpr ⟨(On _ z).2,Y.trans L⟩⟩)
  have V := (B _ (On _ le_rfl).2).trans_lt (T.trans_lt U.base.bound)
  have Output (j) (J : j < n) (Y : y j = a ∨ y j = k) : x j = y j := by
    rcases Y with A|K'
    · exact long_row_agrees_through_input_output hreg U M (K.le.trans (KL.trans T))
        Earlier Ac Na Rows K L e V J A _ J.le ((e.shape.le _ J.le).trans_eq A)
    exact row_agrees_through_safe_successor_output hreg U M (KL.trans T)
      Earlier Ac Na Rows K e V J K' _ J.le ((e.shape.le _ J.le).trans_eq K')
  by_cases Out : ∃ i < n, x i = a ∧ x i < y i
  · obtain ⟨i,I,X,Y⟩ := Out
    have Last : i + 1 = n := le_antisymm (Nat.succ_le_of_lt I)
      (le_of_not_gt fun H => Y.ne (NoOut _ _ _ _ e On I L (.inl ⟨X,H⟩)))
    have QG (j) (J : j < i) : x j < u := Before _ (On _ (J.trans I).le).1
      ((e.shape.left _ _ J I.le).trans_eq X)
    have B' : k ≤ x n := le_of_not_gt (K.2 (X.symm.trans_lt (e.shape.left _ _ I le_rfl)))
    have P' : DirectPin u (x i) k := X.symm ▸ Pin.pin.choose_spec.pull (reach_refl _) Pin.lt K
    have A' : x i ⋖ k := X.symm ▸ K
    have Roof : u < f (x n) := FA.symm.trans_lt
      (Ord _ (X ▸ (On _ I.le).1) _ (On _ le_rfl).1 (X.symm.trans_lt (e.shape.left _ _ I le_rfl)))
    have Roof' := (Lower _).trans (e.shape.le _ le_rfl)
    have Z := (AtLast _ _ _ _ e On Last X Y L).elim
      (fun T => substitute_last_input_at_right_step e Last T A' P' QG Roof Roof')
      (fun A => substitute_last_input_in_age e Last A' P' QG (X.symm ▸ A) Roof Roof')
    refine Z.congr ?_ ?_
    · intro j J
      rcases J.eq_or_lt with rfl|J
      · exact Function.update_self ..
      rw [Function.update_of_ne J.ne]
      rcases (show j ≤ i by omega).eq_or_lt with rfl|J'
      · rw [Function.update_self]
        exact (congrArg f X |>.trans FA).symm
      rw [Function.update_of_ne J'.ne]
      have L' := (e.shape.left _ _ J' I.le).trans_eq X
      exact (Id _ L'.ne (L'.trans K.lt).ne).symm
    · intro j J
      have Y' : y j ≠ a ∧ y j ≠ k := by
        rcases J.eq_or_lt with rfl|J
        · exact ⟨(K.lt.trans L).ne',L.ne'⟩
        have P (H : y j = a ∨ y j = k) : False := by
          have Eq := Output _ J H
          rcases lt_trichotomy j i with J'|rfl|J'
          · have V := (e.shape.left _ _ J' I.le).trans_eq X
            exact V.not_ge ((H.elim (fun E => E.ge) (fun E => K.le.trans_eq E.symm)).trans Eq.ge)
          · exact Y.ne Eq
          · omega
        exact ⟨fun A => P (.inl A),fun B => P (.inr B)⟩
      exact (Id _ Y'.1 Y'.2).symm
  have No (i) (I : i < n) (Z : x i = a ∨ x i = k) : x i = y i := Z.elim
    (fun X => (e.shape.le _ I.le).eq_or_lt.resolve_right (fun Y => Out ⟨i,I,X,Y⟩))
    (fun X => NoOut _ _ _ _ e On I L (.inr X))
  by_cases Hinge : ∃ i < n, y i = a ∨ y i = k
  · obtain ⟨i,ip,Yi⟩ := Hinge
    exact long_keep_with_proper_hinge hreg U M Mu C H HA
      (fun z P => P.elim (fun Q => pinned_trans hreg Q Pin) (fun H => H.1.symm ▸ Pin))
      K Na KL T Ul Earlier Ac Rows e ((B _ (On _ le_rfl).2).trans_lt (T.trans_lt U.base.bound))
      ip Yi L (B _ (On _ le_rfl).2) On Ord FA FK Id
      No
  have None (i) (L' : i < n) : x i ≠ a ∧ x i ≠ k ∧ y i ≠ a ∧ y i ≠ k := by
    have A : y i ≠ a := fun E => Hinge ⟨i,L',.inl E⟩
    have B : y i ≠ k := fun E => Hinge ⟨i,L',.inr E⟩
    exact ⟨fun E => A ((No _ L' (.inl E)).symm.trans E),
      fun E => B ((No _ L' (.inr E)).symm.trans E),A,B⟩
  exact long_keep_terminal_only Uk ua H HA K e On L Before FA FK Id None

#print axioms flexible_spine_copy_with_last_outward_input
end LogicUnity.CrossRepo.DotJointPinsReachLimitSpineLast
