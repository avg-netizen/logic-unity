import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleLongKeep
import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleInput
import LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleSpine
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

theorem long_keep_terminal_only
    (R : Reach u k) (UA : u < a) (H : u ⋖ h) (HA : h < a) (K : a ⋖ k)
    (e : E n x y) (On : On F n x y) (KY : k < y n)
    (Below : ∀ z ∈ F, z < a → z < u)
    (FA : f a = u) (FK : f k = h)
    (Id : ∀ z, z ≠ a → z ≠ k → f z = z)
    (None : ∀ i < n, x i ≠ a ∧ x i ≠ k ∧ y i ≠ a ∧ y i ≠ k) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have FY : f (y n) = y n := Id _ (K.lt.trans KY).ne' KY.ne'
  have YEq (i) (L : i ≤ n) : y i = f (y i) := by
    rcases L.eq_or_lt with rfl|l
    · exact FY.symm
    exact (Id _ (None _ l).2.2.1 (None _ l).2.2.2).symm
  by_cases X : x n = a ∨ x n = k
  · have Len (i) (L : i < n) : x i < u := by
      apply Below _ (On _ L.le).1
      rcases X with E|E
      · exact (e.shape.left _ _ L le_rfl).trans_eq E
      exact (K.le_of_lt ((e.shape.left _ _ L le_rfl).trans_eq E)).lt_of_ne (None _ L).1
    have Fxl : u ≤ f (x n) := X.elim (fun E => ((congrArg f E).trans FA).ge)
      (fun E => H.le.trans_eq ((congrArg f E).trans FK).symm)
    have Fxu : f (x n) ≤ x n := X.elim
      (fun E => ((congrArg f E).trans FA).le.trans (UA.le.trans_eq E.symm))
      (fun E => ((congrArg f E).trans FK).le.trans ((HA.le.trans K.le).trans_eq E.symm))
    have Xk : x n ≤ k := X.elim (fun E => E.le.trans K.le) Eq.le
    rcases Nat.eq_zero_or_pos n with rfl|N
    · have R' : Reach (x 0) (y 0) := e.congr (fun _ L => (Nat.eq_zero_of_le_zero L) ▸ rfl)
        (fun _ L => (Nat.eq_zero_of_le_zero L) ▸ rfl)
      have F' : Reach (f (x 0)) (y 0) := by
        rcases X with E|E
        · exact ((congrArg f E).trans FA).symm ▸
            reach_trans (R.lower UA.le K.le) (E ▸ R')
        exact (no_step_of_reach R' (E.trans_lt KY) ⟨_,E.symm ▸ K⟩).elim
      exact F'.congr (fun _ L => (Nat.eq_zero_of_le_zero L) ▸ rfl)
        (fun _ L => (Nat.eq_zero_of_le_zero L) ▸ FY.symm)
    have W := lower_left_terminal_in_reach_interval e R Fxl Fxu Xk Len
      (Xk.trans_lt KY) N
    refine W.congr ?_ ?_
    · intro i L
      rcases L.eq_or_lt with rfl|L
      · exact Function.update_self ..
      rw [Function.update_of_ne L.ne]
      exact (Id _ (None _ L).1 (None _ L).2.1).symm
    · intro i L
      rw [Function.update_eq_self]
      exact YEq _ L
  push Not at X
  exact e.congr (fun i L => L.eq_or_lt.elim (fun E => E.symm ▸ (Id _ X.1 X.2).symm)
    (fun L => (Id _ (None _ L).1 (None _ L).2.1).symm)) YEq

include hreg in
/-- The short hinge extends throughout the shared reach horizon,
except for genuine outward rows. No restriction is made on width
or on the number of incoming origins. -/
theorem flexible_spine_copy_without_outward_rows
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (K : a ⋖ k) (KL : k ≤ l) (T : l ≤ t)
    (Top : IsGreatest {z | Reach a z} l)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (B : ∀ z ∈ F, z ≤ l)
    (NoOut : ∀ n x y i, E n x y → On F n x y → i < n → k < y n →
      (x i = a ∨ x i = k) → x i = y i) :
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
  obtain ⟨u,Uv,ua,Ru,NC,Inherit⟩ := compatible_child_cofinal hreg U AT M Q _ AA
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
  by_cases Hinge : ∃ i < n, y i = a ∨ y i = k
  · obtain ⟨i,ip,Yi⟩ := Hinge
    exact long_keep_with_proper_hinge hreg U M Mu ⟨ua.le,Ru,Inherit⟩ H HA
      (fun z P => P.elim (Inherit z) (fun H => (NC H.2).elim))
      K Na KL T Ul Earlier Ac Rows e ((B _ (On _ le_rfl).2).trans_lt (T.trans_lt U.base.bound))
      ip Yi L (B _ (On _ le_rfl).2) On Ord FA FK Id
      (fun i L' X => NoOut _ _ _ _ e On L' L X)
  have None (i) (L' : i < n) : x i ≠ a ∧ x i ≠ k ∧ y i ≠ a ∧ y i ≠ k := by
    have A : y i ≠ a := fun E => Hinge ⟨i,L',.inl E⟩
    have B : y i ≠ k := fun E => Hinge ⟨i,L',.inr E⟩
    exact ⟨fun E => A ((NoOut _ _ _ _ e On L' L (.inl E)).symm.trans E),
      fun E => B ((NoOut _ _ _ _ e On L' L (.inr E)).symm.trans E),A,B⟩
  exact long_keep_terminal_only Uk ua H HA K e On L Before FA FK Id None

#print axioms long_keep_terminal_only
#print axioms flexible_spine_copy_without_outward_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleSpine
