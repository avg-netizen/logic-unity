import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexiblePairKeep
import LogicUnity.CrossRepo.DotJointPinsReachLimitCommonInput
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
import LogicUnity.CrossRepo.DotJointPinsReachLimitSourceStamp

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleInput
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitCommonInput DotJointPinsReachLimitFlexiblePairKeep
open DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitMultiEscape DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ a c k : Ω} {F : Finset Ω}

include hreg in
theorem row_at_input_successor_cases
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (Na : ¬Step a)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (s : i < n) (YA : y i = a) (YK : y n = k) :
    RootException (o) d n x y i ∨
    (∃ b, PinnedFrom d b a ∧ LeastUnmarkedAncestor d a (n,x,y) b ∧ RootException d b n x y i) ∨
    ∀ r ≤ n, x r = y r := by
  classical
  have da := M.choose_spec.1
  have kt := le_of_not_gt (K.2 B)
  have DY : d ≤ y i := da.le.trans_eq YA.symm
  have YT : y i ≤ t := YA.le.trans B.le
  have R : Reach a (y i) := YA.symm ▸ reach_refl _
  have V := YK.trans_lt (kt.trans_lt U.base.bound)
  by_cases Md : Marked (Response n x y E E) (y n) d d
  · by_cases Data : ∃ b, PinnedFrom d b a ∧ ¬Marked (Response n x y E E) (y n) b b
    · obtain ⟨b,⟨Pin,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
        {b | PinnedFrom d b a ∧ ¬Marked (Response n x y E E) (y n) b b} Data
      have Mb := Pin.above hreg M
      have Prior (u) (L : u < b) (A : PinnedFrom d u b) : Marked (Response n x y E E) (y n) u u :=
        of_not_not (fun F => Min _ ⟨DotJointPinsReachLimitPivot.pinned_trans hreg A Pin,F⟩ L)
      obtain ⟨_,_,Ex⟩ := least_unmarked_exception hreg U Mb Pin.cofinal
        (Rows _ Pin.lt Pin.cofinal.no_step Mb) (fun _ H => Earlier _ (H.trans (Pin.lt.trans Ac)))
        e V s (reach_trans Pin.reach R) YT Md N (fun _ P => Prior _ P.lt P)
      exact .inr (.inl ⟨b,Pin,⟨.inr Pin,N,fun _ h H => H.elim (fun E => (Pin.lt.not_ge (E.symm.le.trans h.le)).elim) (fun P => of_not_not fun Z => Min _ ⟨P,Z⟩ h)⟩,Ex⟩)
    have Marks (b) (P : PinnedFrom d b a) : Marked (Response n x y E E) (y n) b b :=
      of_not_not fun N => Data ⟨b,P,N⟩
    have Agree : ∀ m ≤ n, x m < a → x m = y m := by
      by_cases Q : ReachCofinal a a
      · exact (all_origin_floor hreg Q U M (fun _ h A R => Rows _ h (no_step_of_reach R h) A)
          e V s R YT Md Marks).2
      obtain ⟨u,du,RP⟩ := reach_parent_of_gap hreg
        ((U.limit.reach hreg U.lt.le).2.lower da.le B.le) da Q
      obtain ⟨_,Ch⟩ := Earlier _ Ac Na _ (ChainActive.before hreg (.inr M) RP.reach du) RP
      obtain ⟨_,Z⟩ := (Ch.row e V s YA.ge YT R Md).resolve_right (by
        rintro ⟨_,_,b,_,P,N⟩
        exact N (Marks _ (YA ▸ P)))
      exact fun _ h L => Z _ h L.le
    have Xi : x i = a := (e.shape.le _ s.le).trans_eq YA |>.antisymm (le_of_not_gt fun L =>
      L.not_ge ((Agree _ s.le L).trans YA).ge)
    refine .inr (.inr (fun r Hr => ?_))
    rcases Hr.eq_or_lt with rfl|Hr
    · have Xn := Xi.symm.trans_lt (e.shape.left _ _ s le_rfl)
      exact (e.shape.le _ le_rfl).antisymm (YK.le.trans (le_of_not_gt (K.2 Xn)))
    have YR := K.le_of_lt ((e.shape.right _ _ Hr le_rfl).trans_eq YK)
    rcases ((e.shape.le _ Hr.le).trans YR).eq_or_lt with Q|Q
    · exact Q.trans ((Q.symm.le.trans (e.shape.le _ Hr.le)).antisymm YR)
    exact Agree _ Hr.le Q
  exact .inl (QuietObstruction.exceptional hreg U e V s DY YT Md)

include hreg in
/-- When the proper origins are cofinal input families, the two-point
input/successor cut admits one simultaneous lower positive copy at
every width, not a separate copy for each row. -/
theorem flexible_input_cut
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k)
    (Incoming : IncomingPin d a)
    (Cof : ∀ b, PinnedFrom d b a → LimitInputs b a)
    (L : ∀ z ∈ F, z ≤ k) :
    ∃ v w f, v < a ∧ ¬Step v ∧ v ⋖ w ∧ w < a ∧ f a = v ∧ f k = w ∧
      (∀ z < a, f z = z) ∧ PosCopy a a F f := by
  classical
  obtain ⟨b,P⟩ := Incoming
  have Na := (Cof _ P).limit.no_step
  obtain ⟨G,_,_,Catalog⟩ := finite_ancestor_packet F d a
  let O := insert b (G.filter (fun b => PinnedFrom d b a))
  have ON := Finset.insert_nonempty b (G.filter (fun b => PinnedFrom d b a))
  have Origins (z) (m : z ∈ O) : PinnedFrom d z a :=
    (Finset.mem_insert.mp m).elim (fun E => E.symm ▸ P) (fun m => (Finset.mem_filter.mp m).2)
  let T := O ∪ F.filter (· < a)
  have TN : T.Nonempty := ⟨b,Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  have TA : T.max' TN < a := (Finset.mem_union.mp (T.max'_mem TN)).elim
    (fun m => (Origins _ m).lt) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨v,w,TV,Va,Nv,W,All⟩ := simultaneous_limit_inputs hreg O ON
    (fun _ m => ⟨(Origins _ m).low,Cof _ (Origins _ m)⟩) TA
  have wa := (le_of_not_gt (W.2 Va)).lt_of_ne fun e => Na ⟨_,e ▸ W⟩
  have bV := All _ (Finset.mem_insert_self _ _)
  have MV := bV.active hreg (P.above hreg M)
  let f := Function.update (Function.update id a v) k w
  have FA : f a = v := (Function.update_of_ne K.lt.ne _ _).trans (Function.update_self ..)
  have FK : f k = w := Function.update_self ..
  have Fix (z) (h : z < a) : f z = z := (Function.update_of_ne (h.trans K.lt).ne _ _).trans
    (Function.update_of_ne h.ne _ _)
  have Below (z) (m : z ∈ F) (h : z < a) : z < v :=
    (T.le_max' _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,h⟩))).trans_lt TV
  refine ⟨v,w,f,Va,Nv,W,wa,FA,FK,Fix,
    flexible_pair_keep hreg U M MV B K Na Va Nv W L Below Fix FA FK ?_⟩
  intro n x y i e On s YA YK
  rcases row_at_input_successor_cases hreg U M B Earlier Ac Rows K Na e s YA YK with Ex|Ex|Ex
  · exact .inl Ex
  · obtain ⟨b,P,Least,Ex⟩ := Ex
    have bG := Catalog _ _ _ e On _ Least
    have Bv := All _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨bG,P⟩))
    exact .inr (.inl ⟨b,Bv.lt,Ex,Bv.pin.choose_spec.pull (reach_refl _) Bv.lt W⟩)
  exact .inr (.inr Ex)

#print axioms row_at_input_successor_cases
#print axioms flexible_input_cut
end LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleInput
