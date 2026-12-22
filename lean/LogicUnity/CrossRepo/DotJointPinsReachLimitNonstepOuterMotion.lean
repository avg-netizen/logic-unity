import LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepCompress
import LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepOuterMotion
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitRows DotJointPinsReachLimitMark
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
open DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitNonstepCompress
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitGeneralRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j v w k : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

theorem all_origin_rise_nonstep (Pin : PinnedFrom d b j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    Motion b k j w := by
  classical
  have B0 := Pin.lt
  refine ⟨h,unfold_E.mpr ⟨trip_shape B0 h.le K.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f,P,H,X,A,T⟩ := compress_from_nonstep_rows hreg U Pin Q Act Earlier Rows e V s R B h W Md M Y N L
  have O : OrderOn F (Function.update f w j) := by
    intro a m z n g
    have p := g.trans_le (L _ n)
    rw [Function.update_of_ne p.ne]
    rcases (L _ n).eq_or_lt with rfl|r
    · rw [Function.update_self]
      exact T _ m p
    rw [Function.update_of_ne r.ne]
    exact P.mono _ m _ n g
  refine ⟨Function.update f w j,O,?_,?_,?_,?_⟩
  · intro z m t
    exact (Function.update_of_ne (t.trans (B0.trans h)).ne _ _).trans (P.fix _ m t)
  · intro i r m
    interval_cases i
    · exact (Function.update_of_ne (B0.trans h).ne _ _).trans H
    · exact Function.update_self ..
    exact (lt_irrefl k (low _ m)).elim
  · intro z m
    change Function.update f w j z < k
    rcases (L _ m).eq_or_lt with rfl|g
    · rw [Function.update_self]
      exact h.trans K.lt
    rw [Function.update_of_ne g.ne]
    exact (T _ m g).trans (h.trans K.lt)
  intro n' x' y' E a
  have W : Reach (Function.update f w j w) (f w) := by
    rw [Function.update_self]
    exact R.lower X (A.trans (e.shape.le _ s.le))
  apply (top_iff O L a W).mp
  rw [Function.update_idem,Function.update_eq_self]
  exact P.keep _ _ _ E a

theorem greatest_origin_interior_mark (Pin : PinnedFrom d b j) (Max : ∀ a, PinnedFrom d a j → a ≤ b) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (Rows : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (W : w ≤ y i) (B : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (H : Motion b k j w) (K : k < y n) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  obtain ⟨A,L,X⟩ := M
  obtain ⟨D₀,QL,Z⟩ := Y
  let F := {b,j,w,k,y i} ∪ (A ∪ D₀)
  have c := e.shape.right _ _ s le_rfl
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [Pin.lt.trans (h.trans (W.trans_lt c)),h.trans (W.trans_lt c),
      W.trans_lt c,K,c,L _ m,QL _ m]
  intro G f P I
  have fB := X _ _ P (fun _ m => I (by simp [F,m]))
  have fW := Z _ _ P (fun _ m => I (by simp [F,m]))
  have P' : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have N := H.map P' (I (by simp [F])) (I (by simp [F])) (I (by simp [F])) (I (by simp [F]))
  have K' : k ∈ G := I (by simp [F])
  have YY : y i ∈ G := I (by simp [F])
  have WW : w ∈ G := I (by simp [F])
  have fK := (P.bound _ K').trans ((e.shape.le _ le_rfl).trans_lt V)
  have fY := (P.pin _ s.le YY).le.trans (e.shape.le _ s.le)
  have wY : f w ≤ y i := W.eq_or_lt.elim (fun z => (congrArg f z).le.trans fY)
    (fun z => (P.mono _ WW _ YY z).le.trans fY)
  have wT := wY.trans B
  have HM := QuietObstruction.anchored hreg U (Pin.low.le.trans fB) N fK wT
  have BM := motion_mark_anchor N fB
  have Anc (a) (A : PinnedFrom d a j) : Marked (Response 2 (triple (f b) (f j) (f k)) (triple (f b) (f w) (f k)) E E) (f k) a a := by
    rcases (Max _ A).eq_or_lt with rfl|L
    · exact BM
    exact ⟨{a},by simpa using L.trans (fB.trans_lt (P.mono _ (I (by simp [F])) _ K' (Pin.lt.trans (h.trans (H.2.shape.right _ _ (by decide : 1 < 2) le_rfl))))),
      fun _ _ C S => (C.fix _ (S (Finset.mem_singleton_self _)) (L.trans_le fB)).ge⟩
  exact (all_origin_floor hreg Q U Act Rows N.2 fK (i:=1) (by decide)
    (R.lower fW wY) wT HM Anc).1

theorem greatest_origin_marker_dichotomy_nonstep (Pin : PinnedFrom d b j) (Max : ∀ a, PinnedFrom d a j → a ≤ b) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (A : Marked (Response n x y E E) (y n) d d)
    (M : ∀ a, PinnedFrom d a j → Marked (Response n x y E E) (y n) a a) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion b (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have AJ : SourceRowsBefore (o) d j t δ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
  have X := (all_origin_floor hreg Q U Act AJ e V s R B A M).1
  have Z : Marked (Response n x y E E) (y n) j (y i) :=
    ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,reach_le R,Z⟩
  have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R,Z⟩)
  rcases l.eq_or_lt with rfl|h
  · exact .inl Y
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder w
  have N := all_origin_rise_nonstep hreg Pin Q Act U Earlier Rows e V s R B h wY W A M Y (fun _ a g z => K _ ⟨a,z⟩ g)
  rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r|r
  · subst k
    have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
    exact .inr (L ▸ (show w ⋖ y n ∧ Motion b (y n) j w from ⟨W,N⟩))
  exact .inl (greatest_origin_interior_mark hreg Pin Max Q Act U AJ e V s h wY B R (M _ Pin) Y N r)


#print axioms all_origin_rise_nonstep
#print axioms greatest_origin_interior_mark
#print axioms greatest_origin_marker_dichotomy_nonstep
end LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepOuterMotion
