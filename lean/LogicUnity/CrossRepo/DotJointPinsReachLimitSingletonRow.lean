import LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonRow
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitRows DotJointPinsReachLimitMark
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ j v w k : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

theorem singleton_earlier_child (U : QuietObstruction q d t δ)
    (H : OneOrigin d b j) (Q : ReachCofinal j j) (B : j ≤ t)
    (Act : AnyMotion (o) d j) (Earlier : EarlierSourceTests (o) d j t δ)
    {z : Ω} (Zj : z < j) :
    ∃ v p l, z < v ∧ b < v ∧ v < j ∧ Reach v j ∧
      OneOrigin d b v ∧ SourceChild (o) d p v t δ l := by
  obtain ⟨v,G,V,R,N,P⟩ := compatible_child_cofinal hreg U B Act Q _ (max_lt Zj H.pin.lt)
  have L := (le_max_right _ _).trans_lt G
  have A := H.compatible hreg L R P
  obtain ⟨p,g,RP⟩ := reach_parent_of_gap hreg A.pin.reach A.pin.lt N
  have M := ChainActive.before hreg (.inr Act) (reach_trans RP.reach R)
    (A.pin.low.le.trans g)
  obtain ⟨l,Y⟩ := Earlier _ V (no_step_of_reach R V) _ M RP
  exact ⟨v,p,l,(le_max_left _ _).trans_lt G,L,V,R,A,Y⟩

theorem singleton_escape_origin (D : OneOrigin d b j)
    (V : v < j) (R : Reach j (y i)) (X : SourceEscape (o) d v n x y i) :
    OriginalEscape d b n x y i := by
  obtain ⟨a,g,P,H⟩ := X.unmarked
  obtain rfl := D.one _ (P.trim hreg (g.trans_lt V) R)
  exact ⟨X.step,P,H⟩

theorem singleton_origin_mark_or_escape (D : OneOrigin d b j) (Q : ReachCofinal j j)
    (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) b b ∨ OriginalEscape d b n x y i := by
  obtain ⟨v,p,l,_,_,W,T,H,C⟩ := singleton_earlier_child hreg U D Q ((reach_le R).trans B)
    Act Earlier D.pin.lt
  rcases C.row e V s (W.le.trans (reach_le R)) B (reach_trans T R) M with ⟨L,_⟩|X
  · exact .inl (L.prior _ H.pin)
  exact .inr (singleton_escape_origin hreg D W R X)

theorem singleton_floor (D : OneOrigin d b j) (Q : ReachCofinal j j)
    (U : QuietObstruction q d t δ) (Act : AnyMotion (o) d j)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b) :
    j ≤ x i ∧ ∀ m ≤ n, x m < j → x m = y m := by
  have A (m) (r : m ≤ n) (L : x m < j) : x m = y m := by
    obtain ⟨v,p,l,G,_,W,T,H,C⟩ := singleton_earlier_child hreg U D Q ((reach_le R).trans B) Act Earlier L
    obtain ⟨_,A⟩ := (C.row e V s (W.le.trans (reach_le R)) B (reach_trans T R) M).resolve_right
      (fun X => (singleton_escape_origin hreg D W R X).bare N)
    exact A m r G.le
  exact ⟨le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (A _ s.le h).symm),A⟩


theorem singleton_rise (D : OneOrigin d b j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (T : GuardTail d b t δ)
    (AB : SourceRowsBefore (o) d b t δ) (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (M : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    Motion b k j w := by
  classical
  have B0 := D.pin.lt
  refine ⟨h,unfold_E.mpr ⟨trip_shape B0 h.le K.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f,P,H,X,A,T⟩ := singleton_origin_compress hreg U D.pin Q Act T AB AJ e V s R B h W Md M Y N L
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

theorem singleton_interior_mark (D : OneOrigin d b j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (Earlier : EarlierSourceTests (o) d j t δ)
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
    exacts [D.pin.lt.trans (h.trans (W.trans_lt c)),h.trans (W.trans_lt c),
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
  have HM := QuietObstruction.anchored hreg U (D.pin.low.le.trans fB) N fK wT
  have BM := motion_mark_anchor N fB
  exact (singleton_floor hreg D Q U Act Earlier N.2 fK (i:=1) (by decide)
    (R.lower fW wY) wT HM BM).1

theorem singleton_marker_dichotomy (D : OneOrigin d b j) (Q : ReachCofinal j j) (Act : AnyMotion (o) d j)
    (U : QuietObstruction q d t δ) (Earlier : EarlierSourceTests (o) d j t δ) (T : GuardTail d b t δ)
    (AB : SourceRowsBefore (o) d b t δ) (AJ : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (A : Marked (Response n x y E E) (y n) d d)
    (M : Marked (Response n x y E E) (y n) b b) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion b (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := (singleton_floor hreg D Q U Act Earlier e V s R B A M).1
  have Z : Marked (Response n x y E E) (y n) j (y i) :=
    ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,reach_le R,Z⟩
  have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R,Z⟩)
  rcases l.eq_or_lt with rfl|h
  · exact .inl Y
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder w
  have N := singleton_rise hreg D Q Act U T AB AJ e V s R B h wY W A M Y (fun _ a g z => K _ ⟨a,z⟩ g)
  rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r|r
  · subst k
    have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
    exact .inr (L ▸ (show w ⋖ y n ∧ Motion b (y n) j w from ⟨W,N⟩))
  exact .inl (singleton_interior_mark hreg D Q Act U Earlier e V s h wY B R M Y N r)


#print axioms singleton_floor
#print axioms singleton_rise
#print axioms singleton_marker_dichotomy
end LogicUnity.CrossRepo.DotJointPinsReachLimitSingletonRow
