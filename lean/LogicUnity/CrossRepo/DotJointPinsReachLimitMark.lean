import LogicUnity.CrossRepo.DotJointPinsReachLimitRebase

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitMark
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitRows DotJointPinsReachLimitRebase
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- A first marked point above j gives a real E motion with the original
origin b fixed, not just a width-zero copy. -/
theorem pinned_rise (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (T : GuardTail d b t δ)
    (e : E n x y) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (h : j < w) (W : w ≤ y i) (K : w ⋖ k)
    (M : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (N : ∀ z, j ≤ z → z < w → ¬Marked (Response n x y E E) (y n) j z) :
    Motion b k j w := by
  classical
  have B0 := D.pin.lt
  refine ⟨h,unfold_E.mpr ⟨trip_shape B0 h.le K.lt,?_⟩⟩
  intro F low
  have L (z) (m : z ∈ F) := K.le_of_lt (low _ m)
  obtain ⟨f,P,H,X,A,T⟩ := pinned_compress hreg D U T e s R B h W M Y N L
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

/-- A row fixing a first coordinate at or above b already marks b. -/
theorem motion_mark_anchor {a p z r : Ω} (T : Motion p r a z) (P : b ≤ p) :
    Marked (Response 2 (triple p a r) (triple p z r) E E) r b b := by
  classical
  refine ⟨{b},?_,?_⟩
  · intro c C
    obtain rfl := Finset.mem_singleton.mp C
    exact P.trans_lt (T.lo.trans (T.1.trans T.hi))
  intro G f H I
  have m : b ∈ G := I (Finset.mem_singleton_self _)
  rcases P.eq_or_lt with rfl|L
  · exact (H.pin 0 (by decide) m).ge
  exact (H.fix _ m L).ge

theorem pinned_interior_mark (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (W : w ≤ y i) (B : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) b b)
    (Y : Marked (Response n x y E E) (y n) j w)
    (H : Motion b k j w) (K : k < y n) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  obtain ⟨A,L,X⟩ := M
  obtain ⟨D₀,Q,Z⟩ := Y
  let F := {b,j,w,k,y i} ∪ (A ∪ D₀)
  have c := e.shape.right _ _ s le_rfl
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [D.pin.lt.trans (h.trans (W.trans_lt c)),h.trans (W.trans_lt c),
      W.trans_lt c,K,c,L _ m,Q _ m]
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
  exact (pinned_limit_marked_floor hreg D U J N.2 fK (i:=1) (by decide)
    (R.lower fW wY) wT HM (.inl BM)).1

theorem pinned_marker_dichotomy (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (T : GuardTail d b t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (A : Marked (Response n x y E E) (y n) d d)
    (M : Marked (Response n x y E E) (y n) b b) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion b (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := (pinned_limit_marked_floor hreg D U J e V s R B A (.inl M)).1
  have Z : Marked (Response n x y E E) (y n) j (y i) :=
    ⟨{y i},by simpa using e.shape.right _ _ s le_rfl,
      fun _ _ H G => X.trans_eq (H.pin _ s.le (G (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,reach_le R,Z⟩
  have wY : w ≤ y i := le_of_not_gt (K _ ⟨reach_le R,Z⟩)
  rcases l.eq_or_lt with rfl|h
  · exact .inl Y
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder w
  have N := pinned_rise hreg D U T e s R B h wY W M Y (fun _ a g z => K _ ⟨a,z⟩ g)
  rcases (le_of_not_gt (W.2 (wY.trans_lt (e.shape.right _ _ s le_rfl)))).eq_or_lt with r|r
  · subst k
    have L := wY.eq_or_lt.resolve_right fun z => W.2 z (e.shape.right _ _ s le_rfl)
    exact .inr (L ▸ (show w ⋖ y n ∧ Motion b (y n) j w from ⟨W,N⟩))
  exact .inl (pinned_interior_mark hreg D U J e V s h wY B R M Y N r)

#print axioms pinned_rise
#print axioms pinned_interior_mark
#print axioms pinned_marker_dichotomy

end LogicUnity.CrossRepo.DotJointPinsReachLimitMark

