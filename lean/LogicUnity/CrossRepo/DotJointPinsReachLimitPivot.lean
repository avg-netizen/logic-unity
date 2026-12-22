import LogicUnity.CrossRepo.DotJointPinsReachLimitSource

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d j p v w k u c r : Ω}

/-- Composition uses arbitrary finite positive diagrams, not a transitive
closure of just the recorded width-one rows. -/
theorem direct_pin_trans (A : DirectPin a b u) (B : DirectPin b v k) (K : v ⋖ k)
    (aB : a < b) (bV : b < v) : DirectPin a v k := by
  classical
  have bU := A.shape.right 0 1 (by decide) le_rfl
  have av := aB.trans bV
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact av.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [av.le,le_rfl]
  intro F LF
  let G := insert v F
  have FG : F ⊆ G := Finset.subset_insert _ _
  have VG : v ∈ G := Finset.mem_insert_self _ _
  have GK (z) (m : z ∈ G) : z < k :=
    (Finset.mem_insert.mp m).elim (fun e => e.trans_lt K.lt) (LF _)
  obtain ⟨f,P⟩ := B.respond G GK
  have fv : f v = b := P.pin 0 (by decide) VG
  have GB (z) (m : z ∈ G) : f z ≤ b := (K.le_of_lt (GK _ m)).eq_or_lt.elim
    (fun e => (congrArg f e).le.trans_eq fv) (fun e => (P.mono _ m _ VG e).le.trans_eq fv)
  let I := G.image f
  have I0 (z) (m : z ∈ G) : f z ∈ I := Finset.mem_image_of_mem _ m
  obtain ⟨g,Q⟩ := A.respond I (fun z m => by
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
    exact (GB _ h).trans_lt bU)
  have bi : b ∈ I := fv ▸ I0 _ VG
  have gb : g b = a := Q.pin 0 (by decide) bi
  refine ⟨g ∘ f,?_,?_,?_,?_,?_⟩
  · exact fun _ m _ n h => Q.mono _ (I0 _ (FG m)) _ (I0 _ (FG n)) (P.mono _ (FG m) _ (FG n) h)
  · intro z m L
    have X := P.fix _ (FG m) (L.trans aB)
    exact (congrArg g X).trans (Q.fix _ (X ▸ I0 _ (FG m)) L)
  · intro i r m
    interval_cases i
    · exact (congrArg g fv).trans gb
    exact (lt_irrefl k (LF _ m)).elim
  · intro z m
    have B := (GB _ (FG m)).eq_or_lt.elim
      (fun e => (congrArg g e).le.trans_eq gb) (fun e => (Q.mono _ (I0 _ (FG m)) _ bi e).le.trans_eq gb)
    exact B.trans_lt (av.trans K.lt)
  intro n x y e m
  exact Q.keep _ _ _ (P.keep _ _ _ e (fun _ i => ⟨FG (m _ i).1,FG (m _ i).2⟩))
    (fun _ i => ⟨I0 _ (FG (m _ i).1),I0 _ (FG (m _ i).2)⟩)

include hreg

theorem pinned_trans (A : PinnedFrom d a b) (B : PinnedFrom d b v) :
    PinnedFrom d a v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have D := B.pin.choose_spec.pull (reach_refl _) B.lt K
  exact ⟨A.low,A.lt.trans B.lt,_,direct_pin_trans A.pin.choose_spec D K A.lt B.lt⟩

/-- Past inputs beyond the first input of the least source
have that same source as an available origin, though it need
not be their unique origin. -/
theorem source_tail (A : PinnedFrom d a u) (B : PinnedFrom d b v)
    (L : b < u) (U : u ≤ v) (M : a ≤ b) : PinnedFrom d a v := by
  rcases M.eq_or_lt with rfl|h
  · exact B
  have R := B.reach.lower L.le U
  exact pinned_trans hreg (A.trim hreg h R) B

/-- A maximum pivot needs closure of individual origin families,
but not uniqueness of origins, nor exclusion of earlier pinned limits. -/
theorem pivot_from_least_source
    (N : ∀ a ≤ p, AnyMotion (o) d a → LastAt a c)
    (M : ChainActive (o) d p) (H : p < c) :
    ∃ r, SourcePivot d p c r := by
  let O := {a | a ≤ p ∧ ∃ u, p < u ∧ u < c ∧ PinnedFrom d a u}
  by_cases Z : O.Nonempty
  · obtain ⟨a,⟨g,u,g',L,A⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min O Z
    have M' := A.start hreg M g g'.le
    obtain ⟨r,l,I,J,Q,V⟩ := N _ g M' _ _ A.lt L A.pin.choose_spec
    have ub := V _ _ A.lt L A.pin.choose_spec
    refine ⟨r,g'.le.trans ub,J,.inr ⟨a,g,A.low,I,_,Q⟩,?_⟩
    rintro w s T ⟨b,B,H⟩
    rcases le_or_gt w u with h|h
    · exact h.trans ub
    have bb := le_of_not_gt (Min b ⟨B,w,s,T,H⟩)
    obtain C := source_tail hreg A H (B.trans_lt g') h.le bb
    exact V _ _ C.lt T C.pin.choose_spec
  refine ⟨p,le_rfl,H,.inl rfl,?_⟩
  rintro w s W ⟨a,g,P⟩
  exact (Z ⟨a,g,w,s,W,P⟩).elim

theorem pivot_later_source (D : SourcePivot d p c r)
    (P : PinnedFrom d b v) (h : r < v) (k : v < c) : r < b := by
  have H : p < b := lt_of_not_ge fun z => h.not_ge (D.last _ (D.low.trans_lt h) k ⟨_,z,P⟩)
  apply lt_of_not_ge
  intro Y
  obtain ⟨a,L,Q⟩ := D.site.resolve_left (H.trans_le Y).ne'
  have E := P.reach.lower Y h.le
  have T : PinnedFrom d a v := pinned_trans hreg (Q.trim hreg (L.trans_lt H) E) P
  exact h.not_ge (D.last _ (D.low.trans_lt h) k ⟨a,L,T⟩)

theorem pivot_change_parent (D : SourcePivot d p c r)
    (L : p ≤ u) (H : u ≤ r) (K : r < v) (Y : v ≤ c) :
    SourcePivot d u v r := by
  refine ⟨H,K,?_,?_⟩
  · rcases D.site with rfl|⟨a,g,Q⟩
    · exact .inl (H.antisymm L).symm
    exact .inr ⟨a,g.trans L,Q⟩
  rintro a _ k ⟨b,g,P⟩
  exact le_of_not_gt fun h => (g.trans H).not_gt (pivot_later_source hreg D P h (k.trans_le Y))

#print axioms direct_pin_trans
#print axioms pinned_trans
#print axioms pivot_from_least_source
#print axioms pivot_later_source
#print axioms pivot_change_parent

end LogicUnity.CrossRepo.DotJointPinsReachLimitPivot

