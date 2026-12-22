import LogicUnity.CrossRepo.DotJointPinsReachLimitStop

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitClasses
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u u'
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j p v c l : Ω}

/-- A reach spine may be infinite, but it cannot exhibit infinitely
many different maxima in decreasing order. -/
theorem finite_antitone_range {α : Type u} {β : Type u'}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (f : α → β) (M : Antitone f) : (Set.range f).Finite := by
  classical
  have T (l : β) : ∀ a, f a = l → (f '' Set.Ici a).Finite := by
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      intro a Eq
      by_cases H : ∃ b, a ≤ b ∧ f b < l
      · obtain ⟨b,⟨ab,bl⟩,Min⟩ := (@wellFounded_lt α _ _).has_min
          {b | a ≤ b ∧ f b < l} H
        refine ((ih _ bl _ rfl).insert l).subset ?_
        rintro y ⟨x,xA,rfl⟩
        rcases ((M xA).trans_eq Eq).eq_or_lt with E|E
        · exact .inl E
        exact .inr ⟨x,le_of_not_gt (Min x ⟨xA,E⟩),rfl⟩
      refine (Set.finite_singleton l).subset ?_
      rintro _ ⟨x,xA,rfl⟩
      exact ((M xA).trans_eq Eq).antisymm (le_of_not_gt fun E => H ⟨x,xA,E⟩)
  by_cases H : Nonempty α
  · obtain ⟨a,_,A⟩ := (@wellFounded_lt α _ _).has_min Set.univ
      (show Set.univ.Nonempty from ⟨Classical.choice H,by simp⟩)
    exact (T (f a) a rfl).subset (fun _ ⟨x,E⟩ => ⟨x,le_of_not_gt (A x (by simp)),E⟩)
  have H' : Set.range f = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ ⟨a,_⟩ => H ⟨a⟩)
  rw [H']
  exact Set.finite_empty

def ReachClass (p v l : Ω) :=
  ∃ a, p < a ∧ a ≤ v ∧ Reach a v ∧ IsGreatest {z | Reach a z} l

theorem reach_classes_finite (A : ReachParent p j) (g : p < v) (X : v < j) :
    {l | ReachClass p v l}.Finite := by
  classical
  obtain ⟨L,_,_,U⟩ := A.room g X
  let I := {a : Ω // p < a ∧ a ≤ v ∧ Reach a v}
  have Top (a : I) : ∃ l, IsGreatest {w | Reach a.val w} l :=
    bounded_reach_top (U a.val a.property.1 a.property.2.1)
  let f : I → Ω := fun a => (Top a).choose
  have M : Antitone f := by
    intro a b ab
    have R : Reach (a : Ω) (b : Ω) :=
      a.property.2.2.lower (show (a : Ω) ≤ (b : Ω) from ab) b.property.2.1
    exact (Top a).choose_spec.2 (reach_trans R (Top b).choose_spec.1)
  refine (finite_antitone_range f M).subset ?_
  rintro l ⟨a,g,h,R,T⟩
  let b : I := ⟨a,g,h,R⟩
  exact ⟨b,((Top b).choose_spec.2 T.1).antisymm' (T.2 (Top b).choose_spec.1)⟩

include hreg

/-- The first member of each class really is a reach child. A cofinal
sequence of earlier starts would carry the least larger maximum to it. -/
theorem reach_class_first_child (A : ReachParent p j) (g : p < v) (X : v < j)
    (D : ReachClass p v l) :
    ∃ u r, p ≤ r ∧ ReachParent r u ∧ u ≤ v ∧ Reach u v ∧
      IsGreatest {z | Reach u z} l ∧
      ∀ w, p < w → w ≤ v → Reach w v → IsGreatest {z | Reach w z} l → u ≤ w := by
  classical
  obtain ⟨L,_,_,U⟩ := A.room g X
  obtain ⟨u,⟨a,b,R,T⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {u | p < u ∧ u ≤ v ∧ Reach u v ∧ IsGreatest {z | Reach u z} l} D
  have H : ¬ReachCofinal u u := by
    intro Q
    let G := {L | ∃ r, p < r ∧ r < u ∧ Reach r u ∧ IsGreatest {z | Reach r z} L}
    have NE : G.Nonempty := by
      obtain ⟨r,g,h,R⟩ := Q p a
      obtain ⟨k,T⟩ := bounded_reach_top (U r g (h.le.trans b))
      exact ⟨k,r,g,h,R,T⟩
    obtain ⟨L',⟨r,G₁,G₂,R',QT⟩,Least⟩ := (@wellFounded_lt Ω _ _).has_min G NE
    have lL : l < L' := (QT.2 (reach_trans R' T.1)).lt_of_ne (fun E =>
      Min r ⟨G₁,G₂.le.trans b,reach_trans R' R,E.symm ▸ QT⟩ G₂)
    have cof : ReachCofinal u L' := by
      intro z Z
      obtain ⟨r,g,h,R'⟩ := Q _ (max_lt Z a)
      have rP := (le_max_right _ _).trans_lt g
      obtain ⟨m,M⟩ := bounded_reach_top (U r rP (h.le.trans b))
      refine ⟨r,(le_max_left _ _).trans_lt g,h,Reach.lower M.1 ?_ (le_of_not_gt (Least m ⟨r,rP,h,R',M⟩))⟩
      exact h.le.trans ((reach_le (show Reach u l from T.1)).trans lL.le)
    exact lL.not_ge (T.2 (cof.closed hreg a ((reach_le (show Reach u l from T.1)).trans lL.le)))
  have R' := A.reach.lower a.le (b.trans X.le)
  obtain ⟨r,F,W⟩ := reach_parent_of_gap hreg R' a H
  exact ⟨u,r,F,W,b,R,T,fun x g l R T => le_of_not_gt (Min x ⟨g,l,R,T⟩)⟩

/-- A finite reduction for the stop problem, even when ancestry is
unbounded. Only the first-child endpoint tests of the actual classes
are needed; no bound on the number of starts in each class is used. -/
theorem stop_from_class_landings (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : d ≤ p) (g : p < v) (X : v < j)
    (B : j ≤ t) (W : j ≤ c) (N : j < c ∨ ¬Step j)
    (Landing : ∀ u r l, p ≤ r → ReachParent r u → u ≤ v → Reach u v →
       IsGreatest {z | Reach u z} l →
       (∀ w, p < w → w ≤ v → Reach w v → IsGreatest {z | Reach w z} l → u ≤ w) →
       LandingTest d u v l) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨L,_,Lj,Room⟩ := A.room g X
  have Pk (l) (M : ReachClass p v l) :
      ∃ F : Finset Ω, (∀ z ∈ F, z < c) ∧
      ∀ ⦃G s f⦄, F ⊆ G → PosCopy s d G f →
        p < f d → f d ≤ v → Reach (f d) v → IsGreatest {z | Reach (f d) z} l → False := by
    obtain ⟨u,r,Pr,Ru,Uv,Rv,T,Y⟩ := reach_class_first_child hreg A g X M
    have ul := reach_le (show Reach u l from T.1)
    have up := Pr.trans_lt Ru.lt
    have lt := Room _ up Uv _ T.1
    have lj := lt.trans_lt Lj
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    have kj := le_of_not_gt (K.2 lj)
    have kc : k < c := kj.eq_or_lt.elim
      (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩)) (fun e => e.trans_le W)
    obtain ⟨S,SL,ST⟩ := Landing _ _ _ Pr Ru Uv Rv T Y
    refine ⟨{d,l,k} ∪ S,?_,?_⟩
    · intro z m
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m
      exacts [D.trans_lt (up.trans_le ul) |>.trans (lj.trans_le W),lj.trans_le W,kc,
        (SL _ m).trans_lt (lj.trans_le W)]
    intro G s f I P fd FV RV Top
    have hl := ST (Finset.subset_union_right.trans I) P (Y _ fd FV RV Top) FV
    have Rk : Reach (f d) (f k) := P.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower (D.trans (up.le.trans (ul.trans K.le))) (kj.trans B))
      (fun _ _ => ⟨I (by simp),I (by simp)⟩)
    exact (hl.trans_lt (P.mono _ (I (by simp)) _ (I (by simp)) K.lt)).not_ge (Top.2 Rk)
  let Ls := (reach_classes_finite A g X).toFinset
  have LM (l) : l ∈ Ls ↔ ReachClass p v l := Set.Finite.mem_toFinset (reach_classes_finite A g X)
  let fs := fun l => if h : l ∈ Ls then (Pk l ((LM l).mp h)).choose else ∅
  have fs_spec (l) (h : l ∈ Ls) :
     ∃ F, fs l = F ∧ (∀ z ∈ F, z < c) ∧
      ∀ ⦃G s f⦄, F ⊆ G → PosCopy s d G f →
        p < f d → f d ≤ v → Reach (f d) v → IsGreatest {z | Reach (f d) z} l → False :=
    ⟨_,dif_pos h,(Pk l ((LM l).mp h)).choose_spec⟩
  refine ⟨Ls.biUnion fs,?_,?_⟩
  · intro z m
    obtain ⟨l,h,zF⟩ := Finset.mem_biUnion.mp m
    obtain ⟨F,E,H,_⟩ := fs_spec l h
    exact H _ (E ▸ zF)
  intro G s f I P R
  apply le_of_not_gt
  intro fd
  obtain ⟨l,T⟩ := bounded_reach_top (Room _ fd (reach_le R))
  have h := (LM l).mpr ⟨f d,fd,reach_le R,R,T⟩
  obtain ⟨F,E,_,Q⟩ := fs_spec l h
  exact Q (fun z m => I (Finset.mem_biUnion.mpr ⟨l,h,E.symm ▸ m⟩)) P fd (reach_le R) R T

#print axioms finite_antitone_range
#print axioms reach_classes_finite
#print axioms reach_class_first_child
#print axioms stop_from_class_landings

end LogicUnity.CrossRepo.DotJointPinsReachLimitClasses

