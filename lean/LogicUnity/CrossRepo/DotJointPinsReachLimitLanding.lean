import LogicUnity.CrossRepo.DotJointPinsReachLimitClasses

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLanding
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitClasses
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j p u v c l r : Ω}

def ClassLanding (d u v l : Ω) :=
  ∃ F : Finset Ω, (∀ z ∈ F, z ≤ l) ∧
  ∀ ⦃G s f⦄, F ⊆ G → PosCopy s d G f → u ≤ f d → f d ≤ v →
    Reach (f d) v → IsGreatest {z | Reach (f d) z} l → l ≤ f l

theorem any_landing_is_class_landing (L : LandingTest d u v l) : ClassLanding d u v l := by
  obtain ⟨A,AL,AT⟩ := L
  exact ⟨A,AL,fun {_ _ _} G P U V _ _ => AT G P U V⟩

theorem point_class_landing (D : d < u) : ClassLanding d u v u := by
  classical
  refine ⟨{d,u},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [D.le,le_rfl]
  intro G s f I P U _ _ _
  exact U.trans (P.mono _ (I (by simp)) _ (I (by simp)) D).le

theorem stationary_class_landing (U : QuietObstruction q d t δ)
    (A : ReachParent r u) (D : ChainActive (o) d r) (X : u < j)
    (E : EarlierSourceTests (o) d j t δ) (T : IsGreatest {w | Reach u w} l)
    (N : ¬AnyMotion (o) d u) : ClassLanding d u v l := by
  have du := D.low.trans_lt A.lt
  rcases (reach_le (show Reach u l from T.1)).eq_or_lt with h|h
  · subst l
    exact point_class_landing du
  obtain ⟨m,M⟩ := E _ X (no_step_of_reach T.1 h) _ D A
  obtain rfl := T.2 M.top.1 |>.antisymm (M.top.2 T.1)
  exact any_landing_is_class_landing (LandingTest.of_relative du h.le (M.relative hreg U D.low N))

/-- A moving class that defeats all finite endpoint tests must accept
arbitrary positive copies landing at a proper, cofinal interior origin
with an actual outgoing pin still below its full reach maximum. -/
theorem failed_class_has_pinned_interior (U : QuietObstruction q d t δ)
    (A : ReachParent r u) (T : IsGreatest {w | Reach u w} l) (B : l ≤ t)
    (M : AnyMotion (o) d u) (Fail : ¬ClassLanding d u v l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z ≤ l) :
    ∃ (G : Finset Ω) (s : Ω) (f : Ω → Ω),
      F ⊆ G ∧ PosCopy s d G f ∧ u < f d ∧ f d ≤ v ∧ Reach (f d) v ∧
      IsGreatest {z | Reach (f d) z} l ∧ f l < l ∧
      ReachCofinal (f d) (f d) ∧
      ∃ a k, f d < a ∧ a < k ∧ k < l ∧ DirectPin (f d) a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have du := M.choose_spec.1
  have ul := (reach_le (show Reach u l from T.1)).lt_of_ne fun e => Fail (e ▸ point_class_landing du)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder u
  have kl := le_of_not_gt (K.2 ul)
  have R := QuietObstruction.direct hreg U (M.choose_spec.trim K) (kl.trans B)
  let H := {d,u,k,l} ∪ F
  have HL (x) (m : x ∈ H) : x ≤ l := by
    simp only [H,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [(du.trans ul).le,ul.le,kl,le_rfl,FL _ m]
  have N : ¬ ∀ ⦃G s f⦄, H ⊆ G → PosCopy s d G f → u ≤ f d → f d ≤ v →
      Reach (f d) v → IsGreatest {z | Reach (f d) z} l → l ≤ f l :=
    fun G => Fail ⟨H,HL,G⟩
  push Not at N
  obtain ⟨G,s,f,I,P,L,V,Reach',Top,X⟩ := N
  have dG : d ∈ G := I (by simp [H])
  have uG : u ∈ G := I (by simp [H])
  have kG : k ∈ G := I (by simp [H])
  have lG : l ∈ G := I (by simp [H])
  have df := P.mono _ dG _ uG du
  have uf := P.mono _ uG _ kG K.lt
  have kf : f k < l := kl.eq_or_lt.elim (fun e => (congrArg f e).trans_lt X)
    (fun g => (P.mono _ kG _ lG g).trans X)
  have P' := R.map P dG uG kG
  have Q := P'.cofinal df
  have L' := L.lt_of_ne fun e => A.no_cofinal (e.symm ▸ Q)
  exact ⟨G,s,f,Finset.subset_union_right.trans I,P,L',V,Reach',Top,X,Q,_,_,df,uf,kf,P'⟩

theorem class_landing_if_no_cofinal_interior (U : QuietObstruction q d t δ)
    (A : ReachParent r u) (T : IsGreatest {w | Reach u w} l) (B : l ≤ t)
    (M : AnyMotion (o) d u)
    (H : ∀ a, u < a → a ≤ v → Reach a v →
      IsGreatest {w | Reach a w} l → ¬ReachCofinal a a) :
    ClassLanding d u v l := by
  by_contra F
  obtain ⟨_,_,f,_,_,L,V,R,T,_,Q,_⟩ :=
    failed_class_has_pinned_interior hreg U A T B M F ∅ (by simp)
  exact H (f d) L V R T Q

include hreg in
theorem stop_from_exact_class_landings (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : d ≤ p) (g : p < v) (X : v < j)
    (B : j ≤ t) (W : j ≤ c) (N : j < c ∨ ¬Step j)
    (Landing : ∀ u r l, p ≤ r → ReachParent r u → u ≤ v → Reach u v →
       IsGreatest {z | Reach u z} l →
       (∀ w, p < w → w ≤ v → Reach w v → IsGreatest {z | Reach w z} l → u ≤ w) →
       ClassLanding d u v l) : ChainStop d p v c := by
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
    have hl := ST (Finset.subset_union_right.trans I) P (Y _ fd FV RV Top) FV RV Top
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

#print axioms stop_from_exact_class_landings
#print axioms stationary_class_landing
#print axioms failed_class_has_pinned_interior
#print axioms class_landing_if_no_cofinal_interior

end LogicUnity.CrossRepo.DotJointPinsReachLimitLanding

