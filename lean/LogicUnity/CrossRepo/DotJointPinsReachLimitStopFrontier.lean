import LogicUnity.CrossRepo.DotJointPinsReachLimitLanding
import LogicUnity.CrossRepo.DotJointPinsReachLimitFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitClasses DotJointPinsReachLimitLanding
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j v c l : Ω}

/-- At a first failed stop, displacement can avoid every proper
initial interval of possible landings. This uses the smaller stop
certificates, not any bound on pin height. -/
theorem first_stop_failure_above (Fail : ¬ChainStop d p v c)
    (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c)
    {F : Finset Ω} (LF : ∀ a ∈ F, a < c) {a : Ω} (A : a < v) :
    ∃ G : Finset Ω, ∃ s : Ω, ∃ f : Ω → Ω, F ⊆ G ∧ PosCopy s d G f ∧
      p < f d ∧ a < f d ∧ Reach (f d) v := by
  classical
  by_cases P : p ≤ a
  · obtain ⟨J,JL,JT⟩ := Earlier _ A P
    let S := F ∪ J
    have SL (z) (m : z ∈ S) : z < c := (Finset.mem_union.mp m).elim (LF _) (JL _)
    have H : ¬∀ ⦃G s f⦄, S ⊆ G → PosCopy s d G f → Reach (f d) v → f d ≤ p :=
      fun H => Fail ⟨S,SL,H⟩
    push Not at H
    obtain ⟨G,s,f,I,Q,R,L⟩ := H
    exact ⟨G,s,f,Finset.subset_union_left.trans I,Q,L,lt_of_not_ge fun B =>
      L.not_ge (JT (Finset.subset_union_right.trans I) Q (R.lower B A.le)),R⟩
  have H : ¬∀ ⦃G s f⦄, F ⊆ G → PosCopy s d G f → Reach (f d) v → f d ≤ p :=
    fun H => Fail ⟨F,LF,H⟩
  push Not at H
  obtain ⟨G,s,f,I,Q,R,L⟩ := H
  exact ⟨G,s,f,I,Q,L,(lt_of_not_ge P).trans L,R⟩

include hreg in
/-- The reach class of a first stop failure is the class of the
endpoint itself. Any larger class ends decisively before the endpoint,
and one smaller stop eliminates *all* larger classes at once. -/
theorem final_top_class (T : IsGreatest {z | Reach v z} l)
    (Room : ∀ a, p < a → a ≤ v → ∀ w, Reach a w → w ≤ j)
    (pv : p < v) :
    ∃ a, p ≤ a ∧ a < v ∧ ∀ w, a < w → Reach w v →
      IsGreatest {z | Reach w z} l := by
  classical
  let Classes := {L | ReachClass p v L ∧ l < L}
  by_cases N : Classes.Nonempty
  · obtain ⟨L,⟨⟨a,pa,av,Ra,Ta⟩,lL⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min Classes N
    have lv := reach_le (show Reach v l from T.1)
    have av' : a < v := av.lt_of_ne fun e => lL.not_ge (T.2 (e ▸ Ta.1))
    have NC : ¬ReachCofinal v L := fun Q => lL.not_ge (T.2 (Q.closed hreg (pa.trans av') (lv.trans lL.le)))
    unfold ReachCofinal at NC
    push Not at NC
    obtain ⟨a',A,B⟩ := NC
    refine ⟨max a a',pa.le.trans (le_max_left _ _),max_lt av' A,?_⟩
    intro w W Rw
    obtain ⟨L',Top⟩ := bounded_reach_top (Room w (pa.trans (le_max_left _ _ |>.trans_lt W)) (reach_le Rw))
    have I := Top.2 (reach_trans Rw T.1)
    rcases I.eq_or_lt with e|e
    · exact e ▸ Top
    have Z := le_of_not_gt (Min L' ⟨⟨w,pa.trans (le_max_left _ _ |>.trans_lt W),reach_le Rw,Rw,Top⟩,e⟩)
    rcases (reach_le Rw).eq_or_lt with E|E
    · exact False.elim (e.not_ge (T.2 (E ▸ Top.1)))
    exact (B _ (le_max_right _ _ |>.trans_lt W) E
      ((show Reach w L' from Top.1).lower (E.le.trans (lv.trans lL.le)) Z)).elim
  refine ⟨p,le_rfl,pv,?_⟩
  intro w W Rw
  obtain ⟨L',Top⟩ := bounded_reach_top (Room w W (reach_le Rw))
  have H := Top.2 (reach_trans Rw T.1)
  rcases H.eq_or_lt with e|e
  · exact e ▸ Top
  exact (N ⟨_,⟨⟨w,W,reach_le Rw,Rw,Top⟩,e⟩⟩).elim

include hreg in
theorem first_failed_stop_lowers_own_top (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : d ≤ p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c)
    (T : IsGreatest {z | Reach v z} l)
    {F : Finset Ω} (LF : ∀ z ∈ F, z < c) {a : Ω} (h : a < v) :
    ∃ G : Finset Ω, ∃ s : Ω, ∃ f : Ω → Ω, F ⊆ G ∧ PosCopy s d G f ∧
      p < f d ∧ a < f d ∧ Reach (f d) v ∧ IsGreatest {z | Reach (f d) z} l ∧ f l < l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l',_,L,Room⟩ := A.room pv V
  have ll := Room v pv le_rfl l T.1
  have lj := ll.trans_lt L
  have vl := reach_le (show Reach v l from T.1)
  obtain ⟨m,_,mv,M⟩ := final_top_class hreg T
    (fun a g H w R => (Room _ g H _ R).trans L.le) pv
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  have kj := le_of_not_gt (K.2 lj)
  have kc : k < c := kj.eq_or_lt.elim
    (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩)) (fun e => e.trans_le C)
  let F' := {d,l,k} ∪ F
  have LL (z) (m : z ∈ F') : z < c := by
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.trans_lt (pv.trans_le (vl.trans (K.lt.trans kc).le)),K.lt.trans kc,kc,LF _ m]
  obtain ⟨G,s,f,I,P,dp,da,R⟩ := first_stop_failure_above Fail Earlier LL (max_lt mv h)
  have Top := M _ (le_max_left _ _ |>.trans_lt da) R
  have Rk : Reach (f d) (f k) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.trans (pv.le.trans (vl.trans K.le))) (kj.trans B))
    (fun _ _ => ⟨I (by simp [F']),I (by simp [F'])⟩)
  have fL := (P.mono _ (I (by simp [F'])) _ (I (by simp [F'])) K.lt).trans_le (Top.2 Rk)
  exact ⟨G,s,f,Finset.subset_union_right.trans I,P,dp,le_max_right _ _ |>.trans_lt da,R,Top,fL⟩

include hreg in
theorem first_moving_stop_failure_is_cofinal (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (M : AnyMotion (o) d v)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c) :
    ReachCofinal v v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra NC
  have No : ¬ReachCofinal v v := NC
  unfold ReachCofinal at NC
  push Not at NC
  obtain ⟨a,H,Last⟩ := NC
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
  have kj := le_of_not_gt (K.2 V)
  have kc : k < c := kj.eq_or_lt.elim
    (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩)) (fun e => e.trans_le C)
  have P := QuietObstruction.direct hreg U (M.choose_spec.trim K) (kj.trans B)
  let F : Finset Ω := {d,v,k}
  have LF (z) (m : z ∈ F) : z < c := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [M.choose_spec.1.trans (K.lt.trans kc),K.lt.trans kc,kc]
  obtain ⟨G,s,f,S,Q,_,g,R⟩ := first_stop_failure_above Fail Earlier LF H
  have E : f d = v := (reach_le R).eq_or_lt.resolve_right (fun L => Last _ g L R)
  have GP := P.map Q (S (by simp [F])) (S (by simp [F])) (S (by simp [F]))
  exact No (E ▸ GP.cofinal (Q.mono _ (S (by simp [F])) _ (S (by simp [F])) M.choose_spec.1))

include hreg in
theorem first_stop_failure_is_moving (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (E : EarlierSourceTests (o) d j t δ)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c) :
    AnyMotion (o) d v := by
  classical
  by_contra H
  have dv := D.low.trans_lt pv
  have R := A.reach.lower pv.le V.le
  have L := (U.limit.reach hreg U.lt.le).2.lower dv.le (V.le.trans B)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => H
    (e ▸ M.moves (dv.trans_eq e.symm))
  obtain ⟨b,G,F,T⟩ := first_reaching X
  have AU : ReachParent u b := ⟨G,M.reaches.lower G.le (reach_le T),F⟩
  have Uu : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  have Nb : ¬AnyMotion (o) d b := fun Q => G.not_ge (M.greatest _ T Q)
  have Vb := (reach_le T).trans_lt V
  have SU := Earlier _ X Y
  by_cases Sb : Step b
  · have Bv := (reach_le T).eq_or_lt.resolve_right fun H => no_step_of_reach T H Sb
    subst v
    exact Fail (SU.step hreg U Uu.low AU Sb V B C N)
  obtain ⟨l,Child⟩ := E _ Vb Sb _ Uu AU
  have lj : l < j := lt_of_not_ge fun X => A.gap _ (Y.trans_lt AU.lt) Vb ((show Reach b l from Child.top.1).lower Vb.le X)
  have Rel := Child.relative hreg U Uu.low Nb
  exact Fail (SU.branch hreg U Uu.low AU T Child.top lj B C N
    (.of_relative (Uu.low.trans_lt AU.lt) Child.longer.le Rel))

#print axioms first_stop_failure_above
#print axioms final_top_class
#print axioms first_failed_stop_lowers_own_top
#print axioms first_moving_stop_failure_is_cofinal
#print axioms first_stop_failure_is_moving
end LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
