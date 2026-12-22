import LogicUnity.CrossRepo.DotJointPinsReachLimitLeanWindow

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitPlan
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j v c b r l z : Ω}

def MarkControlsOn (z d p : Ω) (A : Finset Ω) (f : Ω → Ω) :=
  ∀ r ∈ A, Compatible d r p → AnyMotion z d r → r ≤ f r

structure AnchorCopy (s z d p : Ω) (A G : Finset Ω) (f : Ω → Ω) : Prop where
  subset : A ⊆ G
  pos : PosCopy s d G f
  base_low : d ≤ f d
  base_high : f d ≤ p
  anchor : p ≤ f p
  origins : MarkControlsOn z d p A f

theorem AnchorCopy.restrict_left {A B G : Finset Ω} {s : Ω} {f : Ω → Ω}
    (T : AnchorCopy s z d p B G f) (I : A ⊆ B) : AnchorCopy s z d p A G f :=
  ⟨I.trans T.subset,T.pos,T.base_low,T.base_high,T.anchor,fun _ m => T.origins _ (I m)⟩

def OriginStop (z d p b v c : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a < c) ∧
    ∀ ⦃G s f⦄, AnchorCopy s z d p A G f → Reach (f b) v → f b ≤ p

theorem origin_stop_at_anchor : OriginStop z d p b p c :=
  ⟨∅,by simp,fun {_ _ _} _ R => reach_le R⟩

theorem missing_origin_stop (F : ¬OriginStop z d p b v c)
    {A : Finset Ω} (L : ∀ a ∈ A, a < c) :
    ∃ G s f, AnchorCopy s z d p A G f ∧ p < f b ∧ Reach (f b) v := by
  classical
  have H : ¬∀ ⦃G s f⦄, AnchorCopy s z d p A G f → Reach (f b) v → f b ≤ p :=
    fun Q => F ⟨A,L,Q⟩
  push Not at H
  obtain ⟨G,s,f,P,R,H⟩ := H
  exact ⟨G,s,f,P,H,R⟩

include hreg in
theorem greatest_reaching_under (R : Reach p v) {a : Ω} (P : p ≤ a) (V : a ≤ v) :
    ∃ u, p ≤ u ∧ u ≤ a ∧ Reach u v ∧
      ∀ z, p ≤ z → z ≤ a → Reach z v → z ≤ u := by
  classical
  let S := {b | ∀ z, p ≤ z → z ≤ a → Reach z v → z ≤ b}
  obtain ⟨b,C,Min⟩ := (@wellFounded_lt Ω _ _).has_min S ⟨a,fun _ _ m _ => m⟩
  have PB := C _ le_rfl P R
  have BA := le_of_not_gt (Min _ (fun _ _ m _ => m))
  refine ⟨b,PB,BA,?_,C⟩
  rcases PB.eq_or_lt with rfl|PB
  · exact R
  by_contra H
  have Cof : ReachCofinal b v := by
    intro z Z
    have L : z ∉ S := fun Q => Min _ Q Z
    change ¬∀ w, p ≤ w → w ≤ a → Reach w v → w ≤ z at L
    push Not at L
    obtain ⟨w,PW,WA,W,Z⟩ := L
    exact ⟨w,Z,(C _ PW WA W).lt_of_ne (fun e => H (e ▸ W)),W⟩
  exact H (Cof.closed hreg PB (BA.trans V))

include hreg in
theorem first_origin_stop_failure_above (P : Reach p v) (PV : p < v) (V : Reach v r)
    (F : ¬OriginStop z d p b v c)
    (Earlier : ∀ u < v, p ≤ u → Reach u r → OriginStop z d p b u c)
    {A : Finset Ω} (L : ∀ a ∈ A, a < c) {a : Ω} (AV : a < v) :
    ∃ G s f, AnchorCopy s z d p A G f ∧ p < f b ∧ a < f b ∧ Reach (f b) v := by
  classical
  rcases le_or_gt p a with H|H
  · obtain ⟨u,pu,ua,Ru,Max⟩ := greatest_reaching_under hreg P H AV.le
    obtain ⟨J,JL,JT⟩ := Earlier _ (ua.trans_lt AV) pu (reach_trans Ru V)
    obtain ⟨G,s,f,Q,Fb,R⟩ := missing_origin_stop F (A:=A ∪ J)
      (fun _ m => (Finset.mem_union.mp m).elim (L _) (JL _))
    have FA : a < f b := lt_of_not_ge fun E =>
      Fb.not_ge (JT (Q.restrict_left Finset.subset_union_right)
        (R.lower (Max _ Fb.le E R) (reach_le Ru)))
    exact ⟨G,s,f,Q.restrict_left Finset.subset_union_left,Fb,FA,R⟩
  obtain ⟨G,s,f,P,Fb,R⟩ := missing_origin_stop F L
  exact ⟨G,s,f,P,Fb,H.trans Fb,R⟩

include hreg in
theorem first_origin_stop_lowers_top (A : ReachParent p j) (D : b ≤ p)
    (P : PinnedFrom d b r) (PV : p < v) (V : Reach v r) (RJ : r < j)
    (C : j ≤ c) (N : j < c ∨ ¬Step j)
    (Fail : ¬OriginStop z d p b v c)
    (Earlier : ∀ u < v, p ≤ u → Reach u r → OriginStop z d p b u c)
    (T : IsGreatest {z | Reach v z} l)
    {F : Finset Ω} (LF : ∀ z ∈ F, z < c) {a : Ω} (h : a < v) :
    ∃ G s f, AnchorCopy s z d p F G f ∧ p < f b ∧ a < f b ∧ Reach (f b) v ∧
      IsGreatest {z | Reach (f b) z} l ∧ f l < l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have vj := (reach_le V).trans_lt RJ
  have pv := A.reach.lower PV.le vj.le
  obtain ⟨l',_,L,Room⟩ := A.room PV vj
  have lj := (Room v PV le_rfl l T.1).trans_lt L
  have vl := reach_le (show Reach v l from T.1)
  obtain ⟨m,_,mv,M⟩ := final_top_class hreg T
    (fun a g H w R => (Room _ g H _ R).trans L.le) PV
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  have kj := le_of_not_gt (K.2 lj)
  have kc : k < c := kj.eq_or_lt.elim
    (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩)) (fun e => e.trans_le C)
  let F' := {b,l,k} ∪ F
  have LL (z) (m : z ∈ F') : z < c := by
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.trans_lt (PV.trans_le (vl.trans (K.lt.trans kc).le)),K.lt.trans kc,kc,LF _ m]
  obtain ⟨G,s,f,Copy,Fb,Fa,R⟩ := first_origin_stop_failure_above hreg pv PV V Fail Earlier LL (max_lt mv h)
  have Top := M _ ((le_max_left _ _).trans_lt Fa) R
  have Rb : Reach b k := reach_trans (P.reach.lower D (PV.le.trans (reach_le V)))
    (A.reach.lower (PV.le.trans (vl.trans K.le)) kj)
  have Rk : Reach (f b) (f k) := Copy.pos.keep _ _ _ Rb
    (fun _ _ => ⟨Copy.subset (by simp [F']),Copy.subset (by simp [F'])⟩)
  have Ftop : f l < l := (Copy.pos.mono _ (Copy.subset (by simp [F'])) _ (Copy.subset (by simp [F'])) K.lt).trans_le (Top.2 Rk)
  exact ⟨G,s,f,Copy.restrict_left Finset.subset_union_right,Fb,(le_max_right _ _).trans_lt Fa,R,Top,Ftop⟩

#print axioms greatest_reaching_under
#print axioms first_origin_stop_failure_above
#print axioms first_origin_stop_lowers_top
end LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
