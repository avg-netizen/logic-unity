import LogicUnity.CrossRepo.DotRelativeGridDerivative
import LogicUnity.CrossRepo.DotRelativeCanonicalHost

namespace LogicUnity.CrossRepo.DotRelativeTripleExceptional
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel1_refl rel1_spec rel1_laws rel2_le_rel1 admissible_epsilon)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
open RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open DotRelativeTripleWall DotRelativeWitnessedRecurrence DotRelativeSecondEpsilon
open DotRelativeSecondEpsilonTriple DotSecondEpsilonLong DotSecondEpsilonGrid
open DotRelativeSecondEpsilonNative DotRelativeCanonicalHost

theorem triple_diagram_closed {ρ d e a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (T : Triple ρ a b t) :
    IsRhoClosed ρ (↑({a,b,t}:Finset O):Set O) := by
  have ⟨da,db,dt,_,_⟩ := triple_secondEps_limit_grid hρ H J T
  have E := secondEps_divisible hρ H J
  apply (lemma_2_2_3_f0 hρ.pos).2
  intro x xm
  change x∈({a,b,t}:Finset O) at xm
  rcases (show x=a ∨ x=b ∨ x=t by simpa using xm) with rfl|rfl|rfl
  · rw [(fOp_zero_eq_self_iff_dvd hρ.pos).2 (E.trans da)]; exact xm
  · rw [(fOp_zero_eq_self_iff_dvd hρ.pos).2 (E.trans db)]; exact xm
  · rw [(fOp_zero_eq_self_iff_dvd hρ.pos).2 (E.trans dt)]; exact xm

/-- An actual triple bounds the second-epsilon row-one component,
irrespective of whether that triple belongs to it. A cover past the
triple would put a whole triple below its previously proved threshold. -/
theorem secondEps_le_reach_bound_of_triple {ρ d e a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (T : Triple ρ a b t) :
    ∀ y,rel1 ρ e y → y≤t := by
  intro y R
  by_contra! ty
  let Y : Finset O := {a,b,t}
  have ea := secondEps_le_triple_source hρ H J T
  have YB (z : O) (zm : z∈Y) : e≤z ∧ z<y := by
    rcases (show z=a ∨ z=b ∨ z=t by simpa [Y] using zm) with rfl|rfl|rfl
    · exact ⟨ea,(T.1.trans T.2.1).trans ty⟩
    · exact ⟨ea.trans T.1.le,T.2.1.trans ty⟩
    · exact ⟨ea.trans (T.1.trans T.2.1).le,ty⟩
  obtain ⟨f,F,_,fb,_⟩ := (rel1_spec.1 R).2 ∅ Y (by simp) YB (by
    simpa [Y] using triple_diagram_closed hρ H J T)
  have ma : a∈(∅:Finset O)∪Y := by simp [Y]
  have mb : b∈(∅:Finset O)∪Y := by simp [Y]
  have mt : t∈(∅:Finset O)∪Y := by simp [Y]
  have U : Triple ρ (f a) (f b) (f t) :=
    ⟨F.1.2.1.1 ma mb T.1,F.1.2.1.1 mb mt T.2.1,
      (F.1.2.2 _ ma _ mb).2 T.2.2.1,(F.1.2.2 _ mb _ mt).2 T.2.2.2⟩
  exact (fb a (by simp [Y])).not_ge (secondEps_le_triple_source hρ H J U)

/-- If that triple lies in the second-epsilon component, its top is
necessarily the exact wall, and the triple itself is its finite witness. -/
theorem secondEps_triple_exact {ρ d e a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (T : Triple ρ a b t) (reach : rel1 ρ e t) :
    IsLh (rel1 ρ) e t ∧ RelWitnessed ρ t ∧ IsLeast {z : O | RelativeChainTop ρ 1 z} t := by
  have R := secondEps_le_reach_bound_of_triple hρ H J T
  have least : IsLeast {z : O | RelativeChainTop ρ 1 z} t := by
    refine ⟨(chainTop_one_iff hρ.pos).2 ⟨a,b,T⟩,?_⟩
    intro z F
    obtain ⟨x,y,Z⟩ := (chainTop_one_iff hρ.pos).1 F
    exact secondEps_le_reach_bound_of_triple hρ H J Z _ reach
  let Y : Finset O := {a,b,t}
  refine ⟨⟨reach,R⟩,⟨Y,triple_diagram_closed hρ H J T,by simp [Y],?_,?_⟩,least⟩
  · intro z zm
    rcases (show z=a ∨ z=b ∨ z=t by simpa [Y] using zm) with rfl|rfl|rfl
    · exact (T.1.trans T.2.1).le
    · exact T.2.1.le
    · exact le_rfl
  · intro f F
    have ma : a∈Y := by simp [Y]
    have mb : b∈Y := by simp [Y]
    have mt : t∈Y := by simp [Y]
    exact least.2 ((chainTop_one_iff hρ.pos).2 ⟨f a,f b,
      F.2.1.1 ma mb T.1,F.2.1.1 mb mt T.2.1,(F.2.2 _ ma _ mb).2 T.2.2.1,
      (F.2.2 _ mb _ mt).2 T.2.2.2⟩)

theorem eps_last_opow_eq {ρ e : O} (hρ : AddIndec ρ) (re : ρ<e) (ep : (ω:O)^e=e)
    {q β : O} (E : e=ρ*(q+(ω:O)^β)) : β=e := by
  have le : β≤e := calc
    β≤(ω:O)^β := right_le_opow _ one_lt_omega0
    _≤q+(ω:O)^β := le_add_self
    _≤ρ*(q+(ω:O)^β) := by
      simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hρ.pos) (q+(ω:O)^β)
    _=e := E.symm
  refine le.antisymm (le_of_not_gt fun small=>?_)
  have qe : q<e := calc
    q<q+(ω:O)^β := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    _≤ρ*(q+(ω:O)^β) := by
      simpa using mul_le_mul_left (Order.one_le_iff_pos.2 hρ.pos) (q+(ω:O)^β)
    _=e := E.symm
  exact (eps_mul_lt ep re (eps_add_lt ep qe (eps_opow_lt ep small))).ne E.symm

theorem secondEps_data_of_hosted_triple {ρ d e a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (T : Triple ρ a b t) (reach : rel1 ρ e t) :
    RecData ρ e := by
  obtain ⟨W,cert,least⟩ := secondEps_triple_exact hρ H J T reach
  have M := (secondEps_long hρ H J).1
  have E := relRoot_eq_of_first hρ.pos reach
  have root : relRoot ρ e=e := le_antisymm (rel1_le (relRoot_reaches _ _))
    (le_of_not_gt (fun lt=>M _ lt (relRoot_reaches _ _)))
  have absorb := least_chain_target_absorbs_root hρ.pos least
  rw [←E,root] at absorb
  obtain ⟨K,eq⟩ := kappa_at_secondEps hρ H J
  have W' : IsLh (rel1 ρ) (relKappa ρ e) t := eq.symm ▸ W
  have wall := relLh_eq_of_isLh W'
  have only {q β : O} (E : e=ρ*(q+(ω:O)^β)) : β=e := eps_last_opow_eq hρ (H.1.trans J.1) J.2.1 E
  refine ⟨K,W'.boundedReach (rel1_laws hρ.pos),wall.symm ▸ cert,?_,?_⟩
  · intro q β bp X
    rw [only X,wall,eq,absorb]
  · intro β X
    rw [only (q:=0) (β:=β) (by simpa using X),wall,eq,absorb]

/-- Once that exception has a real triple witness, no further
bookkeeping is required to run the recurrence up to the next epsilon. -/
theorem thirdEps_data_below_of_second_host {ρ d e j i a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e j)
    (T : Triple ρ a b t) (reach : rel1 ρ e t) (ij : i<j) : RecData ρ i := by
  apply master_with_witnessed_exceptions hρ
  intro n ni fixed
  have ⟨rn,ne⟩ := fixed_index_is_later_epsilon hρ fixed
  rcases lt_trichotomy n e with lt|eq|gt
  · exact secondEps_data_below hρ H J lt
  · exact eq.symm ▸ secondEps_data_of_hosted_triple hρ H J T reach
  · exact (K.2.2 n gt (ni.trans_lt ij) ne).elim

#print axioms secondEps_le_reach_bound_of_triple
#print axioms secondEps_triple_exact
#print axioms secondEps_data_of_hosted_triple
#print axioms thirdEps_data_below_of_second_host
end LogicUnity.CrossRepo.DotRelativeTripleExceptional
