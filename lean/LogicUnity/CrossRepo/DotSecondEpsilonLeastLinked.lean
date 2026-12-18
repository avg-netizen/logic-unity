import LogicUnity.CrossRepo.DotSecondEpsilonTailBound

namespace LogicUnity.CrossRepo.DotSecondEpsilonLeastLinked
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le_rel1)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeRowTwoSkeleton RelativeRowTwoReach RelativeRowTwoMSL
open RelativeKappaWallRecurrence RelativeBelowEpsilon
open DotSecondEpsilonLong DotSecondEpsilonGrid DotSecondEpsilonRail DotSecondEpsilonPair DotRelativeGridDerivative
open DotSecondEpsilonLinkedPairBarrier DotSecondEpsilonTailBound DotRelativePartialReach
open DotRelativeWitnessedRecurrence DotRelativeSecondEpsilonTriple DotRelativeTripleExceptional

theorem least_linked_bound {ρ d e a b c t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (P : LinkedPairs ρ a b c t) :
    e*(ω+1)+d*(ω+1)≤t := by
  let S := e*ω
  let T := e*(ω+1)
  let V := d*(ω+1)
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have M := (secondEps_long hρ H J).1
  have Small := secondEps_smallIntervals hρ H J
  have TD : e∣T := dvd_mul_right _ _
  have vE : V<e := eps_mul_lt J.2.1 J.1 (by
    have dd := p.trans H.1
    have oo : ω<d := by
      have V := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (DotAnswerCoreWall.admissible_epsilon H.2.1).1
      simpa only [Ordinal.opow_one,H.2.1] using V
    exact (eps_isSuccLimit J.2.1).add_one_lt (oo.trans J.1))
  by_contra! bad
  have tx : t<T+e := bad.trans ((add_lt_add_iff_left T).2 vE)
  have aD : e∣a := by
    by_contra nd
    let l := e*(a/e)
    have lD : e∣l := ⟨_,rfl⟩
    have la : l<a := (Ordinal.mul_div_le a e).lt_of_ne (fun eq=>nd (eq ▸ lD))
    have al : a<l+e := by
      change a<e*(a/e)+e
      conv_lhs => rw [←Ordinal.div_add_mod a e]
      exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt a e0.ne')
    have tl : t<l+e := by
      by_contra! ge
      exact nd (dvd1_of_shift p e0 M Small (dvd_add lD (dvd_refl e))
        (relative_first_between al.le ge P.link))
    have E (z : O) (lz : l≤z) : l+(z-l)=z := Ordinal.add_sub_cancel_of_le lz
    have lb := la.le.trans P.ab.le
    have lc := lb.trans P.bc.le
    have lt := lc.trans P.ct.le
    have at0 : 0<a-l := (add_lt_add_iff_left l).1 (by rwa [add_zero,E a la.le])
    have ab : a-l<b-l := (add_lt_add_iff_left l).1 (by rw [E a la.le,E b lb]; exact P.ab)
    have bc : b-l<c-l := (add_lt_add_iff_left l).1 (by rw [E b lb,E c lc]; exact P.bc)
    have ct : c-l<t-l := (add_lt_add_iff_left l).1 (by rw [E c lc,E t lt]; exact P.ct)
    have te := (add_lt_add_iff_left l).1 ((E t lt).trans_lt tl)
    have G : LinkedPairs ρ (a-l) (b-l) (c-l) (t-l) := ⟨ab,bc,ct,
      (Small.shift l lD _ _ at0 ab.le (bc.trans (ct.trans te)).le).2.1
        (by rw [E a la.le,E b lb]; exact P.first),
      (Small.shift l lD _ _ (at0.trans (ab.trans bc)) ct.le te.le).2.1
        (by rw [E c lc,E t lt]; exact P.second),
      (Small.shift l lD _ _ at0 (ab.trans (bc.trans ct)).le te.le).1.1
        (by rw [E a la.le,E t lt]; exact P.link)⟩
    exact te.not_ge (no_linked_pairs_below_second hρ H J G)
  have lim := strict_grid_source_limit p e0 M Small aD P.ab P.first
  have aS : a=S := by
    rcases lt_trichotomy a S with sl|eq|gt
    · have q := (Ordinal.lt_mul_iff_div_lt e0.ne').1 sl
      obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 q
      rw [en] at lim
      cases n with
      | zero => exact (lim.ne_bot rfl).elim
      | succ n =>
        have z : (n:O)<(n.succ:O) := by rw [Nat.cast_succ]; exact lt_add_one _
        have g := lim.add_one_lt z
        rw [Nat.cast_succ] at g
        exact ((lt_irrefl _) g).elim
    · exact eq
    · have up := le_mul_of_dvd_lt_add aD ((P.ab.trans (P.bc.trans P.ct)).trans tx)
      have ge : T≤a := (mul_add_one _ _).trans_le (next_multiple_le aD gt)
      have ae : a=T := up.antisymm ge
      rw [ae,Ordinal.mul_div_cancel _ e0.ne'] at lim
      exact (lt_irrefl _ (lim.add_one_lt (lt_add_one ω))).elim
  have r : rel2 ρ S b := aS ▸ P.first
  have bD := dvd2_of_noAcross e0 Small aD P.first
  have sb : S<b := aS ▸ P.ab
  have bT : b=T := ((secondEps_omega_pair_exact hρ H J).2 r).antisymm
      ((mul_add_one _ _).trans_le (next_multiple_le bD sb))
  have cT : T<c := bT ▸ P.bc
  have tT := cT.trans P.ct
  have cE := Ordinal.add_sub_cancel_of_le cT.le
  have tE := Ordinal.add_sub_cancel_of_le tT.le
  have cp : 0<c-T := (add_lt_add_iff_left T).1 (by rwa [add_zero,cE])
  have ct : c-T<t-T := (add_lt_add_iff_left T).1 (by rw [cE,tE]; exact P.ct)
  have s := (na_shift p ((secondEps_divisible hρ H J).trans TD)
    (no_cross_after_secondEps_first_pair hρ H J) (t-T) (c-T) cp).2.1
    (by rw [cE,tE]; exact P.second)
  have lb := (DotRelativeFirstPairResolved.firstPair_nextEps hρ H).2 _ _ ⟨ct,s⟩
  exact bad.not_ge (((add_le_add_iff_left T).2 lb.2).trans_eq tE)

/-- The sharp-tail equality case reduces to one concrete reach test.
If the second epsilon reaches the specified endpoint, the linked
diagram is itself a finite witness for its actual full wall. -/
theorem witnessed_wall_of_sharp_tail_reach {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e)
    (R : rel1 ρ e (e*(ω+1)+d*(ω+1))) :
    IsLh (rel1 ρ) e (e*(ω+1)+d*(ω+1)) ∧ RelWitnessed ρ (e*(ω+1)+d*(ω+1)) := by
  let S := e*ω
  let T := e*(ω+1)
  let U := d*ω
  let V := d*(ω+1)
  let B := T+V
  let Y : Finset O := {S,T,T+U,B}
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have d0 := p.trans H.1
  have D := secondEps_divisible hρ H J
  have Sd : e∣S := dvd_mul_right _ _
  have Td : e∣T := dvd_mul_right _ _
  have Small := secondEps_smallIntervals hρ H J
  have P := secondEps_omega_pair hρ H J
  have Q := (DotRelativeFirstPairResolved.firstPair_nextEps hρ H).1
  have us : 0<U := mul_pos d0 omega0_pos
  have q := (na_shift p (D.trans Td) (no_cross_after_secondEps_first_pair hρ H J) V U us).2.2 Q.2
  have ST : S<B := P.1.trans_le le_self_add
  have ES : e≤S := by
    change e≤e*ω
    nth_rw 1 [←mul_one e]
    exact mul_le_mul_right one_lt_omega0.le _
  have link := reach_up_to_any_endpoint p D R (ES.trans_lt ST) Small ES ST.le Sd (omega_grid_min2 hρ H J)
  have μ : T+U<B := (add_lt_add_iff_left T).2 Q.1
  have Ys : S∈Y := by simp [Y]
  have Yt : T∈Y := by simp [Y]
  have Yu : T+U∈Y := by simp [Y]
  have Yb : B∈Y := by simp [Y]
  refine ⟨⟨R,secondEps_row_one_bound_sharp_tail hρ H J⟩,⟨Y,?_,Yb,?_,?_⟩⟩
  · apply (lemma_2_2_3_f0 p).2
    intro z zm
    have d : ρ∣z := by
      rcases (show z=S ∨ z=T ∨ z=T+U ∨ z=B by simpa [Y] using zm) with rfl|rfl|rfl|rfl
      · exact D.trans Sd
      · exact D.trans Td
      · exact DotAnswerCoreWall.proper_rel1_dvd p μ (rel2_le_rel1 q)
      · exact strict_rel2_target_dvd p μ q
    rwa [(fOp_zero_eq_self_iff_dvd p).2 d]
  · intro z zm
    rcases (show z=S ∨ z=T ∨ z=T+U ∨ z=B by simpa [Y] using zm) with rfl|rfl|rfl|rfl
    · exact ST.le
    · exact le_self_add
    · exact μ.le
    · exact le_rfl
  · intro f F
    have A : LinkedPairs ρ (f S) (f T) (f (T+U)) (f B) :=
      ⟨F.2.1.1 Ys Yt P.1,F.2.1.1 Yt Yu (lt_add_of_pos_right _ us),F.2.1.1 Yu Yb μ,
        (F.2.2 _ Ys _ Yt).2 P.2,(F.2.2 _ Yu _ Yb).2 q,(F.2.2 _ Ys _ Yb).1 link⟩
    exact least_linked_bound hρ H J A

/-- The exact reach test supplies the missing recurrence datum
at the exception, so a proof of that one reach advances the model. -/
theorem data_of_sharp_tail_reach {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e)
    (R : rel1 ρ e (e*(ω+1)+d*(ω+1))) : RecData ρ e := by
  let L := e*(ω+1)+d*(ω+1)
  have ⟨W,C⟩ := witnessed_wall_of_sharp_tail_reach hρ H J R
  obtain ⟨K,fix⟩ := kappa_at_secondEps hρ H J
  have W' : IsLh (rel1 ρ) (relKappa ρ e) L := fix.symm ▸ W
  have eq := relLh_eq_of_isLh W'
  have oneω : (1:O)+ω=ω := (show IsPrincipal (·+·) (ω:O) from by
    simpa using Ordinal.isPrincipal_add_omega0_opow (1:O)).add_eq_right one_lt_omega0
  have absorbT : e+e*(ω+1)=e*(ω+1) := by
    conv_lhs => lhs; rw [←mul_one e]
    rw [←mul_add,←add_assoc,oneω]
  have absorb : e+L=L := by change e+(e*(ω+1)+d*(ω+1))=_; rw [←add_assoc,absorbT]
  have only {q β : O} (E : e=ρ*(q+(ω:O)^β)) : β=e :=
    eps_last_opow_eq hρ (H.1.trans J.1) J.2.1 E
  refine ⟨K,W'.boundedReach (DotAnswerCoreWall.rel1_laws hρ.pos),eq.symm ▸ C,?_,?_⟩
  · intro q β _ E
    rw [only E,eq,fix,absorb]
  · intro β E
    rw [only (q:=0) (β:=β) (by simpa using E),eq,fix,absorb]

/-- Conditional third-epsilon window: the single concrete sharp-tail
reach replaces all missing witness hypotheses on this interval. -/
theorem thirdEps_window_of_sharp_tail_reach {ρ d e t i : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t)
    (reach : rel1 ρ e (e*(ω+1)+d*(ω+1))) (it : i<t) : RecData ρ i := by
  apply master_with_witnessed_exceptions hρ
  intro n ni fixed
  have ⟨rn,ne⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon hρ fixed
  rcases lt_trichotomy n e with lt|eq|gt
  · exact DotRelativeSecondEpsilon.secondEps_data_below hρ H J lt
  · exact eq.symm ▸ data_of_sharp_tail_reach hρ H J reach
  · exact (K.2.2 n gt (ni.trans_lt it) ne).elim

#print axioms least_linked_bound
#print axioms witnessed_wall_of_sharp_tail_reach
#print axioms data_of_sharp_tail_reach
#print axioms thirdEps_window_of_sharp_tail_reach
end LogicUnity.CrossRepo.DotSecondEpsilonLeastLinked
