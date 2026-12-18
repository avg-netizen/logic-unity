import LogicUnity.CrossRepo.DotSecondEpsilonLong
import LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals

namespace LogicUnity.CrossRepo.DotSecondEpsilonGrid
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le_rel1)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton RelativeRowTwoSmallIntervals
open DotRelativeTripleWall DotRelativeSecondEpsilon DotRelativeSecondEpsilonTriple DotSecondEpsilonLong

theorem secondEps_divisible {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) : ρ∣e := by
  have S := secondEps_long hρ H J
  exact DotAnswerCoreWall.proper_rel1_dvd hρ.pos
    (lt_add_of_pos_right _ (hρ.pos.trans (H.1.trans J.1))) S.2

/-- The generalized recurrence supplies actual cofinal finite witnesses;
hence small intervals are certified on every multiple of the second
relative epsilon, not merely on its own first row-one component. -/
theorem secondEps_smallIntervals {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) : RelSmallIntervals ρ e := by
  have ⟨M,double⟩ := secondEps_long hρ H J
  have e0 := hρ.pos.trans (H.1.trans J.1)
  apply smallIntervals_of_witnesses hρ.pos (secondEps_divisible hρ H J) e0 M double
  intro u ue
  have i := (eps_isSuccLimit J.2.1).add_one_lt ue
  obtain ⟨K,B,W,_,_⟩ := secondEps_data_below hρ H J i
  exact ⟨relLh ρ (relKappa ρ (u+1)),
    (lt_add_one u).trans_le ((le_relKappa K).trans (relKappa_le_relLh hρ.pos B)),
    walls_lt_secondEps hρ H J i,W⟩

/-- A proper second-row source on this grid is at a positive limit cell.
A successor cell has no earlier grid source cofinal below its first point. -/
theorem strict_grid_source_limit {ρ e a b : O} (p : 0<ρ) (e0 : 0<e)
    (K : Min1 (rel1 ρ) e) (T : RelSmallIntervals ρ e)
    (ad : e∣a) (ab : a<b) (R : rel2 ρ a b) : Order.IsSuccLimit (a/e) := by
  have E : e*(a/e)=a := by
    obtain ⟨k,rfl⟩ := ad
    rw [Ordinal.mul_div_cancel _ e0.ne']
  rcases Ordinal.zero_or_succ_or_isSuccLimit (a/e) with z|⟨q,s⟩|L
  · rw [z,mul_zero] at E
    have eq : b=0 := rel1_zero_eq p (by simpa only [← E] using rel2_le_rel1 R)
    exact (ab.ne (E.symm.trans eq.symm)).elim
  · have aeq : a=e*(q+1) := E.symm.trans (congrArg (e*·) s.symm)
    have lo : e*q<a := aeq ▸ ((Ordinal.isNormal_mul_right e0).strictMono (lt_add_one q))
    obtain ⟨w,l,h,r⟩ := RelativeRowTwoLaws.rel2_strict_incoming p ab R lo
    obtain ⟨j,jw⟩ := dvd1_of_shift p e0 K T ad r
    have qj : q<j := ((Ordinal.isNormal_mul_right e0).strictMono.lt_iff_lt).1 (l.trans_eq jw)
    have jq : j<q+1 := ((Ordinal.isNormal_mul_right e0).strictMono.lt_iff_lt).1 (jw.symm.trans_lt (h.trans_eq aeq))
    exact ((Order.add_one_le_of_lt qj).not_gt jq).elim
  · exact L

/-- The second-epsilon grid is global for triples: an off-grid chain
cannot exit its cell on row one, and shifting the entire cell down
would give a forbidden triple below e. Both nonterminal vertices
therefore lie at positive limit-numbered grid points. -/
theorem triple_secondEps_limit_grid {ρ d e a b c : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (F : Triple ρ a b c) :
    e∣a ∧ e∣b ∧ e∣c ∧ Order.IsSuccLimit (a/e) ∧ Order.IsSuccLimit (b/e) := by
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have T := secondEps_smallIntervals hρ H J
  have M := (secondEps_long hρ H J).1
  have ad : e∣a := by
    by_contra nd
    let f := e*(a/e)
    have fD : e∣f := ⟨_,rfl⟩
    have fa : f<a := (Ordinal.mul_div_le a e).lt_of_ne (fun e=>nd (e ▸ fD))
    have an : a<f+e := by
      conv_lhs => rw [← Ordinal.div_add_mod a e]
      exact (add_lt_add_iff_left f).2 (Ordinal.mod_lt a e0.ne')
    have ac := relative_first_trans p (rel2_le_rel1 F.2.2.1) (rel2_le_rel1 F.2.2.2)
    have cn : c<f+e := by
      by_contra! N
      exact nd (dvd1_of_shift p e0 M T (dvd_add fD (dvd_refl e))
        (relative_first_between an.le N ac))
    have fB := fa.le.trans F.1.le
    have fC := fB.trans F.2.1.le
    have Q (x : O) (L : f≤x) : f+(x-f)=x := Ordinal.add_sub_cancel_of_le L
    have a0 : 0<a-f := (add_lt_add_iff_left f).1 (by rwa [add_zero,Q a fa.le])
    have ab := (add_lt_add_iff_left f).1 (by rw [Q a fa.le,Q b fB]; exact F.1 : f+(a-f)<f+(b-f))
    have bc := (add_lt_add_iff_left f).1 (by rw [Q b fB,Q c fC]; exact F.2.1 : f+(b-f)<f+(c-f))
    have ce : c-f<e := (add_lt_add_iff_left f).1 ((Q c fC).trans_lt cn)
    have r := (T.shift f fD _ _ a0 ab.le (bc.trans ce).le).2.1
      (by rw [Q a fa.le,Q b fB]; exact F.2.2.1)
    have s := (T.shift f fD _ _ (a0.trans ab) bc.le ce.le).2.1
      (by rw [Q b fB,Q c fC]; exact F.2.2.2)
    exact (secondEps_le_triple_source hρ H J ⟨ab,bc,r,s⟩).not_gt (ab.trans (bc.trans ce))
  have bd := dvd2_of_noAcross e0 T ad F.2.2.1
  have cd := dvd2_of_noAcross e0 T bd F.2.2.2
  exact ⟨ad,bd,cd,strict_grid_source_limit p e0 M T ad F.1 F.2.2.1,
    strict_grid_source_limit p e0 M T bd F.2.1 F.2.2.2⟩

#print axioms secondEps_smallIntervals
#print axioms strict_grid_source_limit
#print axioms triple_secondEps_limit_grid
end LogicUnity.CrossRepo.DotSecondEpsilonGrid
