import LogicUnity.CrossRepo.DotSecondEpsilonRail

namespace LogicUnity.CrossRepo.DotSecondEpsilonPull
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel1_spec rel2_spec Cover Pull Cof Up)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton
open RelativeRowTwoLaws RelativeRowTwoReach
open DotRelativeTripleWall DotRelativeSecondEpsilon DotRelativeSecondEpsilonTriple DotSecondEpsilonLong
open DotSecondEpsilonGrid DotSecondEpsilonRail

theorem positive_grid_between {e u : O} (e0 : 0<e) (uS : u<e*ω) :
    ∃ n : ℕ, 0<n ∧ u<e*(n:O) ∧ e*(n:O)+e<e*ω := by
  have q := (Ordinal.lt_mul_iff_div_lt e0.ne').1 uS
  obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 q
  refine ⟨k+1,k.succ_pos,?_,?_⟩
  · apply (Ordinal.lt_mul_iff_div_lt e0.ne').2
    rw [ke,Nat.cast_succ]
    exact lt_add_one _
  · rw [←mul_add_one]
    apply (Ordinal.isNormal_mul_right e0).strictMono
    exact Ordinal.lt_omega0.2 ⟨k+2,by push_cast; rw [add_assoc]; norm_num⟩

/-- The first limit grid at the second epsilon has the full downstream
demand of the next cell. The Down witness uses positive finite rails;
it does not assume there are no internal proper second edges. -/
theorem secondEps_omega_pull {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    Pull ρ (rel1 ρ) (rel2 ρ) (e*ω) (e*ω+e)
      (fun y z=>rel1 ρ y (e*ω+e) → rel1 ρ z (e*ω)) := by
  let S := e*ω
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have S0 : 0<S := mul_pos e0 omega0_pos
  have E := secondEps_divisible hρ H J
  have T := secondEps_smallIntervals hρ H J
  have M := (secondEps_long hρ H J).1
  have Sd : e∣S := dvd_mul_right _ _
  have sd := E.trans Sd
  intro X Y hx hy cl
  obtain ⟨X0,Y0⟩ := relative_split_tail_closed p sd cl
  have Xeq : ((↑(X∪Y):Set O) ∩ Set.Iio S)=(↑X:Set O) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_Iio,Finset.mem_coe,Finset.mem_union]
    exact ⟨fun ⟨m,lt⟩=>m.elim id (fun y=>((hy z y).1.not_gt lt).elim),fun m=>⟨Or.inl m,hx z m⟩⟩
  have Yeq : ((↑(X∪Y):Set O) ∩ Set.Ici S)=(↑Y:Set O) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_Ici,Finset.mem_coe,Finset.mem_union]
    exact ⟨fun ⟨m,ge⟩=>m.elim (fun x=>((hx z x).not_ge ge).elim) id,fun m=>⟨Or.inr m,(hy z m).1⟩⟩
  obtain ⟨n,n0,nX,nS⟩ := positive_grid_between e0 ((Finset.sup_lt_iff S0).2 hx)
  let c : O := e*(n:O)
  have cD : e∣c := ⟨_,rfl⟩
  have cd := E.trans cD
  have rail := secondEps_rail hρ H J n n0
  let g (y : O) := c+(y-S)
  have eq (y : O) (ym : y∈Y) : S+(y-S)=y := Ordinal.add_sub_cancel_of_le (hy y ym).1
  have w (y : O) (ym : y∈Y) : y-S<e := (add_lt_add_iff_left S).1 ((eq y ym).trans_lt (hy y ym).2)
  have geo : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g := by
    refine ⟨Yeq ▸ Y0,⟨?_,?_⟩,?_⟩
    · intro a am b bm ab
      apply (add_lt_add_iff_left c).2 ((add_lt_add_iff_left S).1 _)
      rwa [eq a am,eq b bm]
    · intro a am b bm i _
      have fA : fOp ρ i a=S+fOp ρ i (a-S) := by
        conv_lhs => rw [←eq a am]
        exact relative_fOp_shift_grid p sd _ _
      rw [fA,show fOp ρ i (g a)=c+fOp ρ i (a-S) from relative_fOp_shift_grid p cd _ _,
        show g b=c+(b-S) from rfl,add_right_inj]
      exact ⟨fun h=>add_left_cancel (h.trans (eq b bm).symm),fun h=>(congrArg (S+·) h).trans (eq b bm)⟩
    · intro a am b bm
      have am : a∈Y := am
      have bm : b∈Y := bm
      rcases le_or_gt a b with ab|ba
      · have Δ : a-S≤b-S := (add_le_add_iff_left S).1 (by rwa [eq a am,eq b bm])
        rcases eq_or_lt_of_le (hy a am).1 with aS|aS
        · have G : g a=c := by change c+(a-S)=c; rw [←aS,Ordinal.sub_self,add_zero]
          constructor
          · intro _
            rw [G]
            exact relative_first_between le_self_add
              ((((add_lt_add_iff_left c).2 (w b bm)).trans nS).le) rail
          · intro r
            have Bs : b=S := by
              by_contra! n
              have SB : S<b := (hy b bm).1.lt_of_ne n.symm
              exact T.noAcross S Sd a aS.ge b SB (hy b bm).2 r
            have ab : a=b := aS.symm.trans Bs.symm
            rw [ab]; exact rel2_refl _ _
        · have a0 : 0<a-S := (add_lt_add_iff_left S).1 (by rwa [add_zero,eq a am])
          have P := T.shift S Sd _ _ a0 Δ (w b bm).le
          have Q := T.shift c cD _ _ a0 Δ (w b bm).le
          rw [eq a am,eq b bm] at P
          exact ⟨fun r=>Q.1.2 (P.1.1 r),fun r=>Q.2.2 (P.2.1 r)⟩
      · exact ⟨fun r=>(ba.not_ge (rel1_le r)).elim,fun r=>(ba.not_ge (rel2_le r)).elim⟩
  have bnd (y : O) (ym : y∈Y) : g y<S := ((add_lt_add_iff_left c).2 (w y ym)).trans nS
  have xx (x : O) (xm : x∈X) : x<c := (Finset.le_sup (f:=id) xm).trans_lt nX
  have no2 : ∀ x∈(↑X:Set O), ∀ y∈(↑Y:Set O), ¬rel2 ρ x y := by
    intro x xm y ym r
    rcases (hy y ym).1.lt_or_eq with ys|ys
    · exact T.noAcross S Sd x (hx x xm).le y ys (hy y ym).2 r
    · exact omega_grid_min2 hρ H J x (hx x xm) (ys.symm ▸ r)
  have G := pad_cover p cd (X:=↑X) (Y:=↑Y) xx (fun y ym=>(hy y ym).1)
    (nS.le.trans' (le_self_add : c≤c+e)) (Xeq ▸ X0) geo (fun _ _=>le_self_add) bnd no2
  let f (z : O) := if z<S then z else g z
  have fy (y : O) (ym : y∈Y) : f y=g y := if_neg (hy y ym).1.not_gt
  refine ⟨f,⟨?_,fun x xm=>if_pos (hx x xm)⟩,?_,?_,?_⟩
  · rw [Finset.coe_union]; exact G
  · intro x xm y ym
    exact (xx x xm).trans_le ((le_self_add : c≤g y).trans_eq (fy y ym).symm)
  · intro y ym
    exact (fy y ym).trans_lt (bnd y ym)
  · intro y ym r
    have YD := dvd1_of_shift p e0 M T (dvd_add Sd (dvd_refl e)) r
    have yS : y=S := le_antisymm (le_mul_of_dvd_lt_add YD (hy y ym).2) (hy y ym).1
    rw [fy y ym]
    change rel1 ρ (c+(y-S)) S
    rw [yS,Ordinal.sub_self,add_zero]
    exact rail

theorem secondEps_omega_front {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    rel1 ρ (e*ω) (e*ω+e) := by
  refine rel1_spec.2 ⟨le_self_add,?_⟩
  intro X Y hx hy cl
  obtain ⟨f,F,o,b,_⟩ := secondEps_omega_pull hρ H J X Y hx hy cl
  exact ⟨f,F,o,b,fun _ _=>trivial⟩

#print axioms secondEps_omega_pull
#print axioms secondEps_omega_front
end LogicUnity.CrossRepo.DotSecondEpsilonPull
