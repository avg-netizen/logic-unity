import LogicUnity.CrossRepo.DotSecondEpsilonPull
import LogicUnity.CrossRepo.DotRelativeFirstPairUp

namespace LogicUnity.CrossRepo.DotSecondEpsilonPair
open Ordinal Classical
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel2_spec Cover Cof Up)
open DotRelativeFirstPairUp RnCarlson2016Part1Sec2
open RnKappaIndex DotWilkenHeight RelativeMinShift RelativeKappaWallRecurrence RelativeBelowEpsilon 
open RelativeRowTwoSkeleton RelativeRowTwoSmallIntervals RelativeRowTwoLaws
open DotSecondEpsilonLong DotSecondEpsilonGrid DotSecondEpsilonRail DotSecondEpsilonPull

private theorem cofinal_first {ρ S : O} (L : Order.IsSuccLimit S)
    {X Y : Finset O} {x y : O} (xM : x∈X) (yM : y∈Y) (xS : x<S)
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y S) (r : rel1 ρ x y) : rel1 ρ x S := by
  apply relative_first_limit L xS
  intro c xc cS
  obtain ⟨g,gC,gB⟩ := C c cS
  have h := (gC.1.2.2 x (Finset.mem_union_left _ xM) y (Finset.mem_union_right _ yM)).1 r
  rw [gC.2 x xM] at h
  exact relative_first_between xc (gB y yM).1.le h

/-- A kernel-facing direct proof of the upward clause uses only the
cofinally many copies below the first block (Carlson I 6.1),
not the general ν-block recurrence 8.6(14). -/
theorem omega_cell_up {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (B : RelSmallIntervals ρ d) (minS : Min2 ρ (d*ω))
    (L : Order.IsSuccLimit (d*ω))
    (reach : rel1 ρ d (d*ω)) (front : rel1 ρ (d*ω) (d*(ω+1)))
    (locals : EmptyLocalCopies ρ d) :
    Up ρ (rel1 ρ) (rel2 ρ) (d*ω) (d*(ω+1)) := by
  classical
  let S := d*ω
  let T := d*(ω+1)
  have E : T=S+d := by simp [T,S,mul_add]
  have dS : d<S := by
    nth_rw 1 [←mul_one d]
    exact ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 one_lt_omega0
  have sd : ρ∣S := D.trans (dvd_mul_right _ _)
  have sT : S<T := E.symm ▸ lt_add_of_pos_right _ d0
  intro X Y hx hy cx cy xy co u uT
  let localBound := u-S
  have ld : localBound<d := by
    by_cases uu : S≤u
    · apply (add_lt_add_iff_left S).1
      rwa [Ordinal.add_sub_cancel_of_le uu,←E]
    · rw [show localBound=0 from Ordinal.sub_eq_zero_iff_le.2 (le_of_lt (lt_of_not_ge uu))]
      exact d0
  obtain ⟨g,G,gB⟩ := internal_copies p d0 dS reach locals cy co localBound ld
  let f (z : O) := if z∈X then z else S+g z
  have fx (x : O) (m : x∈X) : f x=x := if_pos m
  have fy (y : O) (m : y∈Y) : f y=S+g y := if_neg (fun h=>(lt_irrefl y) (xy y h y m))
  have fs (y : O) (m : y∈Y) : S≤f y := by rw [fy y m]; exact le_self_add
  have ft (y : O) (m : y∈Y) : f y<T := by rw [fy y m,E]; exact (add_lt_add_iff_left S).2 (gB y m).2
  have fu (y : O) (m : y∈Y) : u<f y := by
    rw [fy y m]
    by_cases uu : S≤u
    · exact (Ordinal.add_sub_cancel_of_le uu).symm ▸ (add_lt_add_iff_left S).2 (gB y m).1
    · exact (lt_of_not_ge uu).trans_le le_self_add
  have cxy := lemma_2_2_4_union cx cy
  have CY : (↑(X∪Y):Set O)=(↑X:Set O)∪(↑Y:Set O) := by ext z; exact Finset.mem_union
  have bnd : ∀ z∈X∪Y,z<S := by
    intro z h
    exact (Finset.mem_union.mp h).elim (hx z) (hy z)
  have mono : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x xm y ym h
    rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
    · rwa [fx x xm,fx y ym]
    · rw [fx x xm]; exact (hx x xm).trans_le (fs y ym)
    · exact False.elim ((xy y ym x xm).not_ge h.le)
    · rw [fy x xm,fy y ym]; exact (add_lt_add_iff_left S).2 (G.2.1.1 xm ym h)
  have geom : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    refine lemma_2_4_3_imp_1 p (CY.symm ▸ cxy) mono (lemma_2_4_2_imp_3 p (CY.symm ▸ cxy) ?_)
    intro σ ξ σD xi zm
    rcases Finset.mem_union.mp zm with zm|zm
    · have sm : σ∈X := (lemma_2_2_3 p).mp cx σ ξ σD xi zm
      rw [fx _ zm,fx _ sm]
      exact ⟨rfl,σD⟩
    · have sm : σ∈Y := (lemma_2_2_3 p).mp cy σ ξ σD xi zm
      obtain ⟨eq,div⟩ := lemma_2_4_1_imp_2 p cy G.2.1 σ ξ σD xi zm
      rw [fy _ zm,fy _ sm,eq,add_assoc]
      exact ⟨rfl,dvd_add sd div⟩
  refine ⟨f,⟨⟨CY.symm ▸ cxy,geom,?_⟩,fx⟩,fun y ym=>⟨fu y ym,ft y ym⟩⟩
  intro x xm y ym
  refine ⟨?_,?_⟩
  · intro r
    rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
    · rwa [fx x xm,fx y ym]
    · have rS := cofinal_first L xm ym (hx x xm) co r
      rw [fx x xm]
      exact relative_first_between ((hx x xm).le.trans (fs y ym)) (ft y ym).le
        (relative_first_trans p rS front)
    · exact False.elim ((xy y ym x xm).not_ge (rel1_le r))
    · rw [fy x xm,fy y ym]
      exact (B.shift S ⟨ω,rfl⟩ _ _ (zero_le.trans_lt (gB x xm).1)
          (rel1_le ((G.2.2 x xm y ym).1 r)) (gB y ym).2.le).1.2
        ((G.2.2 x xm y ym).1 r)
  · intro r
    rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
    · rwa [fx x xm,fx y ym]
    · have into : rel2 ρ x S := by
        apply rel2_limit (hx x xm).le
        intro z zS
        obtain ⟨h,HH,hb⟩ := co z zS
        have R := (HH.1.2.2 x (Finset.mem_union_left _ xm) y (Finset.mem_union_right _ ym)).2 r
        rw [HH.2 x xm] at R
        exact ⟨h y,(hb y ym).1,(hb y ym).2,R⟩
      exact (minS x (hx x xm) into).elim
    · exact False.elim ((xy y ym x xm).not_ge (rel2_le r))
    · rw [fy x xm,fy y ym]
      have R := (G.2.2 x xm y ym).2 r
      exact (B.shift S ⟨ω,rfl⟩ _ _ (zero_le.trans_lt (gB x xm).1)
        (rel2_le R) (gB y ym).2.le).2.2 R

theorem secondEps_omega_pair {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    DotRelativeFirstPair.ProperPair ρ (e*ω) (e*(ω+1)) := by
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have D := secondEps_divisible hρ H J
  have T := secondEps_smallIntervals hρ H J
  have ⟨M,dbl⟩ := secondEps_long hρ H J
  have S := omega_grid_min2 hρ H J
  have rail : rel1 ρ e (e*ω) := by simpa using secondEps_rail hρ H J 1 (by decide)
  have front := secondEps_omega_front hρ H J
  have L := Ordinal.isSuccLimit_mul_right e0 Ordinal.isSuccLimit_omega0
  have locals : EmptyLocalCopies ρ e := by
    intro Y yB yC u ue
    obtain ⟨g,G,gB⟩ := copies_below_kappa p D M dbl yC yB ue
    exact ⟨g,⟨by simpa using G,by simp⟩,gB⟩
  have E : e*(ω+1)=e*ω+e := mul_add_one _ _
  have strict := (lt_add_of_pos_right (e*ω) e0).trans_eq E.symm
  refine ⟨strict,rel2_spec.2 ⟨strict.le,omega_cell_up p e0 D T S L rail (E.symm ▸ front) locals,?_⟩⟩
  rw [E]
  exact secondEps_omega_pull hρ H J

#print axioms omega_cell_up
#print axioms secondEps_omega_pair
end LogicUnity.CrossRepo.DotSecondEpsilonPair
