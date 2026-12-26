-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairInitial; 105 of 119 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeNoCrossShift

/-! # DotRelativeFirstPairInitial

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairInitial:
`firstRow_double`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairInitial

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel2_le rel1_spec rel2_spec rel1_le Cover Pull Cof Up)

open DotRelativeNoCrossShift DotWilkenHeight RelativeMinShift

open RnKappaIndex (Min1)

open RnCarlson2016Part1Sec2

theorem firstRow_double {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (diag : DiagonalBelow ρ (d+d))
    (supply : ∀ u<d, ∀ e<d, ∃ c,u<c ∧ ρ∣c ∧ c+e<d ∧ rel1 ρ c (c+e)) :
    rel1 ρ d (d+d) := by
  classical
  let S := d
  let T := S+d
  have te : T=S+d := rfl
  have sd : ρ∣S := D
  have sT : S<T := lt_add_of_pos_right _ d0
  refine rel1_spec.2 ⟨le_self_add,?_⟩
  intro X Y hx hy cl
  let e := Y.sup (fun y=>y-d)
  have ed : e<d := (Finset.sup_lt_iff d0).2 fun y ym=>by
    apply (add_lt_add_iff_left d).1
    rw [Ordinal.add_sub_cancel_of_le (hy y ym).1]
    exact (hy y ym).2
  have eY (y : O) (ym : y∈Y) : y-d≤e := Finset.le_sup (f:=fun z=>z-d) ym
  let u := X.sup id
  have ud : u<d := (Finset.sup_lt_iff d0).2 hx
  obtain ⟨C,uc,cd,ce,c1⟩ := supply u ud e ed
  have top (x : O) (xm : x∈X) : x<C := (Finset.le_sup (f:=id) xm).trans_lt uc
  have cS : C<S := le_self_add.trans_lt ce
  let f (z : O) := if z<S then z else C+(z-S)
  have fx (x : O) (xM : x∈X) : f x=x := if_pos (hx x xM)
  have fy (y : O) (yM : y∈Y) : f y=C+(y-S) := if_neg (hy y yM).1.not_gt
  have uy (y : O) (yM : y∈Y) : S+(y-S)=y := Ordinal.add_sub_cancel_of_le (hy y yM).1
  have wy (y : O) (yM : y∈Y) : y-S<d := by
    apply (add_lt_add_iff_left S).1
    rw [uy y yM,←te]
    exact (hy y yM).2
  have fc (y : O) (yM : y∈Y) : C≤f y := by rw [fy y yM]; exact le_self_add
  have fs (y : O) (yM : y∈Y) : f y<S := by
    rw [fy y yM]
    exact ((add_le_add_iff_left C).2 (eY y yM)).trans_lt ce
  have ff : ∀ z∈X∪Y, f z<T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · rw [fx z hz]; exact (hx z hz).trans sT
    · exact (fs z hz).trans sT
  have gg : ∀ z∈X∪Y, z<T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact (hx z hz).trans sT
    · exact (hy z hz).2
  have lowSrc (z : O) (lt : z<S) (i : O) (ip : i<ρ) : fOp ρ i z<S :=
    relative_fOp_below_grid p sd ip lt
  have geo (z : O) (zM : z∈Y) (i : O) :
      fOp ρ i z=S+fOp ρ i (z-S) ∧ fOp ρ i (f z)=C+fOp ρ i (z-S) := by
    constructor
    · conv_lhs => rw [←uy z zM]
      exact relative_fOp_shift_grid p sd _ _
    · rw [fy z zM,relative_fOp_shift_grid p cd]
  have strict : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x mx y my h
    rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
    · rwa [fx x mx,fx y my]
    · rw [fx x mx]; exact (top x mx).trans_le (fc y my)
    · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans h.le))
    · rw [fy x mx,fy y my]
      apply (add_lt_add_iff_left C).2 ((add_lt_add_iff_left S).1 _)
      rwa [uy x mx,uy y my]
  have embed : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    refine ⟨strict,?_⟩
    intro x mx y my i ip
    rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
    · rw [fx x mx,fx y my]
    · rw [fx x mx]
      exact iff_of_false ((lowSrc x (hx x mx) i ip).trans_le (hy y my).1).ne
        ((relative_fOp_below_grid p cd ip (top x mx)).trans_le (fc y my)).ne
    · rw [fx y my,(geo x mx i).1,(geo x mx i).2]
      exact iff_of_false (((hx y my).trans_le le_self_add).ne.symm)
        (((top y my).trans_le le_self_add).ne.symm)
    · rw [(geo x mx i).1,(geo x mx i).2,fy y my]
      conv_lhs => rhs; rw [←uy y my]
      simp only [add_right_inj]
  refine ⟨f,⟨⟨cl,embed,?_⟩,fx⟩,?_,fs,?_⟩
  · intro x mx y my
    refine ⟨?_,?_⟩
    · intro r
      rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
      · rwa [fx x mx,fx y my]
      · rw [fx x mx]
        exact (no_rel1_across_min1 M (hx x mx) (hy y my).1 r).elim
      · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans (rel1_le r)))
      · by_cases e : x=S
        · have ex : f x=C := by rw [fy x mx,e,Ordinal.sub_self,add_zero]
          rw [ex]
          exact relative_first_between (fc y my) (by
            rw [fy y my]; exact (add_le_add_iff_left C).2 (eY y my)) c1
        · have ap : 0<x-S := (add_lt_add_iff_left S).1 (by rw [uy x mx,add_zero]; exact (hy x mx).1.lt_of_ne (Ne.symm e))
          have lessS : S+(y-S)<T := (uy y my).trans_lt (hy y my).2
          have lessC : C+(y-S)<T := by rw [←fy y my]; exact (fs y my).trans sT
          have pair0 := (first_shift_under_diag p sd _ _ ap
            (fun x y xy h=>diag x y xy (h.trans lessS))).1 (by rwa [uy x mx,uy y my])
          rw [fy x mx,fy y my]
          exact (first_shift_under_diag p cd _ _ ap
            (fun x y xy h=>diag x y xy (h.trans lessC))).2 pair0
    · intro r
      rcases (DotAnswerCoreWall.rel2_le r).lt_or_eq with h|rfl
      · exact (diag x y h (gg y my) r).elim
      · exact rel2_refl _ _
  · intro x xm y ym
    exact (top x xm).trans_le (fc y ym)
  · intro _ _; trivial

end LogicUnity.CrossRepo.DotRelativeFirstPairInitial
