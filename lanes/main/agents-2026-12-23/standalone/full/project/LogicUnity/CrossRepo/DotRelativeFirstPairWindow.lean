-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairWindow; 221 of 242 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPairBoundary
import LogicUnity.CrossRepo.DotRelativeFirstPairSuppliers

/-! # DotRelativeFirstPairWindow

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairWindow:
`firstPair_from_below`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairWindow

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel2_le rel1_spec rel2_spec rel1_le Cover Pull Cof Up)

open DotRelativeNoCrossShift DotRelativeFirstPair DotRelativeFirstPairUp

open DotRelativeFirstPairBoundary DotRelativeFirstPairSuppliers

open RnKappaIndex (Min1)

open DotWilkenHeight

open RnCarlson2016Part1Sec2

private theorem cofinal_first {ρ S : O} (L : Order.IsSuccLimit S)
    {X Y : Finset O} {x y : O} (xM : x∈X) (yM : y∈Y) (xS : x<S)
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y S) (r : rel1 ρ x y) : rel1 ρ x S := by
  apply relative_first_limit L xS
  intro c xc cS
  obtain ⟨g,gC,gB⟩ := C c cS
  have h := (gC.1.2.2 x (Finset.mem_union_left _ xM) y (Finset.mem_union_right _ yM)).1 r
  rw [gC.2 x xM] at h
  exact relative_first_between xc (gB y yM).1.le h

theorem window_down {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (diag : DiagonalBelow ρ (d*(ω+1)))
    (rail : ∀ n : ℕ, 0<n → rel1 ρ (d*(n:O)) (d*ω)) :
    Pull ρ (rel1 ρ) (rel2 ρ) (d*ω) (d*(ω+1))
      (fun y z=>rel1 ρ y (d*(ω+1)) → rel1 ρ z (d*ω)) := by
  classical
  let S := d*ω
  let T := d*(ω+1)
  have te : T=S+d := by simp [T,S,mul_add]
  have sd : ρ∣S := D.trans (dvd_mul_right _ _)
  have sT : S<T := te.symm ▸ lt_add_of_pos_right _ d0
  intro X Y hx hy cl
  obtain ⟨n,n0,top⟩ : ∃ n : ℕ,0<n ∧ ∀ x∈X,x<d*(n:O) := by
    by_cases ne : X.Nonempty
    · let z := X.max' ne
      have zS : z<S := hx _ (Finset.max'_mem _ _)
      have q : z/d<ω := (Ordinal.lt_mul_iff_div_lt d0.ne').1 zS
      obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 q
      have ze : z<d*(Nat.succ k:O) := (Ordinal.lt_mul_iff_div_lt d0.ne').2
        (by rw [ke]; simp)
      exact ⟨k+1,Nat.zero_lt_succ _,fun x h=>(Finset.le_max' _ _ h).trans_lt ze⟩
    · exact ⟨1,by decide,fun x hx=>False.elim (ne ⟨x,hx⟩)⟩
  let C := d*(n:O)
  have cd : ρ∣C := D.trans (dvd_mul_right _ _)
  have cS : C<S := ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2 (Ordinal.lt_omega0.2 ⟨n,rfl⟩)
  have c1 : rel1 ρ C S := rail n n0
  have endC : C+d≤S := by
    rw [←mul_add_one]
    exact mul_le_mul_right ((Ordinal.lt_omega0.2 ⟨n+1,by simp⟩).le) _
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
    exact ((add_lt_add_iff_left C).2 (wy y yM)).trans_le endC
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
        exact relative_first_between ((top x mx).le.trans (fc y my)) (fs y my).le
          (relative_first_between (hx x mx).le (hy y my).1 r)
      · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans (rel1_le r)))
      · by_cases e : x=S
        · have ex : f x=C := by rw [fy x mx,e,Ordinal.sub_self,add_zero]
          rw [ex]
          exact relative_first_between (fc y my) (fs y my).le c1
        · have ap : 0<x-S := (add_lt_add_iff_left S).1 (by rw [uy x mx,add_zero]; exact (hy x mx).1.lt_of_ne (Ne.symm e))
          have lessS : S+(y-S)<T := (uy y my).trans_lt (hy y my).2
          have lessC : C+(y-S)<T := ((add_lt_add_iff_left C).2 (wy y my)).trans_le endC |>.trans sT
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
  · intro y ym r
    have eq : y=S := by
      by_contra ne
      have ap : 0<y-S := (add_lt_add_iff_left S).1 (by rw [uy y ym,add_zero]; exact (hy y ym).1.lt_of_ne (Ne.symm ne))
      have rr := first_shift_under_diag p sd d (y-S) ap (te ▸ diag)
      exact M _ (wy y ym) (rr.mp (by rwa [uy y ym,←te]))
    rw [fy y ym,eq,Ordinal.sub_self,add_zero]
    exact c1

theorem window_up {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (diag : DiagonalBelow ρ (d*(ω+1)))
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
      have lmt : S+g y<T := by rw [←fy y ym]; exact ft y ym
      exact (first_shift_under_diag p sd _ _ (zero_le.trans_lt (gB x xm).1)
        (fun x y xy h=>diag x y xy (h.trans lmt))).2 ((G.2.2 x xm y ym).1 r)
  · intro r
    rcases (rel2_le r).lt_or_eq with lt|rfl
    · exact (diag x y lt ((bnd y ym).trans sT) r).elim
    · exact rel2_refl _ _

/-- The exact least target and the actual witness from below-d supplies.
No full small-block recurrence or relative-to-relative order reduction. -/
theorem firstPair_from_below {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d) (short : ShortBefore ρ d) (wits : WitnessesCofinal ρ d)
    (two : rel1 ρ d (d+d)) (L : Order.IsSuccLimit (d*ω)) (locals : EmptyLocalCopies ρ d) :
    ProperPair ρ (d*ω) (d*(ω+1)) ∧ ∀ a b, ProperPair ρ a b → d*(ω+1)≤b := by
  have st : d*ω<d*(ω+1) := by rw [mul_add_one]; exact lt_add_of_pos_right _ d0
  have diag := no_pair_before_firstTarget p d0 D M short wits
  have rail := firstRow_rail_of_two p d0 D (fun x y xy ys=>diag x y xy (ys.trans st)) two
  have rootS : rel1 ρ d (d*ω) := by simpa using rail 1 (by decide)
  have down := window_down p d0 D M diag rail
  have front : rel1 ρ (d*ω) (d*(ω+1)) := by
    refine rel1_spec.2 ⟨st.le,?_⟩
    intro X Y hx hy cl
    obtain ⟨f,C,o,l,_⟩ := down X Y hx hy cl
    exact ⟨f,C,o,l,fun _ _=>trivial⟩
  exact ⟨⟨st,rel2_spec.2 ⟨st.le,window_up p d0 D diag L rootS front locals,down⟩⟩,
    fun a b r=>le_of_not_gt (fun h=>diag a b r.1 h r.2)⟩

end LogicUnity.CrossRepo.DotRelativeFirstPairWindow
