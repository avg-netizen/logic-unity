import LogicUnity.CrossRepo.DotRelativeSecondEpsilonTriple

namespace LogicUnity.CrossRepo.DotSecondEpsilonLong
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel2_le rel1_spec rel1_le admissible_epsilon)
open RnCarlson2016Part1Sec2
open RnKappaIndex (Min1)
open DotWilkenHeight RelativeMinShift RelativeKappaWallRecurrence RelativeBelowEpsilon
open DotRelativeSecondEpsilon DotRelativeSecondEpsilonTriple

/-! Repeat the finite cover for the next long component without assuming
a diagonal past: translate both rows at actual minima. -/

theorem long_of_cofinal_minimum_reaches {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (M : Min1 (rel1 ρ) d)
    (supply : ∀ u<d, ∀ e<d, ∃ c,u<c ∧ ρ∣c ∧ Min1 (rel1 ρ) c ∧ c+e<d ∧ rel1 ρ c (c+e)) :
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
  obtain ⟨C,uc,cd,CM,ce,c1⟩ := supply u ud e ed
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
          have pair0 := (min1_shift p sd M (y-S) (x-S) ap).1.mp
            (by rwa [uy x mx,uy y my])
          rw [fy x mx,fy y my]
          exact (min1_shift p cd CM (y-S) (x-S) ap).1.mpr pair0
    · intro r
      rcases Finset.mem_union.mp mx with mx|mx <;> rcases Finset.mem_union.mp my with my|my
      · rwa [fx x mx,fx y my]
      · exact (no_rel2_across_min1 M (hx x mx) (hy y my).1 r).elim
      · exact False.elim ((hx y my).not_ge ((hy x mx).1.trans (DotAnswerCoreWall.rel2_le r)))
      · by_cases e : x=S
        · subst x
          have Y0 := rel2_eq_of_min1 p M r
          subst y
          exact rel2_refl _ _
        · have ap : 0<x-S := (add_lt_add_iff_left S).1
            (by rw [uy x mx,add_zero]; exact (hy x mx).1.lt_of_ne (Ne.symm e))
          have pair0 := (min1_shift p sd M (y-S) (x-S) ap).2.mp (by rwa [uy x mx,uy y my])
          rw [fy x mx,fy y my]
          exact (min1_shift p cd CM (y-S) (x-S) ap).2.mpr pair0
  · intro x xm y ym
    exact (top x xm).trans_le (fc y ym)
  · intro _ _; trivial



theorem secondEps_long {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    Min1 (rel1 ρ) e ∧ rel1 ρ e (e+e) := by
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  obtain ⟨E,fix⟩ := kappa_at_secondEps hρ H J
  have M : Min1 (rel1 ρ) e := fix ▸ relKappa_min1 E
  have D : ρ∣e := fix ▸ (relKappa_dvd_iff hρ _ E).2 (by
    obtain ⟨g,eq⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
    have g0 : g≤ρ := eq ▸ Ordinal.right_le_opow _ Ordinal.one_lt_omega0
    have addE : g+e=e := (J.2.1 ▸ Ordinal.isPrincipal_add_omega0_opow e).add_eq_right
      (g0.trans_lt (H.1.trans J.1))
    refine ⟨e,?_⟩
    conv_rhs => rw [←eq,←J.2.1,←Ordinal.opow_add,addE,J.2.1])
  refine ⟨M,long_of_cofinal_minimum_reaches p e0 D M ?_⟩
  intro u ue a ae
  let b := max u a+1
  let i := ρ*(ω:O)^b
  have bE : b<e := (eps_isSuccLimit J.2.1).add_one_lt (max_lt ue ae)
  have iE : i<e := eps_mul_lt J.2.1 (H.1.trans J.1) (eps_opow_lt J.2.1 bE)
  have B := secondEps_data_below hρ H J bE
  have I := secondEps_data_below hρ H J iE
  let c := relKappa ρ i
  have bI : b ≤ i := (Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans (by
    simpa using mul_le_mul_left (Order.one_le_iff_pos.2 p) ((ω:O)^b))
  have uc : u<c := (le_max_left _ _).trans_lt
    ((lt_add_one _).trans_le (bI.trans (le_relKappa I.1)))
  have aL := (le_max_right u a).trans ((lt_add_one _).le.trans
    ((le_relKappa B.1).trans (relKappa_le_relLh p B.2.1)))
  have wall := I.2.2.2.2 b rfl
  have addBound : c+a≤relLh ρ c := ((add_le_add_iff_left c).2 aL).trans_eq wall.symm
  exact ⟨c,uc,(relKappa_dvd_iff hρ _ I.1).2 ⟨_,rfl⟩,relKappa_min1 I.1,
    addBound.trans_lt (walls_lt_secondEps hρ H J iE),
    relative_first_between le_self_add addBound (relLh_spec p I.2.1).1⟩

theorem secondEps_isLeast_next_long {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (J : NextEps d e) :
    IsLeast {c : O | d<c ∧ Min1 (rel1 ρ) c ∧ rel1 ρ c (c+c)} e := by
  refine ⟨⟨J.1,secondEps_long hρ H J⟩,?_⟩
  intro c C
  obtain ⟨dc,M,long⟩ := C
  by_contra! ce
  obtain ⟨i,ic,K⟩ := exists_isKappaIndex_of_min1 M
  have eq := relKappa_eq_of_isKappaIndex K
  have ie := ic.trans_lt ce
  have id : i≠d := by
    intro h
    have cd : c=d := eq.symm.trans (h.symm ▸ (relKappa_nextEps hρ H).2)
    exact dc.ne cd.symm
  have B := (secondEps_data_below hρ H J ie).2.1
  have rr : rel1 ρ (relKappa ρ i) (relKappa ρ i+relKappa ρ i) := by rw [eq]; exact long
  have bound := (relLh_spec hρ.pos B).2 rr
  rcases short_below_secondEps_except hρ H J ie id with e|lt
  · rw [e,eq] at bound
    exact (lt_add_of_pos_right _ (hρ.pos.trans (H.1.trans dc))).not_ge bound
  · exact lt.not_ge bound

#print axioms long_of_cofinal_minimum_reaches
#print axioms secondEps_long
#print axioms secondEps_isLeast_next_long
end LogicUnity.CrossRepo.DotSecondEpsilonLong
