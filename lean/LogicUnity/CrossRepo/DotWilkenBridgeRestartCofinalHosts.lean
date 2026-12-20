import LogicUnity.CrossRepo.DotWilkenBridgeSeededTailNormalize

namespace LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalHosts
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnKappaIndex RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCanonicalValueLimit DotWilkenHeight Proofs.N27 Proofs.N61
open RnSerialCalibration (rows2_rows1 rows_refl)
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open AnswerCoreFirstChainThreshold DotWilkenBridgeSeededTailNormalize
open DotWilkenBridgePureLimitTail
noncomputable section
set_option maxHeartbeats 2300000

/-- A canonical top is still a lower bound for the maximum of a
positive-copy seed after the zero ordinal has been omitted. -/
private theorem canonical_positive_seed_rank {R : Rows} (hR : presents (·≤2) false R)
    {m a : O} (M : m ∈ canonicalRange 2) (L : m<a) :
    ∃ Y : Finset O,(∀ p∈Y,0<p ∧ p<a) ∧
      ∀ f : O→O, SeedMap R Y f → (∀ p∈Y,0<f p) →
        ∀ t : O,(∀ p∈Y,f p≤t) → m≤t := by
  obtain ⟨c,V,E⟩ := M
  have W : valueIs R 2 c m := by
    rw [←E,←codeValue_eq_canonical hR V]
    exact codeValue_valueIs hR V
  obtain ⟨⟨g,G,H1,H2⟩,Min⟩ := W
  let Y := (Finset.univ.image g).filter (fun x=>0<x)
  have gm (i : Fin (size c)) : g i≤m := H2 ⟨i,rfl⟩
  have mem (i : Fin (size c)) (P : 0<g i) : g i∈Y :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩,P⟩
  refine ⟨Y,?_,?_⟩
  · intro p P
    obtain ⟨I,V⟩ := Finset.mem_filter.1 P
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 I
    exact ⟨V,(gm i).trans_lt L⟩
  intro f F f0 t fL
  let g' := fun i : Fin (size c)=> if g i=0 then 0 else f (g i)
  have rels : ∀ i j : Fin (size c), ∀ k≤2, R k (g i) (g j) → R k (g' i) (g' j) := by
    intro i j k hk H
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · have lij := (hR.1 _ _).1 H
      apply (hR.1 _ _).2
      rcases lij.lt_or_eq with O|O
      · by_cases iz : g i=0
        · simp only [g',if_pos iz,zero_le]
        · have ip : 0<g i := pos_iff_ne_zero.2 iz
          simp only [g',if_neg iz,if_neg (ip.trans O).ne']
          exact (F.1 _ (mem i ip) _ (mem j (ip.trans O)) O).le
      · simp [g',O]
    · have lij := (laws hR).le H
      rcases lij.lt_or_eq with O|O
      · by_cases iz : g i=0
        · have J : 0<A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
          have B := (kappaVal_spec hR J).2.1.2
          rw [kappaVal_zero hR,lhVal_zero] at B
          rw [iz] at H O
          exact (O.not_ge (B H)).elim
        · have ip : 0<g i := pos_iff_ne_zero.2 iz
          simp only [g',if_neg iz,if_neg (ip.trans O).ne']
          exact F.2.1 _ (mem i ip) _ (mem j (ip.trans O)) O H
      · have I : g' i=g' j := by simp [g',O]
        rw [I]; exact (laws hR).refl _
    · have lij := (laws hR).le (rows2_rows1 hR H)
      rcases lij.lt_or_eq with O|O
      · by_cases iz : g i=0
        · have J : 0<A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
          have B := (kappaVal_spec hR J).2.1.2
          rw [kappaVal_zero hR,lhVal_zero] at B
          rw [iz] at H O
          exact (O.not_ge (B (rows2_rows1 hR H))).elim
        · have ip : 0<g i := pos_iff_ne_zero.2 iz
          simp only [g',if_neg iz,if_neg (ip.trans O).ne']
          exact F.2.2 _ (mem i ip) _ (mem j (ip.trans O)) O H
      · have I : g' i=g' j := by simp [g',O]
        rw [I]; exact rows_refl hR (by decide) (by decide) _
  have S : StrictMono g' := by
    intro i j ij
    have O := G.1 ij
    by_cases iz : g i=0
    · have jp : 0<g j := iz ▸ O
      simp only [g',if_pos iz,if_neg jp.ne']
      exact f0 _ (mem j jp)
    · have ip : 0<g i := pos_iff_ne_zero.2 iz
      simp only [g',if_neg iz,if_neg (ip.trans O).ne']
      exact F.1 _ (mem i ip) _ (mem j (ip.trans O)) O
  have G' : covers R 2 c g' := ⟨S,fun k hk i j e=>rels i j k hk (G.2 k hk i j e)⟩
  obtain ⟨i,I⟩ := H1
  have gmax : IsGreatest (Set.range g') (g' i) := by
    refine ⟨⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact S.monotone (G.1.le_iff_le.1 ((gm j).trans_eq I.symm))
  have B := Min ⟨g',G',gmax⟩
  exact B.trans (by
    by_cases iz : g i=0
    · simp [g',iz]
    · simp only [g',if_neg iz]
      exact fL _ (mem i (pos_iff_ne_zero.2 iz)))

theorem true_cycle_limit_hosts_cofinal_below_first_restart {R : Rows}
    (hR : presents (·≤2) false R) :
    ∀ z<FirstChartBeyondCycle R,∃ a,z<a ∧ a<FirstChartBeyondCycle R ∧
      IsEps a ∧ muVal R a=a^ω := by
  let b := FirstChartBeyondCycle R
  have H := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  have bA := H.trans (nativeChainIndex_lt_A 1)
  have E : IsEps b := (firstChartBeyondCycle_spec hR).1.2.1
  have b0 := (one_lt_of_eps E).pos
  have lim : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow b0
  have K : kappaVal R b=b := (firstChartBeyondCycle_is_native_wall hR).1
  intro z Z
  have z1 : z+1<b := lim.add_one_lt Z
  have z1A := z1.trans bA
  let m := lhVal (z+1)
  have mB : m<b := (lhVal_lt_kappaVal_of_lt hR z1 bA).trans_eq K
  obtain ⟨Y,YB,YS⟩ := canonical_positive_seed_rank hR (lhVal_mem z1A) mB
  obtain ⟨a,aB,T,f,F,L⟩ := seed_forces_cycle_limit_host_before_restart hR Y YB
  have Ea := T.2.1
  have Qa := T.1
  have μlo := (grid_root_pure_limit_tail_gate hR Qa Ea).2 T.2.2
  have μhi : muVal R a≤(ω:O)^(a*ω) := le_of_not_gt fun W=>
    aB.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨Qa,Ea,W⟩)
  have G : m≤lhVal a := YS f F (fun p hp=>(L p hp).1) _ (fun p hp=>(L p hp).2)
  have za : z<a := by
    by_contra! N
    have A' : a<z+1 := N.trans_lt (lt_add_one z)
    have L := lhVal_lt_kappaVal_of_lt hR A' z1A
    exact (L.trans_le (kappaVal_le_lhVal hR z1A)).not_ge G
  have e : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,Ea]
  exact ⟨a,za,aB,Ea,(μhi.antisymm μlo).trans e⟩

#print axioms true_cycle_limit_hosts_cofinal_below_first_restart
end
end LogicUnity.CrossRepo.DotWilkenBridgeRestartCofinalHosts

