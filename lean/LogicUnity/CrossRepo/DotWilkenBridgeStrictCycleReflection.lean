import LogicUnity.CrossRepo.DotWilkenBridgeStrictCyclePayload
import LogicUnity.CrossRepo.DotWilkenBridgePostTailNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictCycleReflection
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgePostTailNormalize
open DotWilkenBridgeRestartResidualPayload
open DotWilkenBridgeNativeCellFold DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCycleLimitRoom
open RnKappaIndex (laws Min1)
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open RnSerialCalibration (rows_refl rows2_rows1)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

/-- Below a strict cycle each finite positive seed forces an earlier
weak cycle. At an exact donor the seed sits in its terminal residual. -/
theorem strict_cycle_seed_donor {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (bH : b≤nativeChainIndex 1) (Eb : IsEps b)
    (Mb : b^ω<muVal R b) (Y : Finset O) (YB : ∀ p∈Y,0<p ∧ p<b) :
    ∃ a<b, IsEps a ∧
      ((a^ω<muVal R a ∧ ∃ f : O→O, SeedMap R Y f ∧
          ∀ p∈Y,0<f p ∧ f p≤lhVal a) ∨
        (muVal R a=a^ω ∧ ∃ f : O→O, SeedMap R Y f ∧
          ∀ p∈Y,0<f p ∧ f p<a ∧ Room R a (f p))) := by
  have bA := bH.trans_lt (nativeChainIndex_lt_A 1)
  have bK := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH Eb
  let Z := Y.image (fun p : O=>1+p)
  have b1 := one_lt_of_eps Eb
  have ZB : ∀ p∈Z,1<p ∧ p<b := by
    intro y Y'
    obtain ⟨p,P,rfl⟩ := Finset.mem_image.1 Y'
    exact ⟨lt_add_of_pos_right _ (YB p P).1,(principal_of_eps Eb) b1 (YB p P).2⟩
  obtain ⟨x,u,v,s,t,FT,ST,XT,TB,f,F,X⟩ := DotWilkenBridgeStrictCyclePayload.strict_cycle_seed_reflects hR bA Eb bK Mb Z ZB
  have OP : PostTail R Z t := ⟨x,u,v,s,FT,ST,XT,f,F,X⟩
  let e := sInf {t | PostTail R Z t}
  have ME : IsLeast {t | PostTail R Z t} e := isLeast_csInf ⟨t,OP⟩
  have eB : e<b := (ME.2 OP).trans_lt TB
  obtain ⟨a,aH,E,aA,eL,Ka,x',y',z',u',xC,grid,T',g,G,Q⟩ :=
    least_post_tail_normalizes hR (eB.trans_le bH) ME
  have aB : a<b := by
    by_contra! N
    have K : kappaVal R b≤kappaVal R a := by
      rcases N.lt_or_eq with J|J
      · exact (kappaVal_strictMono hR J aA).le
      · rw [J]
    rw [bK] at K
    exact eB.not_ge (K.trans Ka.le)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have lo := (grid_root_pure_limit_tail_gate hR aA E).2 ⟨x',xC,grid,y',z',u',T'⟩
  have epow : (ω:O)^(a*ω)=a^ω := by rw [opow_mul,E]
  let m := fun p : O=>1+p
  have mm (p) (P : p∈Y) : m p∈Z := Finset.mem_image_of_mem _ P
  have M1 : Min1 (R 1) 1 := by
    have a1 := one_lt_of_eps E
    have oneA : (0:O)+1<A := by simpa using a1.trans aA
    have K1 : kappaVal R 1=1 := by simpa only [zero_add,lhVal_zero] using kappaVal_succ hR oneA
    exact K1 ▸ (kappaVal_spec hR (a1.trans aA)).1
  refine ⟨a,aB,E,?_⟩
  by_cases ST : a^ω<muVal R a
  · refine .inl ⟨ST,fun p=>g (m p),⟨?_,?_,?_⟩,?_⟩
    · intro p P q Q L
      exact G.1 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 L)
    · intro p P q Q L H
      exact G.2.1 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 L)
        ((min1_shift_iff hR M1 (YB p P).1 L.le).1.2 H)
    · intro p P q Q L H
      exact G.2.2 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 L)
        ((min1_shift_iff hR M1 (YB p P).1 L.le).2.2 H)
    · intro p P
      exact ⟨zero_le.trans_lt (Q _ (mm p P)).1,(Q _ (mm p P)).2.trans eL⟩
  have hi : muVal R a≤(ω:O)^(a*ω) := epow.symm ▸ (le_of_not_gt ST)
  have M := hi.antisymm lo
  let v0 := nuVal R a (muVal R a)
  let w := v0+a*(a*ω+1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have A0 := a1.pos
  have W := exact_power_tail_lower hR aA E M xC grid T'
  rw [K] at W
  have W' : w+1≤u' := W
  have vL := (nuVal_mem_nuSet hR a1 aA ai (show muVal R a≤muVal R a from le_rfl)).1.2
  have WC : lhVal a<w+a := by
    by_contra! C
    have eq : liftChart R a v0 (a*(a*ω+2))=w+a := by
      rw [←add_zero (a*(a*ω+2)),lift_mul_add A0,kappaVal_zero hR,add_zero,K]
      change v0+a*(a*ω+2)=v0+a*(a*ω+1)+a
      rw [show a*ω+2=(a*ω+1)+1 by rw [add_assoc,one_add_one_eq_two],mul_add_one,add_assoc]
    rw [←eq] at C
    have D := (chart_adjunction hR aA E vL).1 C
    have L := (terminalCap_cycle_limit_exact_bounds hR aA E M.symm).2
    change a*(a*ω+2)≤lowerChart R a (nuVal R a (muVal R a)) (lhVal a) at D
    rw [M] at D
    exact L.not_ge D
  have Wd : a∣w := by
    have D := (nuVal_mem_nuSet hR a1 aA ai (show muVal R a≤muVal R a from le_rfl)).2.1
    change kappaVal R a∣v0 at D
    rw [K] at D
    exact dvd_add D (dvd_mul_right _ _)
  obtain ⟨j,J⟩ := Wd
  let f' := fun p : O=>g (m p)-w
  have TF (p) (P : p∈Y) : w<g (m p) ∧ g (m p)≤lhVal a :=
    ⟨(lt_add_one _).trans (W'.trans_lt (Q _ (mm p P)).1),(Q _ (mm p P)).2.trans eL⟩
  have geom (p) (P : p∈Y) : w+f' p=g (m p) :=
    Ordinal.add_sub_cancel_of_le (TF p P).1.le
  have pos (p) (P : p∈Y) : 0<f' p := pos_iff_ne_zero.2 fun O=>by
    have T := geom p P
    rw [O,add_zero] at T
    exact (TF p P).1.ne T
  have sml (p) (P : p∈Y) : f' p<a :=
    (add_lt_add_iff_left w).1 ((geom p P).trans_lt ((TF p P).2.trans_lt WC))
  have Flt (p) (P : p∈Y) (q) (Q : q∈Y) (U : p<q) : f' p<f' q :=
    (add_lt_add_iff_left w).1 ((geom p P).trans_lt
      ((G.1 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 U)).trans_eq (geom q Q).symm))
  refine .inr ⟨M.trans epow,f',⟨Flt,?_,?_⟩,?_⟩
  · intro p P q Q L H
    have C := (min1_shift_iff hR M1 (YB p P).1 L.le).1.2 H
    have J' := G.2.1 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 L) C
    rw [←geom p P,←geom q Q,J] at J'
    rw [←K] at J'
    exact (smallInterval_recurrence hR a1 aA ai j _ _ (pos p P) (Flt p P q Q L).le
      ((sml q Q).le.trans_eq K.symm)).1.1 J'
  · intro p P q Q L H
    have C := (min1_shift_iff hR M1 (YB p P).1 L.le).2.2 H
    have J' := G.2.2 _ (mm p P) _ (mm q Q) ((add_lt_add_iff_left _).2 L) C
    rw [←geom p P,←geom q Q,J] at J'
    rw [←K] at J'
    exact (smallInterval_recurrence hR a1 aA ai j _ _ (pos p P) (Flt p P q Q L).le
      ((sml q Q).le.trans_eq K.symm)).2.1 J'
  · intro p P
    refine ⟨pos p P,sml p P,sml p P,?_⟩
    change nuVal R a ((ω:O)^(a*ω))+(a*(a*ω+1)+f' p)≤lhVal a
    rw [←M,←add_assoc,show nuVal R a (muVal R a)+a*(a*ω+1)=w from rfl,geom p P]
    exact (TF p P).2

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

/-- A strict cycle has earlier weak cycles at every cutoff; if the
donor is exact, its actual terminal wall also reflects arbitrary room. -/
theorem strict_cycle_has_cofinal_donors {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (BH : b≤nativeChainIndex 1) (E : IsEps b) (S : b^ω<muVal R b) :
    ∀ z r : O,z<b → r<b →
      ∃ a,z<a ∧ a<b ∧ IsEps a ∧
        (a^ω<muVal R a ∨ (muVal R a=a^ω ∧ Room R a r)) := by
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have L : IsSuccLimit b := E ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (one_lt_of_eps E).pos
  have bK := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  intro z r Z R'
  let j := max z r+1
  have jB : j<b := L.add_one_lt (max_lt Z R')
  have jA := jB.trans bA
  let c := lhVal j
  have cB : c<b := (lhVal_lt_kappaVal_of_lt hR jB bA).trans_eq bK
  have jc : j≤c := (le_kappaVal hR jA).trans (kappaVal_le_lhVal hR jA)
  have zr : max z r<c := (lt_add_one (max z r)).trans_le jc
  obtain ⟨Y,YB,Rank⟩ := canonical_positive_seed_rank hR (lhVal_mem jA) cB
  obtain ⟨a,aB,Ea,ST|EQ⟩ := strict_cycle_seed_donor hR BH E S Y YB
  · obtain ⟨ST,f,F,Lf⟩ := ST
    have G : c≤lhVal a := Rank f F (fun p hp=>(Lf p hp).1) _ (fun p hp=>(Lf p hp).2)
    have za : z<a := by
      by_contra! N
      have A' : a<j := N.trans_lt ((le_max_left z r).trans_lt (lt_add_one (max z r)))
      have U := lhVal_lt_kappaVal_of_lt hR A' jA
      exact (U.trans_le (kappaVal_le_lhVal hR jA)).not_ge G
    exact ⟨a,za,aB,Ea,.inl ST⟩
  obtain ⟨Mu,f,G,Lf⟩ := EQ
  let m := Y.sup f
  have mA : m<a := (Finset.sup_lt_iff (one_lt_of_eps Ea).pos).2 (fun p P=>(Lf p P).2.1)
  have cm : c≤m := Rank f G (fun p P=>(Lf p P).1) _ (fun p P=>Finset.le_sup (f:=f) P)
  have zm : z<m := ((le_max_left _ _).trans_lt zr).trans_le cm
  have rm : r<m := ((le_max_right _ _).trans_lt zr).trans_le cm
  have yN : Y.Nonempty := by
    by_contra! A0
    have G0 : Y=∅ := A0
    have Mm : m=0 := by simp [m,G0]
    exact zm.not_ge (Mm ▸ zero_le)
  obtain ⟨p,Py,MP⟩ := Finset.exists_mem_eq_sup' yN f
  have MP' : f p=m := by simpa only [m,Finset.sup'_eq_sup] using MP.symm
  have Rm : Room R a m := MP' ▸ (Lf p Py).2.2
  refine ⟨a,zm.trans mA,aB,Ea,.inr ⟨Mu,rm.trans mA,?_⟩⟩
  have W : offset a r≤offset a m := (add_le_add_iff_left _).2 rm.le
  exact ((add_le_add_iff_left _).2 W).trans Rm.2

#print axioms strict_cycle_has_cofinal_donors

#print axioms strict_cycle_seed_donor
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictCycleReflection

