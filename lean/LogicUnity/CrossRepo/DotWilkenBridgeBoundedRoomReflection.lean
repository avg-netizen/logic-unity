import LogicUnity.CrossRepo.DotWilkenBridgeEarlierBoundedPostTail
import LogicUnity.CrossRepo.DotWilkenBridgePostTailNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitRoom

namespace LogicUnity.CrossRepo.DotWilkenBridgeBoundedRoomReflection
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

open DotWilkenBridgeEarlierBoundedPostTail
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
/-- Bounded reflection at an ordinary cycle-limit host: all finite
positive seeds strictly inside its residual copy into an earlier genuine
cycle-limit residual, with no arithmetic assumption. -/
theorem room_seed_reflects_to_earlier_host {R : Rows}
    (hR : presents (·≤2) false R) {b r : O}
    (Below : b≤FirstChartBeyondCycle R) (E0 : IsEps b)
    (M0 : muVal R b=b^ω) (Room0 : Room R b r) (r1 : 1<r)
    (Y : Finset O) (YB : ∀ p∈Y,0<p ∧ 1+p<r) :
    ∃ a<b, IsEps a ∧ muVal R a=a^ω ∧
      ∃ f : O→O,SeedMap R Y f ∧
        ∀ p∈Y,0<f p ∧ f p<a ∧ Room R a (f p) := by
  have bh : b<nativeChainIndex 1 :=
    Below.trans_lt (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have K0 := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh.le E0
  let Z := Y.image (fun p : O=>1+p)
  have Eb : IsEps b := E0
  have b1 := one_lt_of_eps Eb
  have ZB : ∀ p∈Z,1<p ∧ p<r := by
    intro y Y'
    obtain ⟨p,P,rfl⟩ := Finset.mem_image.1 Y'
    exact ⟨lt_add_of_pos_right _ (YB p P).1,(YB p P).2⟩
  obtain ⟨x,u,v,s,t,FT,ST,XT,TB,f,F,X⟩ := bounded_terminal_seed_reflects hR
    (bh.trans (nativeChainIndex_lt_A 1)) E0 K0 M0 Room0 r1 Z ZB
  have OP : PostTail R Z t := ⟨x,u,v,s,FT,ST,XT,f,F,X⟩
  let e := sInf {t | PostTail R Z t}
  have ME : IsLeast {t | PostTail R Z t} e := isLeast_csInf ⟨t,OP⟩
  have eB : e<b := (ME.2 OP).trans_lt TB
  obtain ⟨a,aH,E,aA,eL,Ka,x',y',z',u',xC,grid,T',g,G,Q⟩ :=
    least_post_tail_normalizes hR (eB.trans bh) ME
  have aB : a<b := by
    by_contra! N
    have K : kappaVal R b≤kappaVal R a := by
      rcases N.lt_or_eq with J|J
      · exact (kappaVal_strictMono hR J aA).le
      · rw [J]
    rw [K0] at K
    exact eB.not_ge (K.trans Ka.le)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have lo := (grid_root_pure_limit_tail_gate hR aA E).2 ⟨x',xC,grid,y',z',u',T'⟩
  have hi : muVal R a≤(ω:O)^(a*ω) := le_of_not_gt (fun O=>
    (aB.trans_le Below).not_ge ((firstChartBeyondCycle_spec hR).2 ⟨aA,E,O⟩))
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
  let m := fun p : O=>1+p
  have mm (p) (P : p∈Y) : m p∈Z := Finset.mem_image_of_mem _ P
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
  have M1 : Min1 (R 1) 1 := by
    have oneA : (0:O)+1<A := by simpa using a1.trans aA
    have K1 : kappaVal R 1=1 := by simpa only [zero_add,lhVal_zero] using kappaVal_succ hR oneA
    exact K1 ▸ (kappaVal_spec hR (a1.trans aA)).1
  refine ⟨a,aB,E,?_,f',⟨Flt,?_,?_⟩,?_⟩
  · rw [M,opow_mul,E]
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


theorem canonical_rank_strictly_inside_room_occurs_earlier {R : Rows}
    (hR : presents (·≤2) false R) {b r m : O}
    (Below : b≤FirstChartBeyondCycle R) (E : IsEps b)
    (M : muVal R b=b^ω) (S : Room R b r)
    (Cm : m∈canonicalRange 2) (mp : 0<m) (M' : 1+m<r) :
    ∃ a<b, IsEps a ∧ muVal R a=a^ω ∧ Room R a m := by
  have r1 : 1<r := (show (1:O)≤1+m from le_self_add).trans_lt M'
  have ml : m<r := le_add_self.trans_lt M'
  -- Read the canonical seed from its literal least witnessing pattern.
  obtain ⟨Y,YM,F⟩ := canonical_positive_seed_rank hR Cm (lt_add_one m)
  have YR (p) (P : p∈Y) : 0<p ∧ 1+p<r :=
    ⟨(YM p P).1,(add_le_add_right (Order.le_of_lt_succ (YM p P).2) 1).trans_lt M'⟩
  obtain ⟨a,ab,A,Ma,f,H,G⟩ := room_seed_reflects_to_earlier_host hR Below E M S r1 Y YR
  let w := Y.sup f
  have mw : m≤w := F f H (fun p P=>(G p P).1) w (fun p P=>Finset.le_sup (f:=f) P)
  have wa : w<a := (Finset.sup_lt_iff (one_lt_of_eps A).pos).2 (fun p P=>(G p P).2.1)
  have nonempty : Y.Nonempty := by
    by_contra! H
    have zero : w=0 := by simp [w,H]
    exact mp.not_ge (mw.trans_eq zero)
  obtain ⟨p,P,Fp⟩ := Finset.exists_mem_eq_sup _ nonempty f
  have mr : m≤f p := mw.trans_eq Fp
  have Rm := (G p P).2.2
  refine ⟨a,ab,A,Ma,mr.trans_lt Rm.1,?_⟩
  exact (add_le_add_right (add_le_add_right mr _) _).trans Rm.2

#print axioms room_seed_reflects_to_earlier_host
#print axioms canonical_rank_strictly_inside_room_occurs_earlier
end
end LogicUnity.CrossRepo.DotWilkenBridgeBoundedRoomReflection
