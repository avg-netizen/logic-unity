import LogicUnity.CrossRepo.OriginalDoubleOmegaCoefficientLimit
import LogicUnity.CrossRepo.CofinalEndpoint

/-! Protect an arbitrary positive finite coefficient of the
double-omega successor anchor, with its short ordinal offset. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def doubleOmegaAnchor (a : O) : O := multipleSuccessorPower a 2 1
noncomputable def doubleOmegaCopies (c : ℕ) (a : O) : O := doubleOmegaAnchor a*(c:O)

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have C : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone C

private def copiesOffsetTerm (c : ℕ) (r : O) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c (.old r)

private theorem copies_offset_term {a r : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) (ra : r<a) :
    (copiesOffsetTerm c r).Valid a ∧ (copiesOffsetTerm c r).val a=doubleOmegaCopies c a+r := by
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have eq' : (copiesOffsetTerm c r).val a=doubleOmegaCopies c a+r := by
    simp only [copiesOffsetTerm,BandTerm.val,ex,doubleOmegaCopies]
  refine ⟨⟨head,ra,?_,c0,?_,?_⟩,eq'⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · change r<(ω:O)^((multipleSuccessorExpTerm 2 1).val a)
    rw [ex]
    exact ra.trans (source_lt_anchor ea)
  · change a<(copiesOffsetTerm c r).val a
    rw [eq']
    exact (source_lt_anchor ea).trans_le ((anchor_le_copies ea c0).trans le_self_add)

/-- Copy the actual finite coefficient, not just the leading power. -/
theorem double_omega_copies_short_succ_iff (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    R 1 a (doubleOmegaCopies c a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopies c d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach p pa
    let A := doubleOmegaAnchor a
    let B := doubleOmegaCopies c a
    let t := B+r
    let coeff := (Finset.range (c+1)).image (fun i : ℕ=>A*(i:O))
    let F : Finset O := (((({0,1,p,a,a+1,r,A,B,t} : Finset O)∪coeff)∪
      nestedCopyMarkers a 0)∪omegaMultipleMarkers a 2)∪multipleSuccessorMarkers a 2 1
    have aA : a<A := source_lt_anchor ea
    have AB : A≤B := anchor_le_copies ea c0
    have Bt : B≤t := le_self_add
    have old : omegaMultipleEnd a 2≤A :=
      omegaMultiple_end_le_multipleSuccessor ea (by decide) (by decide)
    have sqEnd : nestedPower a 0+a≤A := by
      have H : nestedPower a 1≤omegaMultiplePower a 2 :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          ((natCast_lt_omega0 (1+2)).le.trans (by
            simpa only [mul_one,Nat.cast_two] using mul_le_mul_right
              (show (1:O)≤(2:O) by norm_num) (ω:O)))
      exact (epsilon_nestedPower_separated ea (by decide : (0:ℕ)<1)).le.trans
        (H.trans (omegaMultiple_le_multipleSuccessor ea 2 1))
    have newEnd : multipleSuccessorPowerEnd a 2 1≤B := by
      have big : A+A≤B := by
        have C : (2:O)≤(c:O) := by exact_mod_cast (show 2≤c from by omega)
        simpa only [doubleOmegaCopies,A,B,show (2:O)=1+1 by norm_num,mul_add,mul_one] using
          (isNormal_mul_right ((epsilon_pos ea).trans aA)).monotone C
      have low : A+a≤A+A := add_le_add_right (source_lt_anchor ea).le A
      simpa only [multipleSuccessorPowerEnd,if_neg (by decide : (1:ℕ)≠0),A,doubleOmegaAnchor] using low.trans big
    have star : doubleOmegaCopies c a+(r+1)=Order.succ t := by
      simp only [t,B,Order.succ_eq_add_one,add_assoc]
    have aB : a<B := aA.trans_le AB
    have bound (x : O) (hx : x∈F) : x<doubleOmegaCopies c a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      have at' : a≤t := aB.le.trans Bt
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans at'
              · exact pa.le.trans at'
              · exact at'
              · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt aB).trans Bt
              · exact ra.le.trans at'
              · exact AB.trans Bt
              · exact Bt
              · rfl
            · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
              have ic : (i:O)≤(c:O) := by exact_mod_cast (show i≤c from by
                have := Finset.mem_range.mp hi; omega)
              exact ((isNormal_mul_right ((epsilon_pos ea).trans aA)).monotone ic).trans Bt
          · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans (AB.trans Bt))
        · exact (omegaMultipleMarkers_le ea hx).trans (old.trans (AB.trans Bt))
      · exact (multipleSuccessorMarkers_le ea (by decide) hx).trans (newEnd.trans Bt)
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have f1 : (1:O)∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fa1 : a+1∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fA : A∈F := by simp [F]
    have fB : B∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have mc (i : ℕ) (hi : i≤c) : A*(i:O)∈F := by
      have : A*(i:O)∈coeff := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
      simp [F,this]
    have incN : nestedCopyMarkers a 0⊆F :=
      fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incO : omegaMultipleMarkers a 2⊆F :=
      fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incJ : multipleSuccessorMarkers a 2 1⊆F :=
      fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have dp : p<f a := (fix p fp pa) ▸ lt fp fa pa
    have dr : r<f a := (fix r fr ra) ▸ lt fr fa ra
    have C : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h=>lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! h
          have lt0 := lt f0 hx (pos_of_ne_zero h)
          rw [fix 0 f0 (epsilon_pos ea),eq] at lt0
          exact (lt_irrefl _ lt0)
      · exact fun X hx Y hy Z hz h=>(add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h=>(row j hj X hx Y hy).mp h
    have orig := rowOne_between hR le_rfl (aA.le.trans (AB.trans Bt)) (bound t ft).le reach
    have origSq := rowOne_between hR le_rfl
      ((epsilon_lt_nestedPower ea 0).le.trans le_self_add) (sqEnd.trans (AB.trans Bt)) orig
    obtain ⟨de,_⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt dp) incN C origSq
    have one : doubleOmegaAnchor (f a)≤f A :=
      protected_multipleSuccessorPowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C (by decide) 1 incO incJ
    have mulbound (i : ℕ) (hi : i≤c) : doubleOmegaAnchor (f a)*(i:O)≤f (A*(i:O)) := by
      induction i with
      | zero=>simp
      | succ i ih=>
        have e (x : O) : x*((i+1:ℕ):O)=x*(i:O)+x := by
          rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
        rw [e]
        have E := C.add _ (mc i (by omega)) _ fA _ (mc (i+1) hi) (e A).symm
        exact (add_le_add (ih (by omega)) one).trans_eq E
    have tE := C.add _ fB _ fr _ ft (show B+r=t from rfl)
    have low : doubleOmegaCopies c (f a)+r≤f t := by
      rw [←tE,fix r fr ra]
      exact add_le_add_left (mulbound c le_rfl) _
    have reachD := C.row 1 le_rfl _ fa _ ft orig
    exact ⟨f a,dp,hf a fa,dr,de,rowOne_between hR le_rfl
      ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans le_self_add)) low reachD⟩
  · intro cof
    obtain ⟨V,E⟩ := copies_offset_term ea c0 ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea V (show (copiesOffsetTerm c r).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,dp,da,dr,de,reach⟩ := cof p hp
      obtain ⟨v,e⟩ := copies_offset_term de c0 dr
      exact ⟨d,da,dp,de,v,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

private noncomputable abbrev copiesTwoRange : O→O := ownDoubleOmegaLimitRange omegaTimesTwoSuccRange

theorem doubleOmegaCopiesTwo_exact (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a) ↔ a∈Set.range copiesTwoRange := by
  have eq : doubleOmegaCopies 2 a=a^(ω*2+1)+a^(ω*2+1) := by
    simp only [doubleOmegaCopies,doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one,
      show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq]
  exact original_omega_times_two_successor_double_anchor hR ea

private theorem copiesTwoRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(copiesTwoRange i)=copiesTwoRange i := by
  let a := copiesTwoRange i
  let S := anchoredDoubleOmegaStep
  let f := omegaTimesTwoSuccRange
  have hS := anchoredDoubleOmegaStep_diagonal
  have hf := omegaTimesTwoSuccRange_base hR
  have fix : higherCarryDiag S f a=a := deriv_fp (higherCarryDiag_normal hS hf) i
  have H := upperStage_eps hS hf a 0
  change (ω:O)^(higherCarryDiag S f a)=higherCarryDiag S f a at H
  rwa [fix] at H

theorem doubleOmegaCopiesTwo_endpoint (hR : presents (·≤1) true R) :
    CofinalEndpoint R (doubleOmegaCopies 2) copiesTwoRange 0 := by
  refine ⟨isNormal_deriv _,copiesTwoRange_eps hR,?_,?_,?_⟩
  · intro a ea _
    exact (source_lt_anchor ea).le.trans (anchor_le_copies ea (by decide))
  · intro a ea _
    exact doubleOmegaCopiesTwo_exact hR ea
  · intro a r ea _ ra
    rw [double_omega_copies_short_succ_iff hR (by decide) ea ra]
    constructor
    · intro H p pa
      obtain ⟨d,pd,da,rd,ed,reach⟩ := H p pa
      exact ⟨d,pd,da,epsilon_pos ed,rd,ed,reach⟩
    · intro H p pa
      obtain ⟨d,pd,da,_,rd,ed,reach⟩ := H p pa
      exact ⟨d,pd,da,rd,ed,reach⟩

noncomputable def doubleOmegaTwoSourceMinimum : O := deriv copiesTwoRange 0

theorem double_omega_two_source_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+a) ↔ a∈Set.range (deriv copiesTwoRange) :=
  ((doubleOmegaCopiesTwo_endpoint hR).whole_source hR ea (epsilon_pos ea)).trans
    (mem_range_deriv (isNormal_deriv _)).symm

theorem doubleOmegaTwoSourceMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+a)} doubleOmegaTwoSourceMinimum := by
  have fix : copiesTwoRange doubleOmegaTwoSourceMinimum=doubleOmegaTwoSourceMinimum :=
    deriv_fp (isNormal_deriv _) 0
  have ep := copiesTwoRange_eps hR doubleOmegaTwoSourceMinimum
  rw [fix] at ep
  refine ⟨⟨ep,(double_omega_two_source_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,rx⟩
  obtain ⟨i,rfl⟩ := (double_omega_two_source_iff hR ex).mp rx
  exact (isNormal_deriv _).monotone zero_le

theorem ownDoubleOmegaLimitMinimum_lt_two_source (hR : presents (·≤1) true R) :
    ownDoubleOmegaLimitMinimum<doubleOmegaTwoSourceMinimum := by
  have fix : copiesTwoRange doubleOmegaTwoSourceMinimum=doubleOmegaTwoSourceMinimum :=
    deriv_fp (isNormal_deriv _) 0
  have pos := epsilon_pos (doubleOmegaTwoSourceMinimum_least hR).1.1
  have H := (isNormal_deriv (higherCarryDiag anchoredDoubleOmegaStep omegaTimesTwoSuccRange)).strictMono pos
  change copiesTwoRange 0<copiesTwoRange doubleOmegaTwoSourceMinimum at H
  rwa [fix] at H

theorem doubleOmegaTwoSourceMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    doubleOmegaTwoSourceMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have up : doubleOmegaCopies 2 a+a<b := by rw [A2]; exact principal (principal H H) ab
  have low : a≤doubleOmegaCopies 2 a+a :=
    (source_lt_anchor ep).le.trans ((anchor_le_copies ep (by decide)).trans le_self_add)
  exact (doubleOmegaTwoSourceMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl low up.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_copies_short_succ_iff

#print axioms LogicUnity.CrossRepo.doubleOmegaTwoSourceMinimum_le_of_iv6
#print axioms LogicUnity.CrossRepo.ownDoubleOmegaLimitMinimum_lt_two_source
