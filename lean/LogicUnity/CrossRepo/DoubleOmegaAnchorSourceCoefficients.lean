import LogicUnity.CrossRepo.DoubleOmegaAnchorCopiesOffsets

/-! Finite source coefficients beyond two calibrated anchors. In the
finite copy the anchor powers are bounded below, while the finite
source sums are preserved exactly. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def doubleOmegaCopiesSource (c j : ℕ) (a : O) : O :=
  doubleOmegaCopies c a+a*(j:O)

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have T : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using
    (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone T

private theorem source_buffer_lt_anchor {a r : O} (ea : (ω:O)^a=a)
    (j : ℕ) (ra : r<a) : a*(j:O)+r<doubleOmegaAnchor a := by
  have s : a*(j:O)+r<a*((j+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono ra
  have s2 : a*((j+1:ℕ):O)<a*a :=
    (isNormal_mul_right (epsilon_pos ea)).strictMono
      ((natCast_lt_omega0 _).trans (omega_lt_of_epsilon ea))
  have H : a*a=a^(2:O) := by
    rw [show (2:O)=Order.succ 1 by rw [Order.succ_eq_add_one]; norm_num,opow_succ,opow_one]
  have w2 : ω≤(ω:O)*2 := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone (by norm_num : (1:O)≤2)
  have e : (2:O)<ω*2+1 := (natCast_lt_omega0 2).trans_le (w2.trans le_self_add)
  have b : a^(2:O)<doubleOmegaAnchor a := by
    simpa only [doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono e
  exact s.trans (s2.trans (H.symm ▸ b))

private noncomputable def sourceBufferTerm (j : ℕ) (r : O) : BandTerm :=
  if j=0 then .old r else if j=1 ∧ r=0 then .root else .node .root j (.old r)

private theorem source_buffer_term {a r : O} (ea : (ω:O)^a=a) (j : ℕ) (ra : r<a) :
    (sourceBufferTerm j r).Valid a ∧ (sourceBufferTerm j r).val a=a*(j:O)+r := by
  by_cases j0 : j=0
  · subst j
    simp [sourceBufferTerm,BandTerm.Valid,BandTerm.val,ra]
  by_cases base : j=1 ∧ r=0
  · obtain ⟨rfl,rfl⟩ := base
    simp [sourceBufferTerm,BandTerm.Valid,BandTerm.val]
  have pos : 0<j := Nat.pos_of_ne_zero j0
  have high : a<a*(j:O)+r := by
    by_cases j1 : j=1
    · subst j
      have rp : 0<r := pos_of_ne_zero fun z=>base ⟨rfl,z⟩
      simpa only [Nat.cast_one,mul_one] using lt_add_of_pos_right a rp
    · have J : (1:O)<(j:O) := by exact_mod_cast (show 1<j by omega)
      exact ((show a<a*(j:O) by simpa only [mul_one] using
        (isNormal_mul_right (epsilon_pos ea)).strictMono J)).trans_le le_self_add
  simp only [sourceBufferTerm,if_neg j0,if_neg base,BandTerm.Valid,BandTerm.val,ea,
    add_zero,le_refl,true_and]
  exact ⟨⟨ra,pos,ra,high⟩,trivial⟩

private noncomputable def copiesSourceOffsetTerm (c j : ℕ) (r : O) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c (sourceBufferTerm j r)

private theorem copies_source_offset_term {a r : O} (ea : (ω:O)^a=a)
    {c : ℕ} (c0 : 0<c) (j : ℕ) (ra : r<a) :
    (copiesSourceOffsetTerm c j r).Valid a ∧
      (copiesSourceOffsetTerm c j r).val a=doubleOmegaCopiesSource c j a+r := by
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  obtain ⟨tail,te⟩ := source_buffer_term ea j ra
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have eq' : (copiesSourceOffsetTerm c j r).val a=doubleOmegaCopiesSource c j a+r := by
    simp only [copiesSourceOffsetTerm,BandTerm.val,ex,te,doubleOmegaCopiesSource,doubleOmegaCopies,add_assoc]
  refine ⟨⟨head,tail,?_,c0,?_,?_⟩,eq'⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · rw [te,ex]
    exact source_buffer_lt_anchor ea j ra
  · change a<(copiesSourceOffsetTerm c j r).val a
    rw [eq']
    exact (source_lt_anchor ea).trans_le
      ((anchor_le_copies ea c0).trans (le_self_add.trans le_self_add))

/-- Protect the anchor copies and the exact finite source coefficient. -/
theorem double_omega_source_short_succ_iff (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) (j : ℕ) {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    R 1 a (doubleOmegaCopiesSource c j a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopiesSource c j d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach p pa
    let A := doubleOmegaAnchor a
    let B := doubleOmegaCopies c a
    let J := a*(j:O)
    let S := B+J
    let t := S+r
    let ca := (Finset.range (c+1)).image (fun i : ℕ=>A*(i:O))
    let cj := (Finset.range (j+1)).image (fun i : ℕ=>a*(i:O))
    let coeff := ca∪cj
    let F : Finset O := (((({0,1,p,a,a+1,r,A,B,J,S,t} : Finset O)∪coeff)∪
      nestedCopyMarkers a 0)∪omegaMultipleMarkers a 2)∪multipleSuccessorMarkers a 2 1
    have aA : a<A := source_lt_anchor ea
    have AB : A≤B := anchor_le_copies ea c0
    have St : S≤t := le_self_add
    have Bt : B≤t := le_self_add.trans St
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
    have star : doubleOmegaCopiesSource c j a+(r+1)=Order.succ t := by
      simp only [t,S,J,B,doubleOmegaCopiesSource,Order.succ_eq_add_one,add_assoc]
    have aB : a<B := aA.trans_le AB
    have bound (x : O) (hx : x∈F) : x<doubleOmegaCopiesSource c j a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      have at' : a≤t := aB.le.trans Bt
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans at'
              · exact pa.le.trans at'
              · exact at'
              · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt aB).trans Bt
              · exact ra.le.trans at'
              · exact AB.trans Bt
              · exact Bt
              · exact (show J≤A from by
                  simpa only [add_zero,J,A] using (source_buffer_lt_anchor (r:=0) ea j (epsilon_pos ea)).le).trans
                  (AB.trans Bt)
              · exact St
              · rfl
            · rcases Finset.mem_union.mp hx with hA|hJ
              · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
                have ic : (i:O)≤(c:O) := by exact_mod_cast (show i≤c from by
                  have := Finset.mem_range.mp hi; omega)
                exact ((isNormal_mul_right ((epsilon_pos ea).trans aA)).monotone ic).trans Bt
              · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hJ
                have L : a*(i:O)≤A := by
                  simpa only [add_zero,A] using (source_buffer_lt_anchor (r:=0) ea i (epsilon_pos ea)).le
                exact L.trans (AB.trans Bt)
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
    have fJ : J∈F := by simp [F]
    have fS : S∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have mc (i : ℕ) (hi : i≤c) : A*(i:O)∈F := by
      have : A*(i:O)∈ca := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
      simp [F,coeff,this]
    have mj (i : ℕ) (hi : i≤j) : a*(i:O)∈F := by
      have : a*(i:O)∈cj := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
      simp [F,coeff,this]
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
    have exactJ (i : ℕ) (hi : i≤j) : f (a*(i:O)) = (f a)*(i:O) := by
      induction i with
      | zero=>simpa only [Nat.cast_zero,mul_zero] using fix 0 f0 (epsilon_pos ea)
      | succ i ih=>
        have e (x : O) : x*((i+1:ℕ):O)=x*(i:O)+x := by
          rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
        have E := C.add _ (mj i (by omega)) _ fa _ (mj (i+1) hi) (e a).symm
        rw [←E,ih (by omega),e]
    have sE := C.add _ fB _ fJ _ fS (show B+J=S from rfl)
    have tE := C.add _ fS _ fr _ ft (show S+r=t from rfl)
    have low : doubleOmegaCopiesSource c j (f a)+r≤f t := by
      rw [←tE,←sE,fix r fr ra,show f J=(f a)*(j:O) from exactJ j le_rfl]
      exact add_le_add_left (add_le_add_left (mulbound c le_rfl) _) _
    have reachD := C.row 1 le_rfl _ fa _ ft orig
    exact ⟨f a,dp,hf a fa,dr,de,rowOne_between hR le_rfl
      ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨V,E⟩ := copies_source_offset_term ea c0 j ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea V (show (copiesSourceOffsetTerm c j r).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,dp,da,dr,de,reach⟩ := cof p hp
      obtain ⟨v,e⟩ := copies_source_offset_term de c0 j dr
      exact ⟨d,da,dp,de,v,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H


noncomputable def twoAnchorSourcesRange : ℕ→O→O
  | 0=>ownDoubleOmegaLimitRange omegaTimesTwoSuccRange
  | j+1=>deriv (twoAnchorSourcesRange j)

theorem two_anchor_sources_endpoint (hR : presents (·≤1) true R) (j : ℕ) :
    CofinalEndpoint R (doubleOmegaCopiesSource 2 j) (twoAnchorSourcesRange j) 0 := by
  induction j with
  | zero=>
    have eq : doubleOmegaCopiesSource 2 0=doubleOmegaCopies 2 := by
      funext a
      simp only [doubleOmegaCopiesSource,Nat.cast_zero,mul_zero,add_zero]
    rw [eq]
    exact doubleOmegaCopiesTwo_endpoint hR
  | succ j prev=>
    let f := twoAnchorSourcesRange j
    refine ⟨isNormal_deriv f,?_,?_,?_,?_⟩
    · intro i
      change (ω:O)^(deriv f i)=deriv f i
      have F := deriv_fp prev.normal i
      have H := prev.eps (deriv f i)
      exact F ▸ H
    · intro a ea _
      exact (source_lt_anchor ea).le.trans
        ((anchor_le_copies ea (by decide : (0:ℕ)<2)).trans le_self_add)
    · intro a ea fa
      have S : doubleOmegaCopiesSource 2 (j+1) a=doubleOmegaCopiesSource 2 j a+a := by
        rw [doubleOmegaCopiesSource,doubleOmegaCopiesSource,Nat.cast_succ,mul_add,mul_one,add_assoc]
      rw [S]
      exact (prev.whole_source hR ea fa).trans (mem_range_deriv prev.normal).symm
    · intro a r ea _ ra
      rw [double_omega_source_short_succ_iff hR (by decide) (j+1) ea ra]
      constructor
      · intro H p pa
        obtain ⟨d,pd,da,rd,ed,reach⟩ := H p pa
        exact ⟨d,pd,da,epsilon_pos ed,rd,ed,reach⟩
      · intro H p pa
        obtain ⟨d,pd,da,_,rd,ed,reach⟩ := H p pa
        exact ⟨d,pd,da,rd,ed,reach⟩

noncomputable def twoAnchorOmegaSourceRange : O→O :=
  derivFamily twoAnchorSourcesRange

theorem twoAnchorOmegaSourceRange_iff (hR : presents (·≤1) true R) (a : O) :
    a∈Set.range twoAnchorOmegaSourceRange ↔ ∀ j, a∈Set.range (twoAnchorSourcesRange j) := by
  rw [twoAnchorOmegaSourceRange,mem_range_derivFamily (fun j=>(two_anchor_sources_endpoint hR j).normal)]
  constructor
  · intro H j
    exact ⟨a,H j⟩
  · intro H j
    have F : a∈Set.range (deriv (twoAnchorSourcesRange j)) := H (j+1)
    exact (mem_range_deriv (two_anchor_sources_endpoint hR j).normal).mp F

theorem two_anchor_omega_source_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+a*ω) ↔ a∈Set.range twoAnchorOmegaSourceRange := by
  rw [twoAnchorOmegaSourceRange_iff hR]
  let A := doubleOmegaCopies 2 a
  let M := (isNormal_add_right A).comp (isNormal_mul_right (epsilon_pos ea))
  have above : a<A := (source_lt_anchor ea).trans_le (anchor_le_copies ea (by decide))
  have step (j : ℕ) :
      R 1 a (A+a*(j:O)) ↔ a∈Set.range (twoAnchorSourcesRange j) :=
    (two_anchor_sources_endpoint hR j).base ea (epsilon_pos ea)
  constructor
  · intro H j
    exact (step j).mp
      (rowOne_between hR le_rfl (above.le.trans le_self_add) (M.monotone (natCast_lt_omega0 j).le) H)
  · intro H
    have Z : a<A+a*ω := above.trans_le le_self_add
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl Z (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xA
    obtain ⟨j,jω,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xA
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
    exact rowOne_between hR le_rfl ax xj.le ((step n).mpr (H n))

noncomputable def twoAnchorOmegaSourceMinimum : O := twoAnchorOmegaSourceRange 0

theorem twoAnchorOmegaSourceMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+a*ω)}
      twoAnchorOmegaSourceMinimum := by
  let a := twoAnchorOmegaSourceMinimum
  have F : ∀ j, twoAnchorSourcesRange j a=a :=
    (mem_range_derivFamily (fun j=>(two_anchor_sources_endpoint hR j).normal)).mp ⟨0,rfl⟩
  have ep := (two_anchor_sources_endpoint hR 0).eps a
  rw [F 0] at ep
  refine ⟨⟨ep,(two_anchor_omega_source_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro x ⟨ex,rx⟩
  obtain ⟨i,rfl⟩ := (two_anchor_omega_source_iff hR ex).mp rx
  exact (isNormal_derivFamily _).monotone zero_le

theorem two_sourceMinimum_lt_omega_source (hR : presents (·≤1) true R) :
    doubleOmegaTwoSourceMinimum<twoAnchorOmegaSourceMinimum := by
  let a := twoAnchorOmegaSourceMinimum
  have F : twoAnchorSourcesRange 1 a=a :=
    (mem_range_derivFamily (fun j=>(two_anchor_sources_endpoint hR j).normal)).mp ⟨0,rfl⟩ 1
  have pos := epsilon_pos (twoAnchorOmegaSourceMinimum_least hR).1.1
  have H := (two_anchor_sources_endpoint hR 1).normal.strictMono pos
  change doubleOmegaTwoSourceMinimum<twoAnchorSourcesRange 1 a at H
  rwa [F] at H

theorem twoAnchorOmegaSourceMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorOmegaSourceMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have H : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have base : a*ω≤doubleOmegaAnchor a := by
    let M := isNormal_mul_right (epsilon_pos ep)
    have E : ∀ x<a*ω, x<doubleOmegaAnchor a := by
      intro x hx
      obtain ⟨j,jω,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp hx
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
      have L := source_buffer_lt_anchor (r:=0) ep n (epsilon_pos ep)
      rw [add_zero] at L
      exact xj.trans L
    exact le_of_not_gt (fun lt=>lt_irrefl _ (E _ lt))
  have high : doubleOmegaCopies 2 a+a*ω<b := by
    rw [A2]
    exact principal (principal H H) (base.trans_lt H)
  have lo : a≤doubleOmegaCopies 2 a+a*ω :=
    (source_lt_anchor ep).le.trans ((anchor_le_copies ep (by decide)).trans le_self_add)
  exact (twoAnchorOmegaSourceMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_source_short_succ_iff

#print axioms LogicUnity.CrossRepo.two_sourceMinimum_lt_omega_source
#print axioms LogicUnity.CrossRepo.twoAnchorOmegaSourceMinimum_le_of_iv6
