import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSourceThreshold

/-! Protect independent coefficients of the anchor, the omega
source unit, and the finite source unit with one finite trace. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
set_option maxHeartbeats 2500000
variable {R : Rows}

noncomputable def doubleOmegaCopiesOmegaBlocks (c k j : ℕ) (a : O) : O :=
  doubleOmegaCopies c a+(a*ω)*(k:O)+a*(j:O)

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have T : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using
    (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone T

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

private theorem atom_buffer_lt_omega {a r : O} (ea : (ω:O)^a=a) (j : ℕ) (ra : r<a) :
    a*(j:O)+r<a*ω := by
  have H : a*(j:O)+r<a*((j+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono ra
  exact H.trans ((isNormal_mul_right (epsilon_pos ea)).strictMono (natCast_lt_omega0 _))

private theorem omega_block_buffer_lt_anchor {a r : O} (ea : (ω:O)^a=a)
    (k j : ℕ) (ra : r<a) : (a*ω)*(k:O)+(a*(j:O)+r)<doubleOmegaAnchor a := by
  have s : (a*ω)*(k:O)+(a*(j:O)+r)<(a*ω)*((k+1:ℕ):O) := by
    rw [Nat.cast_succ,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono (atom_buffer_lt_omega ea j ra)
  have P : IsPrincipal (·+·) a := ea ▸ isPrincipal_add_omega0_opow _
  have W (k : ℕ) : ω*(k:O)<a := by
    induction k with
    | zero=>simpa only [Nat.cast_zero,mul_zero] using epsilon_pos ea
    | succ k ih=>rw [Nat.cast_succ,mul_add,mul_one]; exact P ih (omega_lt_of_epsilon ea)
  have s2 : (a*ω)*((k+1:ℕ):O)<a*a := by
    rw [mul_assoc]
    exact (isNormal_mul_right (epsilon_pos ea)).strictMono (W (k+1))
  have H : a*a=a^(2:O) := by
    rw [show (2:O)=Order.succ 1 by rw [Order.succ_eq_add_one]; norm_num,opow_succ,opow_one]
  have w2 : ω≤(ω:O)*2 := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone (by norm_num : (1:O)≤2)
  have e : (2:O)<ω*2+1 := (natCast_lt_omega0 2).trans_le (w2.trans le_self_add)
  have b : a^(2:O)<doubleOmegaAnchor a := by
    simpa only [doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono e
  exact s.trans (s2.trans (H.symm ▸ b))

private noncomputable def coefficientMarks (b : O) (k : ℕ) : Finset O :=
  (Finset.range (k+1)).image (fun i : ℕ=>b*(i:O))

private theorem coefficientMarks_mem {b : O} {k i : ℕ} (hi : i≤k) :
    b*(i:O)∈coefficientMarks b k :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

private theorem coefficientMarks_le {b x : O} {k : ℕ} (h : x∈coefficientMarks b k) :
    x≤b*(k:O) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have le : i≤k := by have := Finset.mem_range.mp hi; omega
  exact mul_le_mul_right (by exact_mod_cast le) b

private theorem protect_coefficients {S : Finset O} {f : O→O} {b B : O} {k : ℕ}
    (cp : AddCopy R 1 S f) (keep0 : f 0=0) (marks : coefficientMarks b k⊆S) (base : B≤f b) :
    B*(k:O)≤f (b*(k:O)) := by
  have all (i : ℕ) (hi : i≤k) : B*(i:O)≤f (b*(i:O)) := by
    induction i with
    | zero=>simp [keep0]
    | succ i ih=>
      have H (x : O) : x*((i+1:ℕ):O)=x*(i:O)+x := by rw [Nat.cast_succ,mul_add,mul_one]
      have bS : b∈S := by
        simpa only [Nat.cast_one,mul_one] using marks (coefficientMarks_mem (show 1≤k by omega))
      rw [H]
      exact (add_le_add (ih (by omega)) base).trans_eq
        (cp.add _ (marks (coefficientMarks_mem (show i≤k by omega))) _ bS
          _ (marks (coefficientMarks_mem hi)) (H b).symm)
  exact all k le_rfl

private noncomputable def omegaBlockBufferTerm (k j : ℕ) (r : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) k (sourceBufferTerm j r)

private theorem omegaBlockBufferTerm_ok {a r : O} (ea : (ω:O)^a=a) {k : ℕ} (kp : 0<k) (j : ℕ) (ra : r<a) :
    (omegaBlockBufferTerm k j r).Valid a ∧ (omegaBlockBufferTerm k j r).val a=(a*ω)*(k:O)+(a*(j:O)+r) := by
  let s := BandTerm.node .root 1 (.old 1)
  have a1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have sv : s.val a=a+1 := by simp [s,BandTerm.val,ea]
  have sV : s.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<1 ∧ 1<ω^a ∧ a<s.val a
    rw [ea,sv]
    exact ⟨trivial,a1,le_rfl,by decide,a1,lt_add_one _⟩
  have ex : (ω:O)^(s.val a)=a*ω := by rw [sv,←epsilon_mul_omega_as_power ea]
  have large : a<a*ω := by
    simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ea)).strictMono one_lt_omega0
  obtain ⟨tail,tv⟩ := source_buffer_term ea j ra
  have val : (omegaBlockBufferTerm k j r).val a=(a*ω)*(k:O)+(a*(j:O)+r) := by
    change ω^(s.val a)*(k:O)+(sourceBufferTerm j r).val a=_
    rw [ex,tv]
  have K : (1:O)≤(k:O) := by exact_mod_cast kp
  refine ⟨⟨sV,tail,?_,kp,?_,?_⟩,val⟩
  · rw [sv]
    exact le_self_add
  · rw [tv,ex]
    exact atom_buffer_lt_omega ea j ra
  · change a<(omegaBlockBufferTerm k j r).val a
    rw [val]
    exact large.trans_le ((by simpa only [mul_one] using
      (isNormal_mul_right (epsilon_pos ea |>.trans large)).monotone K : a*ω≤(a*ω)*(k:O)).trans le_self_add)

private noncomputable def copiesOmegaBlockOffsetTerm (c k j : ℕ) (r : O) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c (omegaBlockBufferTerm k j r)

private theorem copiesOmegaBlockOffsetTerm_ok {a r : O} (ea : (ω:O)^a=a)
    {c k : ℕ} (c0 : 0<c) (kp : 0<k) (j : ℕ) (ra : r<a) :
    (copiesOmegaBlockOffsetTerm c k j r).Valid a ∧
      (copiesOmegaBlockOffsetTerm c k j r).val a=doubleOmegaCopiesOmegaBlocks c k j a+r := by
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  obtain ⟨tail,te⟩ := omegaBlockBufferTerm_ok ea kp j ra
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have eq' : (copiesOmegaBlockOffsetTerm c k j r).val a=doubleOmegaCopiesOmegaBlocks c k j a+r := by
    simp only [copiesOmegaBlockOffsetTerm,BandTerm.val,ex,te,doubleOmegaCopiesOmegaBlocks,doubleOmegaCopies,add_assoc]
  refine ⟨⟨head,tail,?_,c0,?_,?_⟩,eq'⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · rw [te,ex]
    exact omega_block_buffer_lt_anchor ea k j ra
  · change a<(copiesOmegaBlockOffsetTerm c k j r).val a
    rw [eq',doubleOmegaCopiesOmegaBlocks]
    exact (source_lt_anchor ea).trans_le
      ((anchor_le_copies ea c0).trans (le_self_add.trans (le_self_add.trans le_self_add)))

/-- Protect the anchor copies and finite coefficients of the omega source block and the source. -/
theorem double_omega_blocks_short_succ_iff (hR : presents (·≤1) true R)
    {c k : ℕ} (c2 : 2≤c) (kp : 0<k) (j : ℕ) {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    R 1 a (doubleOmegaCopiesOmegaBlocks c k j a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopiesOmegaBlocks c k j d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach p pa
    let A := doubleOmegaAnchor a
    let B := doubleOmegaCopies c a
    let G := a*ω
    let L := G*(k:O)
    let J := a*(j:O)
    let U := B+L
    let S := U+J
    let t := S+r
    let ca := coefficientMarks A c
    let cg := coefficientMarks G k
    let cj := coefficientMarks a j
    let cf := ca∪cg∪cj
    let F : Finset O := (((({0,1,p,a,a+1,r,A,B,G,L,J,U,S,t} : Finset O)∪cf)∪
      nestedCopyMarkers a 0)∪omegaMultipleMarkers a 2)∪multipleSuccessorMarkers a 2 1
    have aA : a<A := source_lt_anchor ea
    have AB : A≤B := anchor_le_copies ea c0
    have St : S≤t := le_self_add
    have Ut : U≤t := le_self_add.trans St
    have Bt : B≤t := le_self_add.trans Ut
    have Ga : G≤A := by
      simpa only [G,A,Nat.cast_zero,mul_zero,add_zero,Nat.cast_one,mul_one] using
        (omega_block_buffer_lt_anchor (r:=0) ea 1 0 (epsilon_pos ea)).le
    have La : L≤A := by
      simpa only [G,L,A,Nat.cast_zero,mul_zero,add_zero] using
        (omega_block_buffer_lt_anchor (r:=0) ea k 0 (epsilon_pos ea)).le
    have Ja : J≤A := by
      have bound := atom_buffer_lt_omega (r:=0) ea j (epsilon_pos ea)
      simpa only [J,add_zero] using bound.le.trans Ga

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
    have star : doubleOmegaCopiesOmegaBlocks c k j a+(r+1)=Order.succ t := by
      simp only [t,S,U,J,L,G,B,doubleOmegaCopiesOmegaBlocks,Order.succ_eq_add_one,add_assoc]
    have aB : a<B := aA.trans_le AB
    have bound (x : O) (hx : x∈F) : x<doubleOmegaCopiesOmegaBlocks c k j a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      have at' : a≤t := aB.le.trans Bt
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans at'
              · exact pa.le.trans at'
              · exact at'
              · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt aB).trans Bt
              · exact ra.le.trans at'
              · exact AB.trans Bt
              · exact Bt
              · exact Ga.trans (AB.trans Bt)
              · exact La.trans (AB.trans Bt)
              · exact Ja.trans (AB.trans Bt)
              · exact Ut
              · exact St
              · rfl
            · rcases Finset.mem_union.mp hx with hx|hx
              · rcases Finset.mem_union.mp hx with hx|hx
                · exact (coefficientMarks_le hx).trans Bt
                · exact (coefficientMarks_le hx).trans (La.trans (AB.trans Bt))
              · exact (coefficientMarks_le hx).trans (Ja.trans (AB.trans Bt))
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
    have fG : G∈F := by simp [F]
    have fL : L∈F := by simp [F]
    have fJ : J∈F := by simp [F]
    have fU : U∈F := by simp [F]
    have fS : S∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have mc : coefficientMarks A c⊆F := fun _ h=>by simp [F,cf,ca,h]
    have mg : coefficientMarks G k⊆F := fun _ h=>by simp [F,cf,cg,h]
    have mj : coefficientMarks a j⊆F := fun _ h=>by simp [F,cf,cj,h]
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
    have keep0 : f 0=0 := fix 0 f0 (epsilon_pos ea)
    have first := protect_coefficients C keep0 mc one
    have absorb : a+G=G := Ordinal.add_eq_right_iff_mul_omega0_le.mpr le_rfl
    have lowerG : (f a)*ω≤f G :=
      Ordinal.add_eq_right_iff_mul_omega0_le.mp (C.add _ fa _ fG _ fG absorb)
    have blocks := protect_coefficients C keep0 mg lowerG
    have atoms := protect_coefficients C keep0 mj (le_refl (f a))
    have uE := C.add _ fB _ fL _ fU (show B+L=U from rfl)
    have sE := C.add _ fU _ fJ _ fS (show U+J=S from rfl)
    have tE := C.add _ fS _ fr _ ft (show S+r=t from rfl)
    have low : doubleOmegaCopiesOmegaBlocks c k j (f a)+r≤f t := by
      rw [←tE,←sE,←uE,fix r fr ra]
      exact add_le_add_left (add_le_add (add_le_add first blocks) atoms) _
    have reachD := C.row 1 le_rfl _ fa _ ft orig
    exact ⟨f a,dp,hf a fa,dr,de,rowOne_between hR le_rfl
      ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans (le_self_add.trans (le_self_add.trans le_self_add)))) low reachD⟩
  · intro cof
    obtain ⟨V,E⟩ := copiesOmegaBlockOffsetTerm_ok ea c0 kp j ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea V (show (copiesOmegaBlockOffsetTerm c k j r).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,dp,da,dr,de,reach⟩ := cof p hp
      obtain ⟨v,e⟩ := copiesOmegaBlockOffsetTerm_ok de c0 kp j dr
      exact ⟨d,da,dp,de,v,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H


end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_blocks_short_succ_iff
