import LogicUnity.CrossRepo.DoubleOmegaAnchorSourceCoefficients

/-! One finite absorption marker protects the entire omega block
of sources, including when it sits below two larger anchors. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def doubleOmegaCopiesOmegaSource (c : ℕ) (a : O) : O :=
  doubleOmegaCopies c a+a*ω

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have T : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using
    (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone T

private theorem omegaSourceBuffer_lt_anchor {a r : O} (ea : (ω:O)^a=a)
    (ra : r<a) : a*ω+r<doubleOmegaAnchor a := by
  have s : a*ω+r<a*(ω+1) := by
    rw [mul_add,mul_one]
    exact (isNormal_add_right _).strictMono ra
  have wa : (ω:O)+1<a := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit ea).isSuccPrelimit.succ_lt (omega_lt_of_epsilon ea)
  have s2 : a*(ω+1)<a*a := (isNormal_mul_right (epsilon_pos ea)).strictMono wa
  have H : a*a=a^(2:O) := by
    rw [show (2:O)=Order.succ 1 by rw [Order.succ_eq_add_one]; norm_num,opow_succ,opow_one]
  have w2 : ω≤(ω:O)*2 := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone (by norm_num : (1:O)≤2)
  have e : (2:O)<ω*2+1 := (natCast_lt_omega0 2).trans_le (w2.trans le_self_add)
  have b : a^(2:O)<doubleOmegaAnchor a := by
    simpa only [doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono e
  exact s.trans (s2.trans (H.symm ▸ b))

private noncomputable def omegaSourceBufferTerm (r : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) 1 (.old r)

private theorem omegaSourceBufferTerm_ok {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    (omegaSourceBufferTerm r).Valid a ∧ (omegaSourceBufferTerm r).val a=a*ω+r := by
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
  have val : (omegaSourceBufferTerm r).val a=a*ω+r := by
    change ω^(s.val a)*((1:ℕ):O)+r=a*ω+r
    rw [ex,Nat.cast_one,mul_one]
  refine ⟨⟨sV,ra,?_,by decide,?_,?_⟩,val⟩
  · rw [sv]
    exact le_self_add
  · rw [ex]
    exact ra.trans large
  · change a<(omegaSourceBufferTerm r).val a
    rw [val]
    exact large.trans_le le_self_add

private noncomputable def copiesOmegaSourceOffsetTerm (c : ℕ) (r : O) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c (omegaSourceBufferTerm r)

private theorem copiesOmegaSourceOffsetTerm_ok {a r : O} (ea : (ω:O)^a=a)
    {c : ℕ} (c0 : 0<c) (ra : r<a) :
    (copiesOmegaSourceOffsetTerm c r).Valid a ∧
      (copiesOmegaSourceOffsetTerm c r).val a=doubleOmegaCopiesOmegaSource c a+r := by
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  obtain ⟨tail,te⟩ := omegaSourceBufferTerm_ok ea ra
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have eq' : (copiesOmegaSourceOffsetTerm c r).val a=doubleOmegaCopiesOmegaSource c a+r := by
    simp only [copiesOmegaSourceOffsetTerm,BandTerm.val,ex,te,doubleOmegaCopiesOmegaSource,doubleOmegaCopies,add_assoc]
  refine ⟨⟨head,tail,?_,c0,?_,?_⟩,eq'⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · rw [te,ex]
    exact omegaSourceBuffer_lt_anchor ea ra
  · change a<(copiesOmegaSourceOffsetTerm c r).val a
    rw [eq']
    exact (source_lt_anchor ea).trans_le
      ((anchor_le_copies ea c0).trans (le_self_add.trans le_self_add))

/-- Protect the anchor copies and the infinite source block. -/
theorem double_omega_omega_source_short_succ_iff (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) {a r : O} (ea : (ω:O)^a=a) (ra : r<a) :
    R 1 a (doubleOmegaCopiesOmegaSource c a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopiesOmegaSource c d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach p pa
    let A := doubleOmegaAnchor a
    let B := doubleOmegaCopies c a
    let J := a*ω
    let S := B+J
    let t := S+r
    let ca := (Finset.range (c+1)).image (fun i : ℕ=>A*(i:O))
    let F : Finset O := (((({0,1,p,a,a+1,r,A,B,J,S,t} : Finset O)∪ca)∪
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
    have star : doubleOmegaCopiesOmegaSource c a+(r+1)=Order.succ t := by
      simp only [t,S,J,B,doubleOmegaCopiesOmegaSource,Order.succ_eq_add_one,add_assoc]
    have aB : a<B := aA.trans_le AB
    have bound (x : O) (hx : x∈F) : x<doubleOmegaCopiesOmegaSource c a+(r+1) := by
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
                  simpa only [add_zero,J,A] using (omegaSourceBuffer_lt_anchor (r:=0) ea (epsilon_pos ea)).le).trans
                  (AB.trans Bt)
              · exact St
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
    have fJ : J∈F := by simp [F]
    have fS : S∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have mc (i : ℕ) (hi : i≤c) : A*(i:O)∈F := by
      have : A*(i:O)∈ca := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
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
    have grow : a+J=J := Ordinal.add_eq_right_iff_mul_omega0_le.mpr le_rfl
    have lowerJ : (f a)*ω≤f J :=
      Ordinal.add_eq_right_iff_mul_omega0_le.mp (C.add _ fa _ fJ _ fJ grow)
    have sE := C.add _ fB _ fJ _ fS (show B+J=S from rfl)
    have tE := C.add _ fS _ fr _ ft (show S+r=t from rfl)
    have low : doubleOmegaCopiesOmegaSource c (f a)+r≤f t := by
      rw [←tE,←sE,fix r fr ra]
      exact add_le_add_left (add_le_add (mulbound c le_rfl) lowerJ) _
    have reachD := C.row 1 le_rfl _ fa _ ft orig
    exact ⟨f a,dp,hf a fa,dr,de,rowOne_between hR le_rfl
      ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨V,E⟩ := copiesOmegaSourceOffsetTerm_ok ea c0 ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea V (show (copiesOmegaSourceOffsetTerm c r).IsNew from trivial) (by
      intro p hp
      obtain ⟨d,dp,da,dr,de,reach⟩ := cof p hp
      obtain ⟨v,e⟩ := copiesOmegaSourceOffsetTerm_ok de c0 dr
      exact ⟨d,da,dp,de,v,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H


end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_omega_source_short_succ_iff
