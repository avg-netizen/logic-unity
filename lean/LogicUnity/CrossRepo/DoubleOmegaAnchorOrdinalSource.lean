import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSquaredMinimum

/-! Use the original protected pure-scale trace to isolate an
arbitrary small ordinal source coefficient beneath two anchors. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
set_option maxHeartbeats 2500000
variable {R : Rows}

noncomputable def doubleOmegaCopiesOrdinalSource (c : ℕ) (m a : O) : O :=
  doubleOmegaCopies c a+a*m

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have T : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using
    (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone T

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

private theorem ordinal_buffer_lt_anchor {a r m : O} (ea : (ω:O)^a=a)
    (ma : m<a) (ra : r<a) : a*m+r<doubleOmegaAnchor a := by
  have s : a*m+r<a*(m+1) := by
    rw [mul_add,mul_one]
    exact (isNormal_add_right _).strictMono ra
  have s2 : a*(m+1)≤a*a := by
    rw [←Order.succ_eq_add_one]
    exact mul_le_mul_right (Order.succ_le_of_lt ma) a
  have H : a*a=a^(2:O) := by
    rw [show (2:O)=Order.succ 1 by rw [Order.succ_eq_add_one]; norm_num,opow_succ,opow_one]
  have w2 : ω≤(ω:O)*2 := by
    simpa only [mul_one] using (isNormal_mul_right omega0_pos).monotone (by norm_num : (1:O)≤2)
  have e : (2:O)<ω*2+1 := (natCast_lt_omega0 2).trans_le (w2.trans le_self_add)
  have b : a^(2:O)<doubleOmegaAnchor a := by
    simpa only [doubleOmegaAnchor,multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
      (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono e
  exact s.trans_le (s2.trans (H.symm ▸ b).le)

private noncomputable def ordinalSourceHead (e : O) : BandTerm :=
  if e=0 then .root else .node .root 1 (.old e)

private theorem ordinalSourceHead_ok {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    (ordinalSourceHead e).Valid a ∧ a≤(ordinalSourceHead e).val a ∧
      (ω:O)^((ordinalSourceHead e).val a)=a*ω^e := by
  by_cases ez : e=0
  · subst e
    simp [ordinalSourceHead,BandTerm.Valid,BandTerm.val,ea]
  have v : (ordinalSourceHead e).val a=a+e := by
    simp [ordinalSourceHead,ez,BandTerm.val,ea]
  refine ⟨?_,?_,?_⟩
  · simp only [ordinalSourceHead,if_neg ez,BandTerm.Valid,BandTerm.val,ea,Nat.cast_one,mul_one,true_and,le_refl,Nat.zero_lt_succ]
    exact ⟨eA,eA,lt_add_of_pos_right a (pos_of_ne_zero ez)⟩
  · rw [v]
    exact le_self_add
  · rw [v,opow_add,ea]

private noncomputable def sourceCoefficient (m : O) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp (div_opow_log_lt m one_lt_omega0))

private theorem sourceCoefficient_spec (m : O) : m/ω^(log ω m)=(sourceCoefficient m:O) :=
  Classical.choose_spec (Ordinal.lt_omega0.mp (div_opow_log_lt m one_lt_omega0))

private noncomputable def ordinalSourceTerm (m r : O) : BandTerm :=
  if m=0 then .old r else if m=1 ∧ r=0 then .root else
    .node (ordinalSourceHead (log ω m)) (sourceCoefficient m)
      (ordinalSourceTerm (m%ω^(log ω m)) r)
termination_by m
decreasing_by exact mod_opow_log_lt_self _ ‹m≠0›

private theorem ordinal_source_term_ok {a r m : O} (ea : (ω:O)^a=a) (ma : m<a) (ra : r<a) :
    (ordinalSourceTerm m r).Valid a ∧ (ordinalSourceTerm m r).val a=a*m+r := by
  induction m using WellFoundedLT.induction with
  | ind m ih=>
    rw [ordinalSourceTerm]
    by_cases mz : m=0
    · simp [mz,BandTerm.Valid,BandTerm.val,ra]
    by_cases mr : m=1 ∧ r=0
    · obtain ⟨rfl,rfl⟩ := mr
      simp [BandTerm.Valid,BandTerm.val]
    let e := log ω m
    let b := (ω:O)^e
    let q := m%b
    have qlt : q<m := mod_opow_log_lt_self _ mz
    have qb : q<b := Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    let n := sourceCoefficient m
    have hn : m/b=(n:O) := sourceCoefficient_spec m
    have np : 0<n := by
      have hp := div_opow_log_pos ω mz
      rw [hn] at hp
      exact_mod_cast hp
    have eq : b*(n:O)+q=m := by rw [←hn]; exact Ordinal.div_add_mod _ _
    have eA : e<a := (log_le_self _ _).trans_lt ma
    obtain ⟨pV,Plo,ex⟩ := ordinalSourceHead_ok ea eA
    obtain ⟨uV,uE⟩ := ih q qlt (qlt.trans ma)
    simp only [if_neg mz,if_neg mr]
    change (BandTerm.node (ordinalSourceHead e) n (ordinalSourceTerm q r)).Valid a ∧ _=_
    have val : (BandTerm.node (ordinalSourceHead e) n (ordinalSourceTerm q r)).val a=a*m+r := by
      change ω^((ordinalSourceHead e).val a)*(n:O)+(ordinalSourceTerm q r).val a=_
      rw [ex,uE,mul_assoc,←add_assoc,←mul_add,eq]
    have ulim : (ordinalSourceTerm q r).val a<ω^((ordinalSourceHead e).val a) := by
      rw [uE,ex]
      calc a*q+r<a*q+a := (isNormal_add_right _).strictMono ra
        _=a*Order.succ q := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _≤a*b := mul_le_mul_right (Order.succ_le_of_lt qb) _
    have high : a<a*m+r := by
      by_cases m1 : m=1
      · have rp : 0<r := pos_of_ne_zero fun h=>mr ⟨m1,h⟩
        simpa only [m1,mul_one] using lt_add_of_pos_right a rp
      · have M : (1:O)<m := lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_of_ne_zero mz)) (Ne.symm m1)
        exact (show a<a*m by simpa only [mul_one] using
          (isNormal_mul_right (epsilon_pos ea)).strictMono M).trans_le le_self_add
    exact ⟨⟨pV,uV,Plo,np,ulim,val.symm ▸ high⟩,val⟩

private noncomputable def copiesOrdinalSourceTerm (c : ℕ) (U : BandTerm) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c U

private theorem copiesOrdinalSourceTerm_ok {a r m : O} (ea : (ω:O)^a=a)
    {c : ℕ} (c0 : 0<c) (ma : m<a) (ra : r<a) :
    let U := copiesOrdinalSourceTerm c (ordinalSourceTerm m r)
    U.IsNew ∧ U.Valid a ∧ U.val a=doubleOmegaCopiesOrdinalSource c m a+r := by
  let T := ordinalSourceTerm m r
  let U := copiesOrdinalSourceTerm c T
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  obtain ⟨tail,te⟩ := ordinal_source_term_ok ea ma ra
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have eq' : U.val a=doubleOmegaCopiesOrdinalSource c m a+r := by
    simp only [U,T,copiesOrdinalSourceTerm,BandTerm.val,ex,te,doubleOmegaCopiesOrdinalSource,doubleOmegaCopies,add_assoc]
  refine ⟨trivial,⟨head,tail,?_,c0,?_,?_⟩,eq'⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · rw [te,ex]
    exact ordinal_buffer_lt_anchor ea ma ra
  · change a<U.val a
    rw [eq',doubleOmegaCopiesOrdinalSource]
    exact (source_lt_anchor ea).trans_le ((anchor_le_copies ea c0).trans (le_self_add.trans le_self_add))

/-- Protect the anchor copies and any fixed coefficient below the epsilon source. -/
theorem double_omega_ordinal_source_short_succ_iff (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) {m a r : O} (ea : (ω:O)^a=a) (m0 : m≠0) (ma : m<a) (ra : r<a) :
    R 1 a (doubleOmegaCopiesOrdinalSource c m a+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ m<d ∧ r<d ∧ (ω:O)^d=d ∧ R 1 d (doubleOmegaCopiesOrdinalSource c m d+r) := by
  classical
  have c0 : 0<c := by omega
  constructor
  · intro reach p pa
    let A := doubleOmegaAnchor a
    let B := doubleOmegaCopies c a
    let G := a*m
    let S := B+G
    let t := S+r
    let ca := coefficientMarks A c
    obtain ⟨q,qa,qRoot,qTerm,qBound,_,qProtect⟩ :=
      finite_protected_pure_scale_trace hR ea le_rfl (nextEpsLevel_isLeast hR a 0).1.2
        m (pos_of_ne_zero (show m≠0 from m0)) ma
    let cf := ca∪q
    let F : Finset O := (((({0,1,p,a,a+1,r,m,A,B,G,S,t} : Finset O)∪cf)∪
      nestedCopyMarkers a 0)∪omegaMultipleMarkers a 2)∪multipleSuccessorMarkers a 2 1
    have aA : a<A := source_lt_anchor ea
    have AB : A≤B := anchor_le_copies ea c0
    have St : S≤t := le_self_add
    have Bt : B≤t := le_self_add.trans St
    have Ga : G≤A := by
      simpa only [G,A,add_zero] using (ordinal_buffer_lt_anchor (r:=0) ea ma (epsilon_pos ea)).le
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
    have star : doubleOmegaCopiesOrdinalSource c m a+(r+1)=Order.succ t := by
      simp only [t,S,G,B,doubleOmegaCopiesOrdinalSource,Order.succ_eq_add_one,add_assoc]
    have aB : a<B := aA.trans_le AB
    have bound (x : O) (hx : x∈F) : x<doubleOmegaCopiesOrdinalSource c m a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      have at' : a≤t := aB.le.trans Bt
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans at'
              · exact pa.le.trans at'
              · exact at'
              · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt aB).trans Bt
              · exact ra.le.trans at'
              · exact ma.le.trans at'
              · exact AB.trans Bt
              · exact Bt
              · exact Ga.trans (AB.trans Bt)
              · exact St
              · rfl
            · rcases Finset.mem_union.mp hx with hx|hx
              · exact (coefficientMarks_le hx).trans Bt
              · have H := qBound _ hx
                rw [ea] at H
                exact H.trans ((ordinal_buffer_lt_anchor ea ma ((scaleTail_le m).trans_lt ma)).le.trans (AB.trans Bt))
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
    have fm : m∈F := by simp [F]
    have fG : G∈F := by simp [F]
    have fS : S∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have mc : coefficientMarks A c⊆F := fun _ h=>by simp [F,cf,ca,h]
    have mq : q⊆F := fun _ h=>by simp [F,cf,h]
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
    have md : m<f a := (fix m fm ma) ▸ lt fm fa ma
    have blocks := qProtect f (C.restrict mq) (fun x hx xa=>fix x (mq hx) xa)
      de md (f a) le_rfl (nextEpsLevel_isLeast hR (f a) 0).1.2 (by rw [de,ea])
    rw [de,ea] at blocks
    have sE := C.add _ fB _ fG _ fS (show B+G=S from rfl)
    have tE := C.add _ fS _ fr _ ft (show S+r=t from rfl)
    have low : doubleOmegaCopiesOrdinalSource c m (f a)+r≤f t := by
      rw [←tE,←sE,fix r fr ra]
      exact add_le_add_left (add_le_add first blocks) _
    have reachD := C.row 1 le_rfl _ fa _ ft orig
    exact ⟨f a,dp,hf a fa,md,dr,de,rowOne_between hR le_rfl
      ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨new,vok,E⟩ := copiesOrdinalSourceTerm_ok ea c0 ma ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea vok new (by
      intro p hp
      obtain ⟨d,dp,da,md,rd,de,reach⟩ := cof p hp
      obtain ⟨_,ok,e⟩ := copiesOrdinalSourceTerm_ok de c0 md rd
      exact ⟨d,da,dp,de,ok,e.symm ▸ reach⟩)
    rw [E,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.double_omega_ordinal_source_short_succ_iff
