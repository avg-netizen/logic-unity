import LogicUnity.CrossRepo.OmegaMultipleHigherOffsets
import LogicUnity.CrossRepo.OmegaMultipleSuccessorSentinels

/-! Protected short offsets after every finite successor of an
outer omega multiple, with lower finite omega bands intact. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private def finiteSourceTerm (n : ℕ) : BandTerm :=
  if n=0 then .old 0 else if n=1 then .root else .node .root n (.old 0)

private theorem finite_source_term {a : O} (ea : (ω : O)^a=a) (n : ℕ) :
    (finiteSourceTerm n).Valid a ∧ (finiteSourceTerm n).val a=a*n := by
  by_cases z : n=0
  · subst n
    simpa only [finiteSourceTerm,if_true,BandTerm.Valid,BandTerm.val,Nat.cast_zero,mul_zero,and_true] using
      epsilon_pos ea
  by_cases j : n=1
  · subst n
    simp only [finiteSourceTerm,if_neg (by decide : ¬(1:ℕ)=0),if_true,BandTerm.Valid,BandTerm.val,Nat.cast_one,mul_one,and_self]
  have ep := epsilon_pos ea
  have big : a<a*(n:O) := by
    have h : (1:O)<(n:O) := by exact_mod_cast (show 1<n by omega)
    simpa only [mul_one] using (isNormal_mul_right ep).strictMono h
  simp only [finiteSourceTerm,if_neg z,if_neg j,BandTerm.Valid,BandTerm.val,ea,add_zero,le_refl,true_and]
  exact ⟨⟨ep,by omega,ep,big⟩,trivial⟩

def multipleSuccessorExpTerm (k j : ℕ) : BandTerm :=
  .node (.node .root 1 (.old 1)) k (finiteSourceTerm j)

theorem multiple_successor_exp_term {a : O} (ea : (ω : O)^a=a) {k : ℕ} (kp : 0<k) (j : ℕ) :
    (multipleSuccessorExpTerm k j).Valid a ∧
      (multipleSuccessorExpTerm k j).val a=multipleSuccessorExponent a k j := by
  obtain ⟨⟨head,_,lower,_,_,large⟩,eq⟩ := omegaMultiple_exp_term ea kp
  obtain ⟨tail,tailEq⟩ := finite_source_term ea j
  let s := BandTerm.node .root 1 (.old 1)
  have cap : (finiteSourceTerm j).val a<(ω:O)^(s.val a) := by
    rw [tailEq,show s.val a=a+1 by simp [s,BandTerm.val,ea],←epsilon_mul_omega_as_power ea]
    exact (isNormal_mul_right (epsilon_pos ea)).strictMono (natCast_lt_omega0 j)
  have val : (multipleSuccessorExpTerm k j).val a=multipleSuccessorExponent a k j := by
    change (ω:O)^(s.val a)*k+(finiteSourceTerm j).val a=_
    rw [tailEq,show s.val a=a+1 by simp [s,BandTerm.val,ea],
      ←epsilon_mul_omega_as_power ea,multipleSuccessorExponent,mul_add,mul_assoc]
  have big : a<(multipleSuccessorExpTerm k j).val a := by
    change a<(ω:O)^(s.val a)*k+(finiteSourceTerm j).val a
    change a<(ω:O)^(s.val a)*k+0 at large
    rw [add_zero] at large
    exact large.trans_le le_self_add
  exact ⟨⟨head,tail,lower,kp,cap,big⟩,val⟩

theorem omegaMultiple_le_multipleSuccessor {a : O} (ea : (ω:O)^a=a) (k j : ℕ) :
    omegaMultiplePower a k≤multipleSuccessorPower a k j :=
  (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone le_self_add

theorem omegaMultiple_end_le_multipleSuccessor {a : O} (ea : (ω:O)^a=a) {k j : ℕ}
    (kp : 0<k) (jp : 0<j) : omegaMultipleEnd a k≤multipleSuccessorPower a k j := by
  rw [omegaMultipleEnd,←multipleSuccessorPower_zero a k]
  apply (multipleSuccessorPower_separated ea kp 0).le.trans
  apply (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
  simpa only [Nat.zero_add,Nat.cast_one] using
    add_le_add_right (by exact_mod_cast jp : (1:O)≤(j:O)) (ω*(k:O))

noncomputable def multipleSuccessorPolynomialTop (k j : ℕ) (V : O→O) (buf a : O) : O :=
  multipleSuccessorPower a k j+V a+buf

private theorem earlier_markers_mono {a : O} {i n : ℕ} (hi : i≤n) :
    higherOmegaCopyMarkers a i⊆higherOmegaCopyMarkers a n := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with x|x
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)

private theorem multiple_successor_higher_term {N d : ℕ} {floor : O} {V : O→O}
    (P : ProtectedHigherOmegaTail R N d floor V) {k : ℕ} (kp : 2≤k) (j : ℕ) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧ ∀ {a r : O},
      (ω : O)^a=a → floor<a → r<a → (T r).Valid a ∧ (T r).val a=multipleSuccessorPower a k j+V a+r := by
  obtain ⟨U,hu⟩ := P.term
  let T r := BandTerm.node (multipleSuccessorExpTerm k j) 1 (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  obtain ⟨head,headEq⟩ := multiple_successor_exp_term ea (show 0<k by omega) j
  obtain ⟨tail,tailEq⟩ := hu ea ua ra
  have ex : (ω : O)^((multipleSuccessorExpTerm k j).val a)=multipleSuccessorPower a k j := by
    rw [headEq,multipleSuccessorPower_as_pure ea]
  have val : (T r).val a=multipleSuccessorPower a k j+V a+r := by
    change ω^((multipleSuccessorExpTerm k j).val a)*((1:ℕ):O)+(U r).val a=_
    rw [ex,Nat.cast_one,mul_one,tailEq,add_assoc]
  have low : a≤(multipleSuccessorExpTerm k j).val a :=
    headEq.symm ▸ multipleSuccessorExponent_lower ea (by omega : 0<k) j
  have sq := (higherPower_lt_omegaMultiple ea kp N).le.trans (omegaMultiple_le_multipleSuccessor ea k j)
  refine ⟨⟨head,tail,low,by decide,?_,?_⟩,val⟩
  · rw [tailEq,ex]
    exact (P.small ea ua ra).trans_le sq
  · rw [val]
    exact (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).trans_le (le_self_add.trans le_self_add)

/-- Reflect a short successor offset by preserving the omega-power
sentinel, the earlier square partner, and the old source coefficient. -/
theorem multiple_successor_higher_succ_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (kp : 2≤k) {j : ℕ} (jp : 0<j)
    {N D : ℕ} {floor : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    {a buf r : O} (ea : (ω : O)^a=a) (fa0 : floor<a) (bU : buf≤1)
    (room : multipleSuccessorPowerEnd a k j≤multipleSuccessorPolynomialTop k j V buf a) (ra : r<a) :
    R 1 a (multipleSuccessorPolynomialTop k j V buf a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω : O)^d=d ∧
      R 1 d (multipleSuccessorPolynomialTop k j V buf d+r) := by
  classical
  have small {d r : O} (de : (ω : O)^d=d) (rd : r<d) : buf+r<d :=
    (de ▸ isPrincipal_add_omega0_opow d : IsPrincipal (·+·) d)
      (bU.trans_lt (one_lt_omega0.trans (omega_lt_of_epsilon de))) rd
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := P.trace ea fa0
    let b := multipleSuccessorPower a k j
    let v := multipleSuccessorPowerEnd a k j
    let q := buf+r
    let t := (b+V a)+q
    let W := b+V a
    let F : Finset O := (({0,1,p,a,a+1,b,v,floor,r,q,W,t} : Finset O)∪S)∪nestedCopyMarkers a D∪omegaMultipleMarkers a k∪higherOmegaCopyMarkers a N∪multipleSuccessorMarkers a k j
    have qa : q<a := small ea ra
    have ab : a<b := epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j
    have old : omegaMultipleEnd a k≤b := omegaMultiple_end_le_multipleSuccessor ea (by omega) jp
    have oldBase : omegaMultiplePower a k≤b := omegaMultiple_le_multipleSuccessor ea k j
    have sqEnd : nestedPower a D+a≤b := by
      have h3 : nestedPower a (D+1)≤b :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          ((natCast_lt_omega0 (D+1+2)).le.trans (by
            simpa only [mul_one] using mul_le_mul_right
              (show (1:O)≤(k:O) by exact_mod_cast (show 1≤k by omega)) (ω:O))) |>.trans oldBase
      exact (epsilon_nestedPower_separated ea (Nat.lt_succ_self D)).le.trans h3
    have sq : nestedPower a D≤b := le_self_add.trans sqEnd
    have bw : b≤W := le_self_add
    have wt : W≤t := le_self_add
    have bt := bw.trans wt
    have vt : v≤t := room.trans (by
      change W+buf≤W+(buf+r)
      rw [←add_assoc]
      exact le_self_add)
    have star : multipleSuccessorPolynomialTop k j V buf a+(r+1)=Order.succ t := by
      simp only [multipleSuccessorPolynomialTop,Order.succ_eq_add_one,W,t,q,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<multipleSuccessorPolynomialTop k j V buf a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      ·
        rcases Finset.mem_union.mp hx with hx|hx
        ·
          rcases Finset.mem_union.mp hx with hx|hx
          ·
            rcases Finset.mem_union.mp hx with hx|hx
            · rcases Finset.mem_union.mp hx with hx|hx
              · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
                rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact zero_le
                · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans (ab.le.trans bt)
                · exact pa.le.trans (ab.le.trans bt)
                · exact ab.le.trans bt
                · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt ab).trans bt
                · exact bt
                · exact vt
                · exact fa0.le.trans (ab.le.trans bt)
                · exact ra.le.trans (ab.le.trans bt)
                · exact qa.le.trans (ab.le.trans bt)
                · exact wt
                · rfl
              · exact (cap _ hx).le.trans ((higherPower_lt_omegaMultiple ea kp N).le.trans (oldBase.trans bt))
            · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans bt)
          · exact (omegaMultipleMarkers_le ea hx).trans (old.trans bt)
        · have H := higherOmegaCopyMarkers_le ea hx
          have U : higherOmegaPowerEnd a N≤omegaMultipleEnd a k := by
            unfold higherOmegaPowerEnd omegaMultipleEnd
            apply add_le_add (higherPower_lt_omegaMultiple ea kp N).le
            split <;> simp [le_self_add]
          exact H.trans (U.trans (old.trans bt))
      · exact (multipleSuccessorMarkers_le ea (by omega) hx).trans vt
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have f1 : (1:O)∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fa1 : a+1∈F := by simp [F]
    have fb : b∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have fu : floor∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fq : q∈F := by simp [F]
    have fw : W∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have inc : S⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))
    have incM : nestedCopyMarkers a D⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have incO : omegaMultipleMarkers a k⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incH : higherOmegaCopyMarkers a N⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incJ : multipleSuccessorMarkers a k j⊆F := fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have dp : p<f a := (fix p fp pa) ▸ lt fp fa pa
    have du : floor<f a := (fix floor fu fa0) ▸ lt fu fa fa0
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
    have sqB : nestedPower a D+a∈F := incM (nestedEnd_mem_markers le_rfl)
    have orig := rowOne_between hR le_rfl ab.le
      (bound b fb).le reach
    have origSq := rowOne_between hR le_rfl
      ((epsilon_lt_nestedPower ea D).le.trans le_self_add) sqEnd orig
    obtain ⟨de,power⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt dp) incM C origSq
    have bBound : multipleSuccessorPower (f a) k j≤f b :=
      protected_multipleSuccessorPowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C (by omega) j incO incJ
    have powH (i : ℕ) (hi : i<N) : higherOmegaPower (f a) i≤f (higherOmegaPower a i) :=
      protected_higherOmegaPowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C i
        ((earlier_markers_mono hi.le).trans incH)
    have tail := force f (C.restrict inc) (fun _ hx=>fix _ (inc hx)) de du (fun i hi=>power i hi.le) powH
    have wE := C.add _ fb _ (inc uS) _ fw (show b+V a=W from rfl)
    have tE := C.add _ fw _ fq _ ft (show W+q=t from rfl)
    have low : multipleSuccessorPolynomialTop k j V buf (f a)+r≤f t := by
      rw [←tE,←wE,fix q fq qa,multipleSuccessorPolynomialTop,add_assoc]
      exact add_le_add_left (add_le_add bBound tail) _
    have reachD := C.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (ab.le.trans bt) (bound t ft).le reach)
    exact ⟨f a,dp,hf a fa,du,dr,de,rowOne_between hR le_rfl
      ((epsilon_lt_multipleSuccessorPower de (by omega : 0<k) j).le.trans (le_self_add.trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨T,new,term⟩ := multiple_successor_higher_term P kp j
    let q := buf+r
    have qa : q<a := small ea ra
    obtain ⟨tV,tE⟩ := term ea fa0 qa
    have E (b : O) : multipleSuccessorPower b k j+V b+q=multipleSuccessorPolynomialTop k j V buf b+r := by
      simp only [multipleSuccessorPolynomialTop,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨d,dp,da,du,dr,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := term de du (small de dr)
      exact ⟨d,da,dp,de,dV,(dE.trans (E d)) ▸ reach⟩)
    rw [tE,E a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.multiple_successor_higher_succ_iff
