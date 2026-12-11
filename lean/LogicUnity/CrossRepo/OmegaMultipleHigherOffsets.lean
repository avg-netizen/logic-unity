import LogicUnity.CrossRepo.OmegaMultipleOffsets

/-! Short successor offsets under a finite multiple of omega with
an arbitrary protected polynomial in lower finite omega bands. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem higherPower_lt_omegaMultiple {a : O} (ea : (ω:O)^a=a)
    {k : ℕ} (kp : 2≤k) (N : ℕ) : higherOmegaPower a N<omegaMultiplePower a k := by
  apply (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono
  have sum : (ω:O)*2=ω+ω := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have low : (ω:O)+(N:O)<ω+ω := (isNormal_add_right (ω:O)).strictMono (natCast_lt_omega0 N)
  exact low.trans_le (sum ▸ mul_le_mul_right (show (2:O)≤(k:O) by exact_mod_cast kp) _)

private theorem earlier_markers_mono {a : O} {i n : ℕ} (hi : i≤n) :
    higherOmegaCopyMarkers a i⊆higherOmegaCopyMarkers a n := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with x|x
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)

private theorem omega_multiple_higher_term {N d : ℕ} {floor : O} {V : O→O}
    (P : ProtectedHigherOmegaTail R N d floor V) {k : ℕ} (kp : 2≤k) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧ ∀ {a r : O},
      (ω : O)^a=a → floor<a → r<a → (T r).Valid a ∧ (T r).val a=omegaMultiplePower a k+V a+r := by
  obtain ⟨U,hu⟩ := P.term
  let T r := BandTerm.node (omegaMultipleExpTerm k) 1 (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  obtain ⟨head,headEq⟩ := omegaMultiple_exp_term ea (show 0<k by omega)
  obtain ⟨tail,tailEq⟩ := hu ea ua ra
  have ex : (ω : O)^((omegaMultipleExpTerm k).val a)=omegaMultiplePower a k := by rw [headEq,omegaMultiplePower_as_pure ea]
  have val : (T r).val a=omegaMultiplePower a k+V a+r := by
    change ω^((omegaMultipleExpTerm k).val a)*((1:ℕ):O)+(U r).val a=_
    rw [ex,Nat.cast_one,mul_one,tailEq,add_assoc]
  have low : a≤(omegaMultipleExpTerm k).val a := by
    rw [headEq,←epsilon_mul_omega_as_power ea]
    have P0 : a≤a*ω := by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le a
    have L : a*ω≤a*ω*k := by
      simpa only [mul_one] using mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast (show 1≤k by omega)) (a*ω)
    exact P0.trans L
  have sq := (higherPower_lt_omegaMultiple ea kp N).le
  refine ⟨⟨head,tail,low,by decide,?_,?_⟩,val⟩
  · rw [tailEq,ex]
    exact (P.small ea ua ra).trans_le sq
  · rw [val]
    exact (omegaMultiplePower_gt_source ea (by omega : 0<k)).trans_le (le_self_add.trans le_self_add)

/-- Reflect a short successor offset by preserving the omega-power
sentinel, the earlier square partner, and the old source coefficient. -/
theorem omega_multiple_higher_succ_iff (hR : presents (· ≤ 1) true R) {k : ℕ} (kp : 2≤k)
    {N D : ℕ} {floor : O} {V : O→O} (P : ProtectedHigherOmegaTail R N D floor V)
    {a buf r : O} (ea : (ω : O)^a=a) (fa0 : floor<a) (bU : buf≤1)
    (room : omegaMultiplePower a k+(a+1)≤omegaMultiplePolynomialTop k V buf a) (ra : r<a) :
    R 1 a (omegaMultiplePolynomialTop k V buf a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω : O)^d=d ∧
      R 1 d (omegaMultiplePolynomialTop k V buf d+r) := by
  classical
  have small {d r : O} (de : (ω : O)^d=d) (rd : r<d) : buf+r<d :=
    (de ▸ isPrincipal_add_omega0_opow d : IsPrincipal (·+·) d)
      (bU.trans_lt (one_lt_omega0.trans (omega_lt_of_epsilon de))) rd
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := P.trace ea fa0
    let b := omegaMultiplePower a k
    let v := b+(a+1)
    let q := buf+r
    let t := (b+V a)+q
    let W := b+V a
    let F : Finset O := (({0,1,p,a,a+1,b,v,floor,r,q,W,t} : Finset O)∪S)∪nestedCopyMarkers a D∪omegaMultipleMarkers a k∪higherOmegaCopyMarkers a N
    have qa : q<a := small ea ra
    have ab : a<b := omegaMultiplePower_gt_source ea (by omega : 0<k)
    have sqEnd : nestedPower a D+a≤b := by
      have h3 : nestedPower a (D+1)≤b :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          ((natCast_lt_omega0 (D+1+2)).le.trans (by
            simpa only [mul_one] using mul_le_mul_right
              (show (1:O)≤(k:O) by exact_mod_cast (show 1≤k by omega)) (ω:O)))
      exact (epsilon_nestedPower_separated ea (Nat.lt_succ_self D)).le.trans h3
    have sq : nestedPower a D≤b := le_self_add.trans sqEnd
    have bw : b≤W := le_self_add
    have wt : W≤t := le_self_add
    have bt := bw.trans wt
    have vt : v≤t := room.trans (by
      change W+buf≤W+(buf+r)
      rw [←add_assoc]
      exact le_self_add)
    have star : omegaMultiplePolynomialTop k V buf a+(r+1)=Order.succ t := by
      simp only [omegaMultiplePolynomialTop,Order.succ_eq_add_one,W,t,q,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<omegaMultiplePolynomialTop k V buf a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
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
              · exact le_add_self.trans vt
              · exact bt
              · exact vt
              · exact fa0.le.trans (ab.le.trans bt)
              · exact ra.le.trans (ab.le.trans bt)
              · exact qa.le.trans (ab.le.trans bt)
              · exact wt
              · rfl
            · exact (cap _ hx).le.trans ((higherPower_lt_omegaMultiple ea kp N).le.trans bt)
          · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans bt)
        · exact (omegaMultipleMarkers_le ea hx).trans vt
      · have H := higherOmegaCopyMarkers_le ea hx
        have U : higherOmegaPowerEnd a N≤v := by
          unfold higherOmegaPowerEnd
          apply add_le_add (higherPower_lt_omegaMultiple ea kp N).le
          split <;> simp [le_self_add]
        exact H.trans (U.trans vt)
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
    have inc : S⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have incM : nestedCopyMarkers a D⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incO : omegaMultipleMarkers a k⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incH : higherOmegaCopyMarkers a N⊆F := fun _ hx=>Finset.mem_union_right _ hx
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
    have bBound : omegaMultiplePower (f a) k≤f b :=
      protected_omegaMultiplePowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C k (by omega)
        (fun i _ ik=>⟨incO (omegaMultiple_mem_markers ik).1, incO (omegaMultiple_mem_markers ik).2⟩)
    have powH (i : ℕ) (hi : i<N) : higherOmegaPower (f a) i≤f (higherOmegaPower a i) :=
      protected_higherOmegaPowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C i
        ((earlier_markers_mono hi.le).trans incH)
    have tail := force f (C.restrict inc) (fun _ hx=>fix _ (inc hx)) de du (fun i hi=>power i hi.le) powH
    have wE := C.add _ fb _ (inc uS) _ fw (show b+V a=W from rfl)
    have tE := C.add _ fw _ fq _ ft (show W+q=t from rfl)
    have low : omegaMultiplePolynomialTop k V buf (f a)+r≤f t := by
      rw [←tE,←wE,fix q fq qa,omegaMultiplePolynomialTop,add_assoc]
      exact add_le_add_left (add_le_add bBound tail) _
    have reachD := C.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (ab.le.trans bt) (bound t ft).le reach)
    exact ⟨f a,dp,hf a fa,du,dr,de,rowOne_between hR le_rfl
      ((omegaMultiplePower_gt_source de (by omega : 0<k)).le.trans (le_self_add.trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨T,new,term⟩ := omega_multiple_higher_term P kp
    let q := buf+r
    have qa : q<a := small ea ra
    obtain ⟨tV,tE⟩ := term ea fa0 qa
    have E (b : O) : omegaMultiplePower b k+V b+q=omegaMultiplePolynomialTop k V buf b+r := by
      simp only [omegaMultiplePolynomialTop,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨d,dp,da,du,dr,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := term de du (small de dr)
      exact ⟨d,da,dp,de,dV,(dE.trans (E d)) ▸ reach⟩)
    rw [tE,E a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_multiple_higher_succ_iff
