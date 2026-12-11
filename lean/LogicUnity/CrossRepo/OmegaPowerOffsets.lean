import LogicUnity.CrossRepo.OmegaPowerSentinel

/-! Short and full source offsets after the first infinite power.
The extra unit in its actual cap provides the finite sentinel. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private def omegaExpTerm : BandTerm := .node (.node .root 1 (.old 1)) 1 (.old 0)

private theorem omega_exp_term {a : O} (ea : (ω : O)^a=a) :
    omegaExpTerm.Valid a ∧ omegaExpTerm.val a=a*ω := by
  let s := BandTerm.node .root 1 (.old 1)
  have ap := epsilon_pos ea
  have a1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have sv : s.val a=a+1 := by simp [s,BandTerm.val,ea]
  have sV : s.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<1 ∧ 1<ω^a ∧ a<s.val a
    rw [ea,sv]
    exact ⟨trivial,a1,le_rfl,by decide,a1,lt_add_one _⟩
  have ex : (ω : O)^(s.val a)=a*ω := by rw [sv,←epsilon_mul_omega_as_power ea]
  have big : a<a*ω := by
    simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
  have oval : omegaExpTerm.val a=a*ω := by
    change ω^(s.val a)*((1:ℕ):O)+0=a*ω
    simp only [Nat.cast_one,mul_one,add_zero,ex]
  have ov : omegaExpTerm.Valid a := by
    change s.Valid a ∧ (0:O)<a ∧ a≤s.val a ∧ 0<1 ∧ 0<ω^(s.val a) ∧ a<omegaExpTerm.val a
    rw [ex,sv,oval]
    exact ⟨sV,ap,le_self_add,by decide,ap.trans big,big⟩
  exact ⟨ov,oval⟩

noncomputable def omegaWeightTop (u buf a : O) : O := a^ω+a*u+buf

private theorem omega_weight_term {u : O} (up : 0<u) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧ ∀ {a r : O},
      (ω : O)^a=a → u<a → r<a → (T r).Valid a ∧ (T r).val a=a^ω+a*u+r := by
  obtain ⟨U,_,hu⟩ := internal_mul_tail_term u up
  let T r := BandTerm.node omegaExpTerm 1 (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ua ra
  obtain ⟨head,headEq⟩ := omega_exp_term ea
  obtain ⟨tail,tailEq⟩ := hu ea ua ra
  have ex : (ω : O)^(omegaExpTerm.val a)=a^ω := by rw [headEq,epsilon_omega_power_as_power ea]
  have val : (T r).val a=a^ω+a*u+r := by
    change ω^(omegaExpTerm.val a)*((1:ℕ):O)+(U r).val a=_
    rw [ex,Nat.cast_one,mul_one,tailEq,add_assoc]
  have low : a≤omegaExpTerm.val a := by
    rw [headEq]
    simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le a
  have sq : nestedPower a 0≤a^ω :=
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
      (natCast_lt_omega0 2).le
  refine ⟨⟨head,tail,low,by decide,?_,?_⟩,val⟩
  · rw [tailEq,ex]
    exact (source_tail_lt_nestedPower ea ua ra 0).trans_le sq
  · rw [val]
    exact (epsilon_lt_omega_power ea).trans_le (le_self_add.trans le_self_add)

private theorem omega_endpoint_room {a u buf : O} (ea : (ω : O)^a=a) (up : 0<u)
    (room : 1<u ∨ buf=1) : a^ω+(a+1)≤omegaWeightTop u buf a := by
  rcases room with wide|rfl
  · have h2 : (1:O)+1≤u := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt wide
    have a1 : (1:O)≤a := Order.one_le_iff_pos.mpr (epsilon_pos ea)
    have Q : a+1≤a*u := by
      calc a+1 ≤ a+a := add_le_add_right a1 _
        _ = a*(1+1) := by rw [mul_add,mul_one]
        _ ≤ a*u := mul_le_mul_right h2 _
    exact (add_le_add_right Q _).trans le_self_add
  · have AU : a≤a*u := by simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr up) a
    simpa only [omegaWeightTop,←add_assoc] using add_le_add_left (add_le_add_right AU (a^ω)) 1

/-- Reflect a short successor offset by preserving the omega-power
sentinel, the earlier square partner, and the old source coefficient. -/
theorem omega_weight_succ_iff (hR : presents (· ≤ 1) true R) {a u buf r : O}
    (ea : (ω : O)^a=a) (up : 0<u) (ua : u<a) (bU : buf≤1)
    (room : 1<u ∨ buf=1) (ra : r<a) :
    R 1 a (omegaWeightTop u buf a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ u<d ∧ r<d ∧ (ω : O)^d=d ∧
      R 1 d (omegaWeightTop u buf d+r) := by
  classical
  have small {d r : O} (de : (ω : O)^d=d) (rd : r<d) : buf+r<d :=
    (de ▸ isPrincipal_add_omega0_opow d : IsPrincipal (·+·) d)
      (bU.trans_lt (one_lt_omega0.trans (omega_lt_of_epsilon de))) rd
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := nested_source_trace hR ea ua
    let b := a^ω
    let v := b+(a+1)
    let q := buf+r
    let t := (b+a*u)+q
    let W := b+a*u
    let F : Finset O := (({0,1,p,a,a+1,b,v,u,r,q,W,t} : Finset O)∪S)∪nestedCopyMarkers a 0
    have qa : q<a := small ea ra
    have ab : a<b := epsilon_lt_omega_power ea
    have sqEnd : nestedPower a 0+a≤b := by
      have h3 : nestedPower a 1≤b :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          (natCast_lt_omega0 3).le
      exact (epsilon_nestedPower_separated ea (show 0<1 by decide)).le.trans h3
    have sq : nestedPower a 0≤b := le_self_add.trans sqEnd
    have bw : b≤W := le_self_add
    have wt : W≤t := le_self_add
    have bt := bw.trans wt
    have vt : v≤t := (omega_endpoint_room ea up room).trans (by
      change W+buf≤W+(buf+r)
      rw [←add_assoc]
      exact le_self_add)
    have star : omegaWeightTop u buf a+(r+1)=Order.succ t := by
      simp only [omegaWeightTop,Order.succ_eq_add_one,W,t,q,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<omegaWeightTop u buf a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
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
          · exact ua.le.trans (ab.le.trans bt)
          · exact ra.le.trans (ab.le.trans bt)
          · exact qa.le.trans (ab.le.trans bt)
          · exact wt
          · rfl
        · exact (cap _ hx).trans ((source_tail_lt_nestedPower ea ua
            ((scaleTail_le u).trans_lt ua) 0).le.trans (sq.trans bt))
      · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans bt)
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have f1 : (1:O)∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fa1 : a+1∈F := by simp [F]
    have fb : b∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have fu : u∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fq : q∈F := by simp [F]
    have fw : W∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have inc : S⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incM : nestedCopyMarkers a 0⊆F := fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have dp : p<f a := (fix p fp pa) ▸ lt fp fa pa
    have du : u<f a := (fix u fu ua) ▸ lt fu fa ua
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
    have sqB : nestedPower a 0+a∈F := incM (nestedEnd_mem_markers le_rfl)
    have orig := rowOne_between hR le_rfl ab.le
      (bound b fb).le reach
    have origSq := rowOne_between hR le_rfl
      ((epsilon_lt_nestedPower ea 0).le.trans le_self_add) sqEnd orig
    obtain ⟨de,_⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt dp) incM C origSq
    have sh1 : f (a+1)=f a+1 := by
      have H := C.add _ fa _ f1 _ fa1 (show a+1=a+1 from rfl)
      rwa [fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea)),eq_comm] at H
    have toEnd := C.row 1 le_rfl _ fb _ fv
      ((original_omega_power_exact_row hR ea).mpr ⟨le_self_add,le_rfl⟩)
    have vb := C.add _ fb _ fa1 _ fv (show b+(a+1)=v from rfl)
    rw [←vb,sh1] at toEnd
    have bBound := omega_power_sentinel_lower hR de (lt fa fb ab) toEnd
    have tail := force f (C.restrict inc) (fun _ hx=>fix _ (inc hx)) de du
    have wE := C.add _ fb _ (inc uS) _ fw (show b+a*u=W from rfl)
    have tE := C.add _ fw _ fq _ ft (show W+q=t from rfl)
    have low : omegaWeightTop u buf (f a)+r≤f t := by
      rw [←tE,←wE,fix q fq qa,omegaWeightTop,add_assoc]
      exact add_le_add_left (add_le_add bBound tail) _
    have reachD := C.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (ab.le.trans bt) (bound t ft).le reach)
    exact ⟨f a,dp,hf a fa,du,dr,de,rowOne_between hR le_rfl
      ((epsilon_lt_omega_power de).le.trans (le_self_add.trans (le_self_add.trans le_self_add))) low reachD⟩
  · intro cof
    obtain ⟨T,new,term⟩ := omega_weight_term up
    let q := buf+r
    have qa : q<a := small ea ra
    obtain ⟨tV,tE⟩ := term ea ua qa
    have E (b : O) : b^ω+b*u+q=omegaWeightTop u buf b+r := by
      simp only [omegaWeightTop,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨d,dp,da,du,dr,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := term de du (small de dr)
      exact ⟨d,da,dp,de,dV,(dE.trans (E d)) ▸ reach⟩)
    rw [tE,E a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_weight_succ_iff
