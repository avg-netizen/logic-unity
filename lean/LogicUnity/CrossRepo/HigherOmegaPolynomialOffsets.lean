import LogicUnity.CrossRepo.ProtectedHigherOmegaTail

/-! Exact short-suffix reflection at any old ordinal coefficient of
a successor omega-power. Both the omega-power and the coefficient are
forced by the finite copy, not assumed to be preserved. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def higherOmegaPolynomialTop (n : ℕ) (c : O) (V : O→O) (buf a : O) : O :=
  higherOmegaPower a n*c+V a+buf

private theorem higherOmegaMarkers_mono {a : O} {i n : ℕ} (hi : i≤n) :
    higherOmegaCopyMarkers a i⊆higherOmegaCopyMarkers a n := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with x|x
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPower_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp x
    exact higherOmegaPowerEnd_mem_markers ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)

/-- Reflect a short successor offset by preserving the omega-power
sentinel, the earlier square partner, and the old source coefficient. -/
theorem higher_omega_band_succ_iff (hR : presents (· ≤ 1) true R) (n : ℕ)
    {D : ℕ} {floor : O} {V : O→O} (P : ProtectedHigherOmegaTail R n D floor V)
    {a c buf r : O} (ea : (ω : O)^a=a) (fa0 : max floor c<a)
    (cp : 0<c) (bU : buf≤max floor c)
    (room : higherOmegaPowerEnd a n≤higherOmegaPolynomialTop n c V buf a)
    (capRoom : higherOmegaPower a n*c+scaleTail c≤higherOmegaPolynomialTop n c V buf a) (ra : r<a) :
    R 1 a (higherOmegaPolynomialTop n c V buf a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ max floor c<d ∧ r<d ∧ (ω : O)^d=d ∧
      R 1 d (higherOmegaPolynomialTop n c V buf d+r) := by
  classical
  have small {d r : O} (de : (ω : O)^d=d) (fd : max floor c<d) (rd : r<d) : buf+r<d :=
    (de ▸ isPrincipal_add_omega0_opow d : IsPrincipal (·+·) d)
      (bU.trans_lt fd) rd
  constructor
  · intro reach p pa
    obtain ⟨S,uS,cap,force⟩ := P.trace ea ((le_max_left _ _).trans_lt fa0)
    obtain ⟨K,uK,kcap,kforce⟩ := finite_higherOmegaPower_coefficient_trace hR ea cp ((le_max_right _ _).trans_lt fa0) n
    let b := higherOmegaPower a n
    let v := higherOmegaPowerEnd a n
    let q := buf+r
    let t := (b*c+V a)+q
    let W := b*c+V a
    let L := higherOmegaCopyMarkers a n
    let F : Finset O := (((({0,1,p,a,a+1,b,v,max floor c,r,q,W,t} : Finset O)∪S)∪nestedCopyMarkers a D)∪K)∪L
    have qa : q<a := small ea fa0 ra
    have ab : a<b := epsilon_lt_higherOmegaPower ea n
    have sqEnd : nestedPower a D+a≤b := by
      have h3 : nestedPower a (D+1)≤b :=
        (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
          ((natCast_lt_omega0 (D+1+2)).le.trans le_self_add)
      exact (epsilon_nestedPower_separated ea (Nat.lt_succ_self D)).le.trans h3
    have bu : b≤b*c := by simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) b
    have bw : b≤W := bu.trans le_self_add
    have wt : W≤t := le_self_add
    have bt := bw.trans wt
    have out : higherOmegaPolynomialTop n c V buf a≤t := by
      change W+buf≤W+(buf+r)
      rw [←add_assoc]
      exact le_self_add
    have vt : v≤t := room.trans out
    have kt := capRoom.trans out
    have a1B : a+1≤b := Order.succ_eq_add_one a ▸ Order.succ_le_of_lt ab
    have star : higherOmegaPolynomialTop n c V buf a+(r+1)=Order.succ t := by
      simp only [higherOmegaPolynomialTop,Order.succ_eq_add_one,t,q,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<higherOmegaPolynomialTop n c V buf a+(r+1) := by
      rw [star]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      ·
        rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans (ab.le.trans bt)
              · exact pa.le.trans (ab.le.trans bt)
              · exact ab.le.trans bt
              · exact a1B.trans bt
              · exact bt
              · exact vt
              · exact fa0.le.trans (ab.le.trans bt)
              · exact ra.le.trans (ab.le.trans bt)
              · exact qa.le.trans (ab.le.trans bt)
              · exact wt
              · rfl
            · exact (cap _ hx).le.trans bt
          · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans bt)
        · exact (kcap _ hx).trans kt
      · exact (higherOmegaCopyMarkers_le ea hx).trans vt
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have f1 : (1:O)∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fa1 : a+1∈F := by simp [F]
    have fb : b∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have fu : max floor c∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fq : q∈F := by simp [F]
    have fw : W∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have inc : S⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have incK : K⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incM : nestedCopyMarkers a D⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incL : L⊆F := fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have dp : p<f a := (fix p fp pa) ▸ lt fp fa pa
    have du : max floor c<f a := (fix (max floor c) fu fa0) ▸ lt fu fa fa0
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
    have bBound := protected_higherOmegaPowers hR ea de fa fa1 f1
      (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C n incL
    have coeffBound := kforce f (C.restrict incK) (fun _ hx=>fix _ (incK hx)) de
      ((le_max_right _ _).trans_lt du) bBound
    have tail := force f (C.restrict inc) (fun _ hx=>fix _ (inc hx)) de
      ((le_max_left _ _).trans_lt du) (fun i hi=>power i hi.le)
      (fun i hi=>protected_higherOmegaPowers hR ea de fa fa1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C i ((higherOmegaMarkers_mono hi.le).trans incL))
    have wE := C.add _ (incK uK) _ (inc uS) _ fw (show b*c+V a=W from rfl)
    have tE := C.add _ fw _ fq _ ft (show W+q=t from rfl)
    have low : higherOmegaPolynomialTop n c V buf (f a)+r≤f t := by
      rw [←tE,←wE,fix q fq qa,higherOmegaPolynomialTop,add_assoc]
      exact add_le_add_left (add_le_add coeffBound tail) _
    have reachD := C.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (ab.le.trans bt) (bound t ft).le reach)
    exact ⟨f a,dp,hf a fa,du,dr,de,rowOne_between hR le_rfl
      ((epsilon_lt_higherOmegaPower de n).le.trans
        ((show higherOmegaPower (f a) n≤higherOmegaPower (f a) n*c by
          simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (higherOmegaPower (f a) n)).trans
          (le_self_add.trans (le_self_add.trans le_self_add)))) low reachD⟩
  · intro cof
    obtain ⟨T,new,term⟩ := higherOmegaPower_coefficient_term n floor (fun b r=>V b+r)
      P.small P.term c cp
    let q := buf+r
    have qa : q<a := small ea fa0 ra
    obtain ⟨tV,tE⟩ := term ea ((le_max_right _ _).trans_lt fa0) ((le_max_left _ _).trans_lt fa0) qa
    have E (b : O) : higherOmegaPower b n*c+(V b+q)=higherOmegaPolynomialTop n c V buf b+r := by
      simp only [higherOmegaPolynomialTop,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨d,dp,da,du,dr,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := term de ((le_max_right _ _).trans_lt du) ((le_max_left _ _).trans_lt du) (small de du dr)
      exact ⟨d,da,dp,de,dV,(dE.trans (E d)) ▸ reach⟩)
    rw [tE,E a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

theorem higher_omega_polynomial_succ_iff (hR : presents (· ≤ 1) true R) (n : ℕ)
    {D : ℕ} {floor : O} {V : O→O} (P : ProtectedPowerTail R D floor V)
    {a c buf r : O} (ea : (ω : O)^a=a) (fa0 : max floor c<a)
    (cp : 0<c) (bU : buf≤max floor c)
    (room : higherOmegaPowerEnd a n≤higherOmegaPolynomialTop n c V buf a)
    (capRoom : higherOmegaPower a n*c+scaleTail c≤higherOmegaPolynomialTop n c V buf a) (ra : r<a) :
    R 1 a (higherOmegaPolynomialTop n c V buf a+(r+1)) ↔
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ max floor c<d ∧ r<d ∧ (ω : O)^d=d ∧
      R 1 d (higherOmegaPolynomialTop n c V buf d+r) :=
  higher_omega_band_succ_iff hR n (P.toHigherOmegaTail n) ea fa0 cp bU room capRoom ra

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.higher_omega_polynomial_succ_iff

#print axioms LogicUnity.CrossRepo.higher_omega_band_succ_iff
