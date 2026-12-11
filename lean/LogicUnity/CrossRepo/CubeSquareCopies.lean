import LogicUnity.CrossRepo.OriginalCubeOffsets

/-! A square-sized protected trace fits below the leading cube. Hence
positive square coefficients here do not need the buffer required at
a bare square coefficient in A-R68. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def cubeSquareTop (k : ℕ) (c u a : O) : O :=
  nestedPower a 1*(k:O)+(a*a)*c+a*u

private theorem square_form {a : O} (ea : (ω : O)^a=a) :
    (ω : O)^(a+a)=a*a := by rw [opow_add,ea]

private theorem two_inside (hR : presents (· ≤ 1) true R) (a : O) :
    a+a < nextEpsLevel hR a 0 := by
  have n := (nextEpsLevel_isLeast hR a 0).1
  have p : IsPrincipal (· + ·) (nextEpsLevel hR a 0) := n.1 ▸ isPrincipal_add_omega0_opow _
  exact p n.2 n.2

private theorem square_le_cube {a c q : O} (ea : (ω : O)^a=a) (ca : c < a) (qa : q < a) :
    a*a*c+q < nestedPower a 1 := by
  have ha : q < a*a := qa.trans (square_lt ea)
  have e : nestedPower a 1=a*a*a := by
    change a^((3:ℕ):O)=a*a*a
    rw [opow_natCast,pow_succ,pow_two]
  rw [e]
  calc a*a*c+q < a*a*c+a*a := (isNormal_add_right _).strictMono ha
    _ = a*a*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ a*a*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

private theorem square_copy_tail_lt_cube {a c u r : O} (ea : (ω : O)^a=a)
    (ca:c<a) (ua:u<a) (ra:r<a) : squareCoeffTail c u a r < nestedPower a 1 := by
  have e : nestedPower a 1=a*a*a := by
    change a^((3:ℕ):O)=a*a*a
    rw [opow_natCast,pow_succ,pow_two]
  have small : a*u+r < a*a := by
    have h := (isNormal_add_right (a*u)).strictMono ra
    rw [←mul_add_one] at h
    exact h.trans_le ((isNormal_mul_right (epsilon_pos ea)).monotone
      (by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt ua))
  rw [e,squareCoeffTail,squareCoeffTop,add_assoc]
  calc a*a*c+(a*u+r) < a*a*c+a*a := (isNormal_add_right _).strictMono small
    _ = a*a*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
    _ ≤ a*a*a := mul_le_mul_right (Order.succ_le_of_lt ca) _

private theorem cube_weight_low (a : O) {k : ℕ} (hk : 1≤k) :
    nestedPower a 1 ≤ nestedPower a 1*(k:O) := by
  simpa only [mul_one] using mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast hk) (nestedPower a 1)

theorem cubeSquareTop_lower {a : O} (ea : (ω : O)^a=a) {k : ℕ} (hk : 1≤k) (c u : O) :
    a ≤ cubeSquareTop k c u a :=
  (epsilon_lt_nestedPower ea 1).le.trans ((cube_weight_low a hk).trans (le_self_add.trans le_self_add))

private theorem cube_endpoint_lo {a c : O} (ea : (ω : O)^a=a) {k : ℕ} (hk : 1≤k)
    (cp : 0 < c) (u : O) : nestedPower a 1+a ≤ cubeSquareTop k c u a := by
  have aq : a ≤ a*a*c :=
    (square_lt ea).le.trans
      (by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (a*a))
  exact (add_le_add (cube_weight_low a hk) aq).trans le_self_add

private theorem cube_square_term {k : ℕ} (hk : 1≤k) {c : O} (cp : 0<c) (u : O) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧ ∀ {a r : O},
      (ω : O)^a=a → c<a → u<a → r<a → (T r).Valid a ∧
      (T r).val a=cubeSquareTop k c u a+r := by
  obtain ⟨U,_,hU⟩ := square_coeff_term u c cp
  let P := BandTerm.node .root 3 (.old 0)
  let T r := BandTerm.node P k (U r)
  refine ⟨T,fun _=>trivial,?_⟩
  intro a r ea ca ua ra
  have ap := epsilon_pos ea
  have big : a < a*((3:ℕ):O) := by
    simpa only [mul_one] using (isNormal_mul_right ap).strictMono
      (show (1:O)<((3:ℕ):O) by norm_num)
  have pval : P.val a=a*((3:ℕ):O) := by simp [P,BandTerm.val,ea]
  have head : P.Valid a := by
    change True ∧ 0 < a ∧ a ≤ a ∧ 0 < 3 ∧ 0 < ω^a ∧ a < P.val a
    rw [ea,pval]
    exact ⟨trivial,ap,le_rfl,by decide,ap,big⟩
  obtain ⟨uv,ue⟩ := hU ea ca ua ra
  have ex : (ω : O)^(P.val a)=nestedPower a 1 := by rw [pval,opow_mul,ea]; rfl
  have val : (T r).val a=cubeSquareTop k c u a+r := by
    change ω^(P.val a)*(k:O)+(U r).val a=_
    simp only [ex,ue,squareCoeffTail,squareCoeffTop,cubeSquareTop,add_assoc]
  refine ⟨⟨head,uv,big.le.trans_eq pval.symm,by omega,?_,?_⟩,val⟩
  · rw [ue,ex]
    exact square_copy_tail_lt_cube ea ca ua ra
  · rw [val]
    exact (epsilon_lt_nestedPower ea 1).trans_le
      ((cube_weight_low a hk).trans (le_self_add.trans (le_self_add.trans le_self_add)))

theorem cube_square_succ_iff (hR : presents (· ≤ 1) true R) {k : ℕ}
    (hk : 1≤k) {a c u r : O} (ea : (ω : O)^a=a) (cp : 0<c)
    (ca : c<a) (ua : u<a) (ra : r<a) :
    R 1 a (cubeSquareTop k c u a+(r+1)) ↔
    ∀ p < a, ∃ e, p < e ∧ e<a ∧ c<e ∧ u<e ∧ r<e ∧ (ω : O)^e=e ∧
      R 1 e (cubeSquareTop k c u e+r) := by
  classical
  constructor
  · intro reach p pa
    obtain ⟨S,_,_,zS,capS,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (le_self_add : a≤a+a) (two_inside hR a) c cp ca
    obtain ⟨U,uU,capU,forceU⟩ := nested_source_trace hR ea ua
    let b := nestedPower a 1
    let B (j : ℕ) := b*(j:O)
    let z := (a*a)*c
    let v := B k+z
    let w := v+a*u
    let t := w+r
    let W : Finset O := (Finset.range (k+1)).image B
    let F : Finset O := (((({0,p,a,r,c,u,v,w,t} : Finset O) ∪ S) ∪ U) ∪ W) ∪ nestedCopyMarkers a 1
    have bw : b ≤ w := (cube_weight_low a hk).trans (le_self_add.trans le_self_add)
    have wt : w ≤ t := le_self_add
    have lo := cubeSquareTop_lower ea hk c u
    have endW : b+a ≤ w := cube_endpoint_lo ea hk cp u
    have step : cubeSquareTop k c u a+(r+1)=Order.succ t := by
      simp only [cubeSquareTop,Order.succ_eq_add_one,t,w,v,z,B,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x < cubeSquareTop k c u a+(r+1) := by
      rw [step]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · rcases Finset.mem_union.mp hx with hx|hx
            · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
              rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact zero_le
              · exact pa.le.trans (lo.trans wt)
              · exact lo.trans wt
              · exact ra.le.trans (lo.trans wt)
              · exact ca.le.trans (lo.trans wt)
              · exact ua.le.trans (lo.trans wt)
              · exact le_self_add.trans wt
              · exact wt
              · rfl
            · have H := capS x hx
              rw [square_form ea] at H
              exact H.trans ((square_le_cube ea ca ((scaleTail_le c).trans_lt ca)).le.trans (bw.trans wt))
          · exact (capU x hx).trans ((source_tail_lt_nestedPower ea ua
              ((scaleTail_le u).trans_lt ua) 1).le.trans (bw.trans wt))
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
          have jk : (j:O)≤(k:O) := by exact_mod_cast (show j ≤ k by have := Finset.mem_range.mp hj; omega)
          exact (mul_le_mul_right jk b).trans (le_self_add.trans (le_self_add.trans wt))
      · exact (nestedCopyMarkers_le ea hx).trans (endW.trans wt)
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have fa : a∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have fw : w∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have fc : c∈F := by simp [F]
    have fu : u∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have incS : S ⊆ F := fun _ hx => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have incU : U ⊆ F := fun _ hx => Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incM : nestedCopyMarkers a 1 ⊆ F := fun _ hx => Finset.mem_union_right _ hx
    have inB {j : ℕ} (hj : j ≤ k) : B j∈F :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩))
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x < f y :=
      lt_of_not_ge (fun ge => h.not_ge ((ord y hy x hx).mpr ge))
    have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
    have cd : c < f a := (fix c fc ca) ▸ lt fc fa ca
    have ud : u < f a := (fix u fu ua) ▸ lt fu fa ua
    have rd : r < f a := (fix r fr ra) ▸ lt fr fa ra
    have copy : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h => lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! hn
          have hl := lt f0 hx (pos_of_ne_zero hn)
          rw [fix 0 f0 (epsilon_pos ea),eq] at hl
          exact (lt_irrefl _ hl)
      · exact fun X hx Y hy Z hz h => (add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h => (row j hj X hx Y hy).mp h
    have lowEnd : a ≤ b+a := (epsilon_lt_nestedPower ea 1).le.trans le_self_add
    have rt : R 1 a (t+1) := by rwa [←Order.succ_eq_add_one,←step]
    have orig := rowOne_between hR le_rfl lowEnd (endW.trans (wt.trans
      (le_self_add : t≤t+1))) rt
    obtain ⟨de,powers⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt pd) incM copy orig
    have fB : nestedPower (f a) 1 ≤ f b := powers 1 le_rfl
    have sq (x : O) : nestedPower x 0=x*x := by
      change x^((2:ℕ):O)=x*x
      rw [opow_natCast,pow_two]
    have fSq : (f a)*(f a) ≤ f (a*a) := by simpa only [sq] using powers 0 zero_le
    have zMem : z∈S := by simpa only [square_form ea] using zS
    have zBound := forceS f (copy.restrict incS) (fun x hx => fix x (incS hx)) de cd (f a+f a)
      le_self_add (two_inside hR (f a)) (by rwa [square_form de,square_form ea])
    rw [square_form de,square_form ea] at zBound
    have sums (j : ℕ) (jk : j ≤ k) : nestedPower (f a) 1*(j:O) ≤ f (B j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have prev := ih (by omega)
        have E : B j+b=B (j+1) := by simp only [B,Nat.cast_succ,mul_add,mul_one]
        have K := copy.add _ (inB (show j≤k by omega)) _ (incM (nestedPower_mem_markers (a:=a) (le_refl 1)))
          _ (inB jk) E
        rw [Nat.cast_succ,mul_add,mul_one,←K]
        exact add_le_add prev fB
    have tail := forceU f (copy.restrict incU) (fun x hx => fix x (incU hx)) de ud
    have eV := copy.add _ (inB le_rfl) _ (incS zMem) _ fv (show B k+z=v from rfl)
    have eW := copy.add _ fv _ (incU uU) _ fw (show v+a*u=w from rfl)
    have eT := copy.add _ fw _ fr _ ft (show w+r=t from rfl)
    have target : cubeSquareTop k c u (f a)+r ≤ f t := by
      rw [←eT,←eW,←eV,fix r fr ra,cubeSquareTop]
      exact add_le_add_left (add_le_add (add_le_add (sums k le_rfl) zBound) tail) _
    have reachT := copy.row 1 le_rfl _ fa _ ft
      (rowOne_between hR le_rfl (lo.trans wt) (bound t ft).le reach)
    exact ⟨f a,pd,hf a fa,cd,ud,rd,de,rowOne_between hR le_rfl
      ((cubeSquareTop_lower de hk c u).trans le_self_add) target reachT⟩
  · intro cof
    obtain ⟨T,new,agree⟩ := cube_square_term hk cp u
    obtain ⟨tV,tE⟩ := agree ea ca ua ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new r) (by
      intro p hp
      obtain ⟨e,pe,ea',ce,ue,re,ee,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := agree ee ce ue re
      exact ⟨e,ea',pe,ee,dV,dE ▸ reach⟩)
    rw [tE,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cube_square_succ_iff
