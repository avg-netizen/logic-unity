import LogicUnity.CrossRepo.ProtectedPowerTail

/-! The reusable original-row reflection step above an arbitrary
finite power with an ordinal coefficient and a lower polynomial tail. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def protectedCoeffTop (d : ℕ) (c : O) (V : O→O) (buf a : O) : O :=
  nestedPower a d*c+V a+buf

theorem protectedCoeffTop_lower {a c : O} (ea : (ω : O)^a=a) (hc : 1<c)
    (d : ℕ) (V : O→O) (buf : O) : a ≤ protectedCoeffTop d c V buf a :=
  ((epsilon_lt_nestedPower ea d).le.trans (le_self_add.trans (nested_grown_coeff_lower ea hc d))).trans
    (le_self_add.trans le_self_add)

theorem protectedCoeffTop_lower_pos {a c : O} (ea : (ω : O)^a=a) (cp : 0<c)
    (d : ℕ) (V : O→O) (buf : O) : a ≤ protectedCoeffTop d c V buf a := by
  have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a d)
  rw [mul_one] at B
  exact (epsilon_lt_nestedPower ea d).le.trans (B.trans (le_self_add.trans le_self_add))

/-- A protected coefficient needs a growth-marker buffer only if its
lower tail has not already left enough room. The copy transports the
entire finite canonical partner diagram and bounds the new terms
without requiring the image of a power to be a power. -/
theorem protected_coefficient_succ_of_room (hR : presents (· ≤ 1) true R)
    {d : ℕ} {floor : O} {V : O→O} (P : ProtectedPowerTail R d floor V)
    {c buf : O} (cp : 0<c) (bufC : buf≤c)
    (room : ∀ {a : O}, (ω : O)^a=a → max c floor<a → scaleTail c≤V a+buf)
    {a r : O} (ea : (ω : O)^a=a) (fa : max c floor<a) (ra : r<a)
    (endpoint : nestedPower a d+a≤protectedCoeffTop d c V buf a) :
    R 1 a (protectedCoeffTop d c V buf a+(r+1)) ↔
    ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω : O)^e=e ∧
      R 1 e (protectedCoeffTop d c V buf e+r) := by
  classical
  have ca := (le_max_left c floor).trans_lt fa
  have small {b : O} (eb : (ω : O)^b=b) (cb : c<b) {r : O} (rb : r<b) : buf+r<b :=
    (eb ▸ isPrincipal_add_omega0_opow b : IsPrincipal (·+·) b) (bufC.trans_lt cb) rb
  constructor
  · intro reach p pa
    obtain ⟨S,_,_,cs,capS,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (nestedExponent_lower d) (nestedExponent_inside hR a d) c cp ca
    obtain ⟨T,ts,capT,forceT⟩ := P.trace ea ((le_max_right c floor).trans_lt fa)
    let b := nestedPower a d
    let z := b*c
    let v := z+V a
    let q := buf+r
    let t := v+q
    let F : Finset O := ((({0,p,a,max c floor,q,r,v,t} : Finset O)∪S)∪T)∪nestedCopyMarkers a d
    have qa : q<a := small ea ca ra
    have vz : z≤v := le_self_add
    have vt : v≤t := le_self_add
    have zt := vz.trans vt
    have endBound : b+a≤t := endpoint.trans (by
      change z+V a+buf≤z+V a+(buf+r)
      rw [←add_assoc]
      exact le_self_add)
    have low : a≤t := (epsilon_lt_nestedPower ea d).le.trans (le_self_add.trans endBound)
    have boundS : z+scaleTail c≤t := by
      change z+scaleTail c≤z+V a+(buf+r)
      calc z+scaleTail c ≤ z+(V a+buf) := add_le_add_right (room ea fa) z
        _ = z+V a+buf := (add_assoc z (V a) buf).symm
        _ ≤ z+V a+(buf+r) := by rw [←add_assoc]; exact le_self_add
    have E : protectedCoeffTop d c V buf a+(r+1)=Order.succ t := by
      simp only [protectedCoeffTop,Order.succ_eq_add_one,t,v,q,z,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x < protectedCoeffTop d c V buf a+(r+1) := by
      rw [E]
      apply (Order.lt_succ_iff).mpr
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
            rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact zero_le
            · exact pa.le.trans low
            · exact low
            · exact fa.le.trans low
            · exact qa.le.trans low
            · exact ra.le.trans low
            · exact vt
            · rfl
          · have B := capS x hx
            rw [nestedPower_as_pure ea] at B
            exact B.trans boundS
        · exact (capT x hx).le.trans (le_self_add.trans endBound)
      · exact (nestedCopyMarkers_le ea hx).trans endBound
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have faM : a∈F := by simp [F]
    have ffl : max c floor∈F := by simp [F]
    have fq : q∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have incS : S ⊆ F := fun _ hx=>Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incT : T ⊆ F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incM : nestedCopyMarkers a d ⊆ F := fun _ hx=>Finset.mem_union_right _ hx
    have zs : z∈S := by simpa only [nestedPower_as_pure ea] using cs
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x < y) : f x<f y :=
      lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
    have pe : p<f a := (fix p fp pa) ▸ lt fp faM pa
    have fe : max c floor<f a := (fix _ ffl fa) ▸ lt ffl faM fa
    have re : r<f a := (fix _ fr ra) ▸ lt fr faM ra
    have copy : AddCopy R 1 F f := by
      refine ⟨fun _ hx _ hy h=>lt hx hy h,?_,?_,?_⟩
      · intro x hx
        constructor
        · rintro rfl
          exact fix 0 f0 (epsilon_pos ea)
        · intro eq
          by_contra! hn
          have hl := lt f0 hx (pos_of_ne_zero hn)
          rw [fix 0 f0 (epsilon_pos ea),eq] at hl
          exact (lt_irrefl _ hl)
      · exact fun X hx Y hy Z hz h=>(add rfl X hx Y hy Z hz).mp h
      · exact fun j hj X hx Y hy h=>(row j hj X hx Y hy).mp h
    have orig := rowOne_between hR le_rfl ((epsilon_lt_nestedPower ea d).le.trans le_self_add)
      (endBound.trans ((bound t ft).le)) reach
    obtain ⟨ee,power⟩ := protected_nested_powers hR ea faM (zero_le.trans_lt pe) incM copy orig
    have zBound := forceS f (copy.restrict incS) (fun _ hx=>fix _ (incS hx)) ee
      ((le_max_left c floor).trans_lt fe) (nestedExponent (f a) d)
      (nestedExponent_lower d) (nestedExponent_inside hR (f a) d)
      (by simpa only [nestedPower_as_pure ea,nestedPower_as_pure ee] using power d le_rfl)
    rw [nestedPower_as_pure ea,nestedPower_as_pure ee] at zBound
    have vBound := forceT f (copy.restrict incT) (fun _ hx=>fix _ (incT hx)) ee
      ((le_max_right c floor).trans_lt fe) (fun i h=>power i h.le)
    have eV := copy.add _ (incS zs) _ (incT ts) _ fv (show z+V a=v from rfl)
    have eT := copy.add _ fv _ fq _ ft (show v+q=t from rfl)
    have image : protectedCoeffTop d c V buf (f a)+r≤f t := by
      rw [←eT,←eV,fix q fq qa,protectedCoeffTop,add_assoc]
      exact add_le_add_left (add_le_add zBound vBound) _
    have reachT := copy.row 1 le_rfl _ faM _ ft
      (rowOne_between hR le_rfl low (bound t ft).le reach)
    exact ⟨f a,pe,hf a faM,fe,re,ee,rowOne_between hR le_rfl
      ((protectedCoeffTop_lower_pos ee cp d V buf).trans le_self_add) image reachT⟩
  · intro cof
    let q := buf+r
    obtain ⟨T,new,term⟩ := nested_coefficient_term d floor (fun a r=>V a+r) P.small P.term c cp
    have qa : q<a := small ea ca ra
    obtain ⟨tV,tE⟩ := term ea ca ((le_max_right c floor).trans_lt fa) qa
    have Eq (b : O) : nestedPower b d*c+(V b+q)=protectedCoeffTop d c V buf b+r := by
      simp only [protectedCoeffTop,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := cof p hp
      have ce := (le_max_left c floor).trans_lt fe
      obtain ⟨eV,eE⟩ := term ee ce ((le_max_right c floor).trans_lt fe) (small ee ce re)
      exact ⟨e,ea',pe,ee,eV,(eE.trans (Eq e)) ▸ reach⟩)
    rw [tE,Eq a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

/-- A coefficient greater than one automatically has room for the last
canonical partner's endpoint. -/
theorem protected_coefficient_succ (hR : presents (· ≤ 1) true R)
    {d : ℕ} {floor : O} {V : O→O} (P : ProtectedPowerTail R d floor V)
    {c buf : O} (hc : 1<c) (bufC : buf≤c)
    (room : ∀ {a : O}, (ω : O)^a=a → max c floor<a → scaleTail c≤V a+buf)
    {a r : O} (ea : (ω : O)^a=a) (fa : max c floor<a) (ra : r<a) :
    R 1 a (protectedCoeffTop d c V buf a+(r+1)) ↔
    ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω : O)^e=e ∧
      R 1 e (protectedCoeffTop d c V buf e+r) :=
  protected_coefficient_succ_of_room hR P (zero_lt_one.trans hc) bufC room ea fa ra
    ((nested_grown_coeff_lower ea hc d).trans (le_self_add.trans le_self_add))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.protected_coefficient_succ

#print axioms LogicUnity.CrossRepo.protected_coefficient_succ_of_room
