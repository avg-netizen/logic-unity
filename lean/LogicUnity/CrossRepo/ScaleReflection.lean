import LogicUnity.CrossRepo.ProtectedCoefficientReflection

/-! The reflection step of `ProtectedCoefficientReflection` over an abstract
scale (note A-R973).

`protected_coefficient_succ_of_room` is stated for the leading power
`nestedPower a d = a^(d+2)`. Its proof uses that power only through a short
list of facts: it is `ω^k` for an exponent `k` between the source and the next
epsilon level, it lies above the source, a finite set of markers forces every
additive copy to transport it, and the coefficient term is a band term. Here
those facts are the fields of `PowerScale`, and the reflection step is proved
once for every scale. A tail is protected below a bound by `PTail`; unlike
`ProtectedPowerTail`, its trace asks nothing about the copied powers, because
the transport of each power is proved from the power's own outgoing edges. -/
namespace LogicUnity.CrossRepo.ScaleReflection

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- A scale: above its floor, a pure power of ω attached to every epsilon source,
with a finite set of markers that forces every additive copy to transport it. -/
structure PowerScale (R : Rows) (hR : presents (· ≤ 1) true R) where
  /-- the exponent -/
  k : O → O
  floor : O
  /-- how far beyond the power the source must reach -/
  tip : O → O
  lower : ∀ {a : O},(ω:O)^a=a → floor<a → a≤k a
  inside : ∀ {a : O},(ω:O)^a=a → floor<a → k a<nextEpsLevel hR a 0
  above : ∀ {a : O},(ω:O)^a=a → floor<a → a<(ω:O)^(k a)
  trace : ∀ {a : O},(ω:O)^a=a → floor<a → ∃ M : Finset O,
    (∀ x∈M,x≤(ω:O)^(k a)+tip a) ∧
    ∀ (S : Finset O) (f : O → O),a∈S → M⊆S → AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
      0<f a → floor<f a → R 1 a ((ω:O)^(k a)+tip a) →
      (ω:O)^f a=f a ∧ (ω:O)^(k (f a))≤f ((ω:O)^(k a))
  coeffTerm : ∀ (fl : O) (V : O → O → O),floor≤fl →
    (∀ {a r : O},(ω:O)^a=a → fl<a → r<a → V a r<(ω:O)^(k a)) →
    (∃ U : O → BandTerm,∀ {a r : O},(ω:O)^a=a → fl<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) →
    ∀ c : O,0<c → ∃ T : O → BandTerm,(∀ r,(T r).IsNew) ∧
      ∀ {a r : O},(ω:O)^a=a → c<a → fl<a → r<a →
        (T r).Valid a ∧ (T r).val a=(ω:O)^(k a)*c+V a r

variable {hR : presents (· ≤ 1) true R}

/-- The power of a scale. -/
noncomputable def PowerScale.P (s : PowerScale R hR) (a : O) : O := (ω:O)^(s.k a)

/-- A tail protected below a bound `B`: small, a band term, and forced from below
under every additive copy that fixes what lies below the source. -/
structure PTail (R : Rows) (B : O → O) (floor : O) (V : O → O) : Prop where
  small : ∀ {a r : O},(ω:O)^a=a → floor<a → r<a → V a+r<B a
  term : ∃ T : O → BandTerm,∀ {a r : O},(ω:O)^a=a → floor<a → r<a →
    (T r).Valid a ∧ (T r).val a=V a+r
  trace : ∀ {a : O},(ω:O)^a=a → floor<a →
    ∃ S : Finset O,V a∈S ∧ (∀ x∈S,x<B a) ∧
      ∀ f : O → O,AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω:O)^f a=f a → floor<f a → V (f a)≤f (V a)

theorem PTail.mono {B B' : O → O} {floor floor' : O} {V : O → O} (P : PTail R B floor V)
    (ff : floor≤floor') (hB : ∀ {a : O},(ω:O)^a=a → floor'<a → B a≤B' a) :
    PTail R B' floor' V := by
  refine ⟨fun ea fa ra=>(P.small ea (ff.trans_lt fa) ra).trans_le (hB ea fa),?_,?_⟩
  · obtain ⟨T,h⟩ := P.term
    exact ⟨T,fun ea fa ra=>h ea (ff.trans_lt fa) ra⟩
  · intro a ea fa
    obtain ⟨S,m,c,f⟩ := P.trace ea (ff.trans_lt fa)
    exact ⟨S,m,fun x hx=>(c x hx).trans_le (hB ea fa),
      fun g cp fix eg fg=>f g cp fix eg (ff.trans_lt fg)⟩

theorem PTail.congr {B : O → O} {floor : O} {V V' : O → O} (P : PTail R B floor V)
    (h : ∀ {a : O},(ω:O)^a=a → floor<a → V a=V' a) : PTail R B floor V' := by
  refine ⟨fun ea fa ra=>by rw [← h ea fa]; exact P.small ea fa ra,?_,?_⟩
  · obtain ⟨T,hT⟩ := P.term
    exact ⟨T,fun ea fa ra=>by rw [← h ea fa]; exact hT ea fa ra⟩
  · intro a ea fa
    obtain ⟨S,m,c,f⟩ := P.trace ea fa
    refine ⟨S,by rw [← h ea fa]; exact m,c,fun g cp fix eg fg=>?_⟩
    rw [← h ea fa,← h eg fg]
    exact f g cp fix eg fg

noncomputable def scaleTop (s : PowerScale R hR) (c : O) (V : O→O) (buf a : O) : O :=
  s.P a*c+V a+buf

theorem scaleTop_lower (s : PowerScale R hR) {a c : O} (ea : (ω:O)^a=a) (fa : s.floor<a)
    (cp : 0<c) (V : O → O) (buf : O) : a≤scaleTop s c V buf a := by
  have B := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (s.P a)
  rw [mul_one] at B
  exact (s.above ea fa).le.trans (B.trans (le_self_add.trans le_self_add))

/-- The reflection step above any scale with an ordinal coefficient and a protected tail. -/
theorem scale_coefficient_succ_of_room (s : PowerScale R hR)
    {floor : O} {V : O→O} (P : PTail R s.P floor V) (sf : s.floor≤floor)
    {c buf : O} (cp : 0<c)
    (bufC : ∀ {b : O},(ω:O)^b=b → max c floor<b → buf<b)
    (room : ∀ {a : O},(ω:O)^a=a→max c floor<a→scaleTail c≤V a+buf)
    {a r : O} (ea : (ω:O)^a=a) (fa : max c floor<a) (ra : r<a)
    (endpoint : s.P a+s.tip a≤scaleTop s c V buf a) :
    R 1 a (scaleTop s c V buf a+(r+1))↔
    ∀ p<a,∃ e,p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
      R 1 e (scaleTop s c V buf e+r) := by
  classical
  have ca := (le_max_left c floor).trans_lt fa
  have sfa : s.floor<a := sf.trans_lt ((le_max_right c floor).trans_lt fa)
  have small {b : O} (eb : (ω:O)^b=b) (cb : max c floor<b) {r : O} (rb : r<b) : buf+r<b :=
    (eb ▸ isPrincipal_add_omega0_opow b : IsPrincipal (·+·) b) (bufC eb cb) rb
  constructor
  · intro reach p pa
    obtain ⟨S,_,_,cs,capS,_,forceS⟩ := finite_protected_pure_scale_trace hR ea
      (s.lower ea sfa) (s.inside ea sfa) c cp ca
    obtain ⟨M,capM,forceM⟩ := s.trace ea sfa
    obtain ⟨T,ts,capT,forceT⟩ := P.trace ea ((le_max_right c floor).trans_lt fa)
    let b := s.P a
    let z := b*c
    let v := z+V a
    let q := buf+r
    let t := v+q
    let F : Finset O := ((({0,p,a,max c floor,q,r,v,t} : Finset O)∪S)∪T)∪M
    have qa : q<a := small ea fa ra
    have vz : z≤v := le_self_add
    have vt : v≤t := le_self_add
    have endBound : b+s.tip a≤t := endpoint.trans (by
      change z+V a+buf≤z+V a+(buf+r)
      rw [←add_assoc]
      exact le_self_add)
    have low : a≤t := (s.above ea sfa).le.trans (le_self_add.trans endBound)
    have boundS : z+scaleTail c≤t := by
      change z+scaleTail c≤z+V a+(buf+r)
      calc z+scaleTail c≤z+(V a+buf) := add_le_add_right (room ea fa) z
        _ = z+V a+buf := (add_assoc z (V a) buf).symm
        _ ≤ z+V a+(buf+r) := by rw [←add_assoc]; exact le_self_add
    have E : scaleTop s c V buf a+(r+1)=Order.succ t := by
      simp only [scaleTop,Order.succ_eq_add_one,t,v,q,z,b,add_assoc]
    have bound (x : O) (hx : x∈F) : x<scaleTop s c V buf a+(r+1) := by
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
          · exact (capS x hx).trans boundS
        · exact (capT x hx).le.trans (le_self_add.trans endBound)
      · exact (capM x hx).trans endBound
    obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
    have f0 : (0:O)∈F := by simp [F]
    have faM : a∈F := by simp [F]
    have ffl : max c floor∈F := by simp [F]
    have fq : q∈F := by simp [F]
    have fr : r∈F := by simp [F]
    have fv : v∈F := by simp [F]
    have ft : t∈F := by simp [F]
    have fp : p∈F := by simp [F]
    have incS : S⊆F := fun _ hx=>Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have incT : T⊆F := fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have incM : M⊆F := fun _ hx=>Finset.mem_union_right _ hx
    have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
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
    have sfe : s.floor<f a := sf.trans_lt ((le_max_right c floor).trans_lt fe)
    have orig := rowOne_between hR le_rfl ((s.above ea sfa).le.trans le_self_add)
      (endBound.trans ((bound t ft).le)) reach
    obtain ⟨ee,power⟩ := forceM F f faM incM copy (fun x hx xa=>fix x hx xa)
      (zero_le.trans_lt pe) sfe orig
    have zBound := forceS f (copy.restrict incS) (fun _ hx=>fix _ (incS hx)) ee
      ((le_max_left c floor).trans_lt fe) (s.k (f a)) (s.lower ee sfe) (s.inside ee sfe) power
    have vBound := forceT f (copy.restrict incT) (fun _ hx=>fix _ (incT hx)) ee
      ((le_max_right c floor).trans_lt fe)
    have eV := copy.add _ (incS cs) _ (incT ts) _ fv (show z+V a=v from rfl)
    have eT := copy.add _ fv _ fq _ ft (show v+q=t from rfl)
    have image : scaleTop s c V buf (f a)+r≤f t := by
      rw [←eT,←eV,fix q fq qa,scaleTop,add_assoc]
      exact add_le_add_left (add_le_add zBound vBound) _
    have reachT := copy.row 1 le_rfl _ faM _ ft
      (rowOne_between hR le_rfl low (bound t ft).le reach)
    exact ⟨f a,pe,hf a faM,fe,re,ee,rowOne_between hR le_rfl
      ((scaleTop_lower s ee sfe cp V buf).trans le_self_add) image reachT⟩
  · intro cof
    let q := buf+r
    obtain ⟨T,new,term⟩ := s.coeffTerm floor (fun a r=>V a+r) sf P.small P.term c cp
    have qa : q<a := small ea fa ra
    obtain ⟨tV,tE⟩ := term ea ca ((le_max_right c floor).trans_lt fa) qa
    have Eq (b : O) : (ω:O)^s.k b*c+(V b+q)=scaleTop s c V buf b+r := by
      simp only [scaleTop,PowerScale.P,q,add_assoc]
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨e,pe,ea',fe,re,ee,reach⟩ := cof p hp
      have ce := (le_max_left c floor).trans_lt fe
      obtain ⟨eV,eE⟩ := term ee ce ((le_max_right c floor).trans_lt fe) (small ee fe re)
      exact ⟨e,ea',pe,ee,eV,(eE.trans (Eq e)) ▸ reach⟩)
    rw [tE,Eq a,Order.succ_eq_add_one] at H
    simpa only [add_assoc] using H

#print axioms scale_coefficient_succ_of_room
end LogicUnity.CrossRepo.ScaleReflection
