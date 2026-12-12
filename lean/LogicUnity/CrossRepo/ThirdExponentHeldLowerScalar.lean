import LogicUnity.CrossRepo.NextExponentScalarReflection

/-! A held exponent of at least K_3 protects an entire proper K_2
scalar below it, including its own lower polynomial terms. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem held_next_scalar_short_succ (hR : presents (·≤1) true R)
    {N D j : ℕ} (ji : 3≤j) {floor : O} {V : O→O}
    (tail : ProtectedPreNextTail R N D floor V) {c a r : O} (cp : 0<c)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (multipleSuccessorPower a 2 j+(nextExponentScalar 2 c a+V a)+ (r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (multipleSuccessorPower e 2 j+(nextExponentScalar 2 c e+V e)+r) := by
  classical
  let K (x : O) := multipleSuccessorPower x 2 j
  let A (x : O) := multipleSuccessorPower x 2 2
  let B (x : O) := nextExponentScalar 2 c x
  let L (x : O) := B x+V x
  let G (x : O) := K x+L x
  have Ea {x : O} (ex : (ω:O)^x=x) : doubleOmegaCopies 2 x+G x=G x := by
    change doubleOmegaCopies 2 x+(K x+L x)=K x+L x
    rw [←add_assoc,held_absorbs_two ex (by omega : 2≤j)]
  have cA := (le_max_left _ _).trans_lt ca
  have S {x : O} (ex : (ω:O)^x=x) {s : O} (fx : max c floor<x) (sx : s<x) :
      B x+V x+s<K x := by
    have v := tail.small ex ((le_max_right _ _).trans_lt fx) sx
    rw [add_assoc]
    change A x*c+(V x+s)<K x
    calc
      A x*c+(V x+s)<A x*c+A x := (isNormal_add_right _).strictMono v
      _=A x*Order.succ c := by rw [Order.succ_eq_add_one,mul_add,mul_one]
      _≤A x*x := mul_le_mul_right (Order.succ_le_of_lt ((le_max_left _ _).trans_lt fx)) _
      _≤K x := (nextExponentScalar_diagonal 2 x).trans_le (next_held_power_mono ex ji)
  constructor
  · intro reach
    obtain ⟨J,mJ,bJ,fJ⟩ := protected_held_head hR ea (by omega : 0<j)
    obtain ⟨I,mI,bI,fI⟩ := protected_held_head hR ea (by decide : 0<(2:ℕ))
    obtain ⟨P,mP,bP,fP⟩ := finite_nextExponentScalar_trace (j:=2) hR ea cp cA
    obtain ⟨T,mT,bT,fT⟩ := tail.trace ea ((le_max_right _ _).trans_lt ca)
    let Q := insert (G a) (insert (L a) (J∪(I∪(P∪T))))
    have iJ : J⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    have iI : I⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    have iP : P⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
    have iT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))))
    have mG : G a∈Q := Finset.mem_insert_self _ _
    have mL : L a∈Q := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have AB : A a≤B a := by
      simpa only [B,A,nextExponentScalar,mul_one] using
        mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (A a)
    have AK : A a≤K a := next_held_power_mono ea (by omega)
    have IE : A a+a≤K a := by
      have L : A a+a≤A a+(a+1) := add_le_add_right le_self_add _
      exact L.trans ((multipleSuccessorPower_separated ea (by decide : 0<(2:ℕ)) 2).le.trans
        (next_held_power_mono ea ji))
    have aL : a≤L a := (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 2).le.trans
      (AB.trans le_self_add)
    have cap : ∀ x∈Q,x≤doubleOmegaCopies 2 a+G a+r := by
      rw [Ea ea]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_self_add
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_add_self.trans le_self_add
      rcases Finset.mem_union.mp hx with hj|hx
      · exact (bJ _ hj).trans ((add_le_add_right aL _).trans le_self_add)
      rcases Finset.mem_union.mp hx with hi|hx
      · exact (bI _ hi).trans (IE.trans (le_self_add.trans le_self_add))
      rcases Finset.mem_union.mp hx with hp|ht
      · have Kp : B a+scaleTail c<K a := by
          apply lt_of_le_of_lt _ (S ea ca ((scaleTail_le c).trans_lt cA))
          rw [add_assoc]
          exact add_le_add_right le_add_self _
        exact (bP _ hp).trans (Kp.le.trans (le_self_add.trans le_self_add))
      · exact (bT _ ht).trans (AK.trans (le_self_add.trans le_self_add))
    have lift (f : O→O) (C : AddCopy R 1 Q f) (fix : ∀ x∈Q,x<a→f x=x)
        (ef : (ω:O)^(f a)=f a) (cf : max c floor<f a)
        (nested : ∀ i≤D,nestedPower (f a) i≤f (nestedPower a i))
        (higher : ∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i))
        (double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2))
        (head : doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a)) : G (f a)≤f (G a) := by
      have top := fJ f (C.restrict iJ) (fun x h=>fix x (iJ h)) ef
      have inner := fI f (C.restrict iI) (fun x h=>fix x (iI h)) ef
      have middle := fP f (C.restrict iP) (fun x h=>fix x (iP h)) ef
        ((le_max_left _ _).trans_lt cf) inner
      have last := fT f (C.restrict iT) (fun x h=>fix x (iT h)) ef
        ((le_max_right _ _).trans_lt cf) nested higher double head
      have low : L (f a)≤f (L a) := (add_le_add middle last).trans_eq
        (C.add _ (iP mP) _ (iT mT) _ mL rfl)
      exact (add_le_add top low).trans_eq (C.add _ (iJ mJ) _ mL _ mG rfl)
    have H := protected_anchor_head_trace hR (by decide : 2≤(2:ℕ)) D N
      ea ca ra Q cap lift (by rw [Ea ea]; exact reach)
    intro p pa
    obtain ⟨e,pe,el,ec,er,ee,d⟩ := H p pa
    rw [Ea ee] at d
    exact ⟨e,pe,el,ec,er,ee,d⟩
  · intro cof
    obtain ⟨T,_,VT⟩ := nextExponentScalar_term (by decide : 2≤(2:ℕ)) floor (fun x s=>V x+s) tail.small tail.term c cp
    let U (r : O) := BandTerm.node (multipleSuccessorExpTerm 2 j) 1 (T r)
    have VU {x z : O} (ex : (ω:O)^x=x) (fx : max c floor<x) (zx : z<x) :
        (U z).Valid x ∧ (U z).val x=G x+z := by
      obtain ⟨tx,e⟩ := VT ex ((le_max_left _ _).trans_lt fx) ((le_max_right _ _).trans_lt fx) zx
      obtain ⟨hv,he⟩ := multiple_successor_exp_term ex (by decide : 0<(2:ℕ)) j
      have H : (ω:O)^((multipleSuccessorExpTerm 2 j).val x)=K x := by
        change _=multipleSuccessorPower x 2 j
        rw [he,multipleSuccessorPower_as_pure ex]
      have val : (U z).val x=G x+z := by
        simp only [U,BandTerm.val,H,Nat.cast_one,mul_one,e,G,L,B,add_assoc]
      refine ⟨⟨hv,tx,?_,by decide,?_,?_⟩,val⟩
      · rw [he]
        exact multipleSuccessorExponent_lower ex (by decide : 0<(2:ℕ)) j
      · rw [e,H]
        simpa only [B,add_assoc] using S ex fx zx
      · rw [val]
        exact (epsilon_lt_multipleSuccessorPower ex (by decide : 0<(2:ℕ)) j).trans_le
          (le_self_add.trans le_self_add)
    obtain ⟨valid,eq⟩ := VU ea ca ra
    have H := rowOne_succ_of_cofinal_bandTerms hR ea valid (show (U r).IsNew from trivial) (by
      intro p pa
      obtain ⟨e,pe,el,fl,er,ee,reach⟩ := cof p pa
      obtain ⟨v,E⟩ := VU ee fl er
      exact ⟨e,el,pe,ee,v,(by rw [E]; exact reach)⟩)
    rw [eq,Order.succ_eq_add_one,add_assoc] at H
    exact H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.held_next_scalar_short_succ
