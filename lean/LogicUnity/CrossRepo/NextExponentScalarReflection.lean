import LogicUnity.CrossRepo.NextExponentLowerTail

/-! Protect the proper old count of a later exponent, and the full
lower tail, simultaneously. The outer cap marker is used only when
the lower tail has room for it. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem nextExponentScalar_low {j : ℕ} {c a : O} (ea : (ω:O)^a=a) (cp : 0<c) :
    a<nextExponentScalar j c a := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
  exact A.trans_le (by
    simpa only [nextExponentScalar,mul_one] using
      mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (multipleSuccessorPower a 2 j))

theorem nextExponentScalar_absorbs_two {j : ℕ} (ji : 2≤j) {c a : O}
    (ea : (ω:O)^a=a) (cp : 0<c) :
    doubleOmegaCopies 2 a+nextExponentScalar j c a=nextExponentScalar j c a := by
  let K := multipleSuccessorPower a 2 j
  have Kn : K≤nextExponentScalar j c a := by
    simpa only [nextExponentScalar,mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) K
  let t := nextExponentScalar j c a-K
  have E : K+t=nextExponentScalar j c a := Ordinal.add_sub_cancel_of_le Kn
  calc
    doubleOmegaCopies 2 a+nextExponentScalar j c a=doubleOmegaCopies 2 a+(K+t) :=
      congrArg (doubleOmegaCopies 2 a+·) E.symm
    _=K+t := by rw [←add_assoc,show doubleOmegaCopies 2 a+K=K from held_absorbs_two ea ji]
    _=nextExponentScalar j c a := E

theorem next_exponent_scalar_short_succ (hR : presents (·≤1) true R)
    {N D j : ℕ} (ji : 2≤j) {floor : O} {V : O→O}
    (tail : ProtectedPreNextTail R N D floor V) {c a r : O} (c1 : 1<c)
    (room : ∀ {x : O}, (ω:O)^x=x → max c floor<x → scaleTail c≤V x)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (nextExponentScalar j c a+V a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (nextExponentScalar j c e+V e+r) := by
  classical
  let K (x : O) := multipleSuccessorPower x 2 j
  let L (x : O) := nextExponentScalar j c x
  let G (x : O) := L x+V x
  have cp := zero_lt_one.trans c1
  have Ea {x : O} (ex : (ω:O)^x=x) : doubleOmegaCopies 2 x+G x=G x := by
    change doubleOmegaCopies 2 x+(L x+V x)=L x+V x
    rw [←add_assoc,nextExponentScalar_absorbs_two ji ex cp]
  constructor
  · intro reach
    obtain ⟨J,mJ,bJ,fJ⟩ := protected_held_head hR ea (by omega : 0<j)
    obtain ⟨P,mP,bP,fP⟩ := finite_nextExponentScalar_trace (j:=j) hR ea cp
      ((le_max_left _ _).trans_lt ca)
    obtain ⟨T,mT,bT,fT⟩ := tail.trace ea ((le_max_right _ _).trans_lt ca)
    let Q := insert (G a) (J∪(P∪T))
    have iJ : J⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have iP : P⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have iT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    have mG : G a∈Q := Finset.mem_insert_self _ _
    have KL : K a≤L a := by
      simpa only [K,L,nextExponentScalar,mul_one] using mul_le_mul_right c1.le (K a)
    have Jcap : K a+a≤L a := by
      have two : (1:O)+1≤c := Order.succ_eq_add_one (1:O) ▸ Order.succ_le_of_lt c1
      calc
        K a+a≤K a+K a := add_le_add_right
          (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j).le _
        _=K a*(1+1) := by rw [mul_add,mul_one]
        _≤L a := mul_le_mul_right two _
    have cap : ∀ x∈Q,x≤doubleOmegaCopies 2 a+G a+r := by
      rw [Ea ea]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_self_add
      rcases Finset.mem_union.mp hx with hj|hx
      · exact (bJ _ hj).trans (Jcap.trans (le_self_add.trans le_self_add))
      rcases Finset.mem_union.mp hx with hp|ht
      · exact (bP _ hp).trans ((add_le_add_right (room ea ca) _).trans le_self_add)
      · exact (bT _ ht).trans ((next_held_power_mono ea ji).trans (KL.trans (le_self_add.trans le_self_add)))
    have lift (f : O→O) (C : AddCopy R 1 Q f) (fix : ∀ x∈Q,x<a→f x=x)
        (ef : (ω:O)^(f a)=f a) (cf : max c floor<f a)
        (nested : ∀ i≤D,nestedPower (f a) i≤f (nestedPower a i))
        (higher : ∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i))
        (double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2))
        (head : doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a)) : G (f a)≤f (G a) := by
      have top := fJ f (C.restrict iJ) (fun x h=>fix x (iJ h)) ef
      have middle := fP f (C.restrict iP) (fun x h=>fix x (iP h)) ef
        ((le_max_left _ _).trans_lt cf) top
      have last := fT f (C.restrict iT) (fun x h=>fix x (iT h)) ef
        ((le_max_right _ _).trans_lt cf) nested higher double head
      exact (add_le_add middle last).trans_eq (C.add _ (iP mP) _ (iT mT) _ mG rfl)
    have H := protected_anchor_head_trace hR (by decide : 2≤(2:ℕ)) D N
      ea ca ra Q cap lift (by rw [Ea ea]; exact reach)
    intro p pa
    obtain ⟨e,pe,el,ec,er,ee,d⟩ := H p pa
    rw [Ea ee] at d
    exact ⟨e,pe,el,ec,er,ee,d⟩
  · intro cof
    obtain ⟨T,new,VT⟩ := nextExponentScalar_term ji floor (fun x s=>V x+s)
      (fun e fl rt=>(tail.small e fl rt).trans_le (next_held_power_mono e ji)) tail.term c cp
    obtain ⟨VK,E⟩ := VT ea ((le_max_left _ _).trans_lt ca) ((le_max_right _ _).trans_lt ca) ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea VK (new r) (by
      intro p pa
      obtain ⟨d,pd,da,fl,rd,de,reach⟩ := cof p pa
      obtain ⟨v,e⟩ := VT de ((le_max_left _ _).trans_lt fl) ((le_max_right _ _).trans_lt fl) rd
      exact ⟨d,da,pd,de,v,(by rw [e,←add_assoc]; exact reach)⟩)
    rw [E,Order.succ_eq_add_one,add_assoc] at J
    simpa only [add_assoc] using J

theorem next_exponent_scalar_buffered_step (hR : presents (·≤1) true R)
    {j : ℕ} (ji : 2≤j) {c a r : O} (c1 : 1<c) (ea : (ω:O)^a=a) (ca : c<a) (ra : r<a) :
    R 1 a (nextExponentScalar j c a+scaleTail c+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ c<d ∧ r<d ∧ (ω:O)^d=d ∧
        R 1 d (nextExponentScalar j c d+scaleTail c+r) := by
  have E : max c (scaleTail c)=c := max_eq_left (scaleTail_le c)
  have H := next_exponent_scalar_short_succ hR ji (ProtectedPreNextTail.fixed_atom R (scaleTail c))
    c1 (fun _ _=>le_rfl) ea (E.symm ▸ ca) ra
  simpa only [E] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.next_exponent_scalar_short_succ
