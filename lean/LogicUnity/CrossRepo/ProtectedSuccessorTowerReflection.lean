import LogicUnity.CrossRepo.ProtectedSuccessorTowerTail

/-! Uniform finite-successor reflection: use all the lower power
sentinels in one finite witness, rather than adding a new special
reflection proof at each stage. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem tower_scalar_short_succ_of_room (hR : presents (·≤1) true R)
    {N D j : ℕ} (ji : 2≤j) {floor : O} {V : O→O}
    (tail : ProtectedSuccessorTowerTail R N D j floor V) {c a r : O} (cp : 0<c)
    (room : ∀ {x : O}, (ω:O)^x=x → max c floor<x → scaleTail c≤V x)
    (headRoom : multipleSuccessorPower a 2 j+a≤nextExponentScalar j c a+V a)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (nextExponentScalar j c a+V a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (nextExponentScalar j c e+V e+r) := by
  classical
  let K (x : O) := multipleSuccessorPower x 2 j
  let L (x : O) := nextExponentScalar j c x
  let G (x : O) := L x+V x
  have Ea {x : O} (ex : (ω:O)^x=x) : doubleOmegaCopies 2 x+G x=G x := by
    change doubleOmegaCopies 2 x+(L x+V x)=L x+V x
    rw [←add_assoc,nextExponentScalar_absorbs_two ji ex cp]
  constructor
  · intro reach
    have W (i : Fin j) :
        ∃ J : Finset O, multipleSuccessorPower a 2 (i.val+1)∈J ∧
          (∀ x∈J,x≤multipleSuccessorPower a 2 (i.val+1)+a) ∧
          ∀ f : O→O, AddCopy R 1 J f → (∀ x∈J,x<a→f x=x) → (ω:O)^(f a)=f a →
            multipleSuccessorPower (f a) 2 (i.val+1)≤f (multipleSuccessorPower a 2 (i.val+1)) :=
      protected_held_head hR ea (Nat.succ_pos _)
    choose J mJ bJ fJ using W
    let U := Finset.univ.biUnion J
    have inc (i : Fin j) : J i⊆U := fun _ hi=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
    obtain ⟨P,mP,bP,fP⟩ := finite_nextExponentScalar_trace (j:=j) hR ea cp
      ((le_max_left _ _).trans_lt ca)
    obtain ⟨T,mT,bT,fT⟩ := tail.trace ea ((le_max_right _ _).trans_lt ca)
    let Q := insert (G a) (U∪(P∪T))
    have iU : U⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have iP : P⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have iT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    have mG : G a∈Q := Finset.mem_insert_self _ _
    have KL : K a≤L a := by
      simpa only [K,L,nextExponentScalar,mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (K a)
    have cap : ∀ x∈Q,x≤doubleOmegaCopies 2 a+G a+r := by
      rw [Ea ea]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_self_add
      rcases Finset.mem_union.mp hx with hj|hx
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
        have le : multipleSuccessorPower a 2 (i.val+1)≤K a :=
          next_held_power_mono ea (Nat.succ_le_of_lt i.isLt)
        exact (bJ i _ hi).trans ((add_le_add_left le a).trans (headRoom.trans le_self_add))
      rcases Finset.mem_union.mp hx with hp|ht
      · exact (bP _ hp).trans ((add_le_add_right (room ea ca) _).trans le_self_add)
      · exact (bT _ ht).trans (KL.trans (le_self_add.trans le_self_add))
    have lift (f : O→O) (C : AddCopy R 1 Q f) (fix : ∀ x∈Q,x<a→f x=x)
        (ef : (ω:O)^(f a)=f a) (cf : max c floor<f a)
        (nested : ∀ i≤D,nestedPower (f a) i≤f (nestedPower a i))
        (higher : ∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i))
        (double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2))
        (head : doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a)) : G (f a)≤f (G a) := by
      have Kforce (i : ℕ) (hi : i≤j) :
          multipleSuccessorPower (f a) 2 i≤f (multipleSuccessorPower a 2 i) := by
        cases i with
        | zero=>simpa only [multipleSuccessorPower_zero] using double
        | succ i=>
          let k : Fin j := ⟨i,by omega⟩
          have m : J k⊆Q := (inc k).trans iU
          exact fJ k f (C.restrict m) (fun x h=>fix x (m h)) ef
      have middle := fP f (C.restrict iP) (fun x h=>fix x (iP h)) ef
        ((le_max_left _ _).trans_lt cf) (Kforce j le_rfl)
      have last := fT f (C.restrict iT) (fun x h=>fix x (iT h)) ef
        ((le_max_right _ _).trans_lt cf) nested higher (fun i h=>Kforce i h.le)
      exact (add_le_add middle last).trans_eq (C.add _ (iP mP) _ (iT mT) _ mG rfl)
    have H := protected_anchor_head_trace hR (by decide : 2≤(2:ℕ)) D N
      ea ca ra Q cap lift (by rw [Ea ea]; exact reach)
    intro p pa
    obtain ⟨e,pe,el,ec,er,ee,d⟩ := H p pa
    rw [Ea ee] at d
    exact ⟨e,pe,el,ec,er,ee,d⟩
  · intro cof
    obtain ⟨T,new,VT⟩ := nextExponentScalar_term ji floor (fun x s=>V x+s)
      tail.small tail.term c cp
    obtain ⟨VK,E⟩ := VT ea ((le_max_left _ _).trans_lt ca) ((le_max_right _ _).trans_lt ca) ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea VK (new r) (by
      intro p pa
      obtain ⟨d,pd,da,fl,rd,de,reach⟩ := cof p pa
      obtain ⟨v,e⟩ := VT de ((le_max_left _ _).trans_lt fl) ((le_max_right _ _).trans_lt fl) rd
      exact ⟨d,da,pd,de,v,(by rw [e,←add_assoc]; exact reach)⟩)
    rw [E,Order.succ_eq_add_one,add_assoc] at J
    simpa only [add_assoc] using J

theorem tower_scalar_short_succ (hR : presents (·≤1) true R)
    {N D j : ℕ} (ji : 2≤j) {floor : O} {V : O→O}
    (tail : ProtectedSuccessorTowerTail R N D j floor V) {c a r : O} (c1 : 1<c)
    (room : ∀ {x : O}, (ω:O)^x=x → max c floor<x → scaleTail c≤V x)
    (ea : (ω:O)^a=a) (ca : max c floor<a) (ra : r<a) :
    R 1 a (nextExponentScalar j c a+V a+(r+1)) ↔
      ∀ p<a, ∃ e, p<e ∧ e<a ∧ max c floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (nextExponentScalar j c e+V e+r) := by
  let K := multipleSuccessorPower a 2 j
  have two : (1:O)+1≤c := Order.succ_eq_add_one (1:O) ▸ Order.succ_le_of_lt c1
  have head : K+a≤nextExponentScalar j c a := calc
    K+a≤K+K := add_le_add_right
      (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j).le _
    _=K*(1+1) := by rw [mul_add,mul_one]
    _≤nextExponentScalar j c a := mul_le_mul_right two _
  exact tower_scalar_short_succ_of_room hR ji tail (zero_lt_one.trans c1) room
    (head.trans le_self_add) ea ca ra

theorem tower_scalar_buffered_step (hR : presents (·≤1) true R)
    {j : ℕ} (ji : 2≤j) {c a r : O} (c1 : 1<c) (ea : (ω:O)^a=a) (ca : c<a) (ra : r<a) :
    R 1 a (nextExponentScalar j c a+scaleTail c+(r+1)) ↔
      ∀ p<a, ∃ d, p<d ∧ d<a ∧ c<d ∧ r<d ∧ (ω:O)^d=d ∧
        R 1 d (nextExponentScalar j c d+scaleTail c+r) := by
  have E : max c (scaleTail c)=c := max_eq_left (scaleTail_le c)
  have H := tower_scalar_short_succ hR ji (ProtectedSuccessorTowerTail.fixed_atom R ji (scaleTail c))
    c1 (fun _ _=>le_rfl) ea (E.symm ▸ ca) ra
  simpa only [E] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.tower_scalar_short_succ
