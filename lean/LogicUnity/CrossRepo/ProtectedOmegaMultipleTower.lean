import LogicUnity.CrossRepo.ProtectedSuccessorTowerTail
import LogicUnity.CrossRepo.OmegaMultipleLeadingCoefficient

/-! A whole later omega-multiple head protects all proper coefficients
in an arbitrary finite double-omega successor tower. The leading
power and every marker needed by the lower tower share one finite
copy witness. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem double_tower_lt_omegaMultiple {a : O} (ea : (ω:O)^a=a)
    {k : ℕ} (kp : 3≤k) (j : ℕ) :
    multipleSuccessorPower a 2 j<omegaMultiplePower a k :=
  (multipleSuccessorPower_lt_next ea 2 j).trans_le
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
      (mul_le_mul_right (Nat.cast_le.mpr kp) (ω:O)))

theorem omega_scaled_multiple_tower_short_succ (hR : presents (·≤1) true R)
    {N D j k : ℕ} (kp : 3≤k) (_ji : 2≤j) {floor q : O} (qp : 0<q) {V : O→O}
    (tail : ProtectedSuccessorTowerTail R N D j floor V)
    {a r : O} (ea : (ω:O)^a=a) (fa : max q floor<a) (ra : r<a)
    (room : a+1≤V a) :
    R 1 a (omegaMultiplePower a k*q+V a+(r+1)) ↔
      ∀ p<a,∃ e,p<e ∧ e<a ∧ max q floor<e ∧ r<e ∧ (ω:O)^e=e ∧
        R 1 e (omegaMultiplePower e k*q+V e+r) := by
  classical
  let L (x : O) := omegaMultiplePower x k
  let H (x : O) := L x*q
  let G (x : O) := H x+V x
  have kpos : 0<k := by omega
  have E {x : O} (ex : (ω:O)^x=x) : doubleOmegaCopies 2 x+G x=G x := by
    have A : doubleOmegaCopies 2 x<L x := by
      have A := (isNormal_mul_right ((epsilon_pos ex).trans (show x<doubleOmegaAnchor x from epsilon_lt_multipleSuccessorPower ex (by decide : 0<(2:ℕ)) 1))).strictMono
        ((natCast_lt_omega0 2).trans (omega_lt_of_epsilon ex))
      exact (show doubleOmegaCopies 2 x<doubleOmegaAnchor x*x by
        simpa only [doubleOmegaCopies,Nat.cast_two] using A).trans
        ((doubleOmegaAnchor_mul_source x).symm ▸ double_tower_lt_omegaMultiple ex kp 2)
    have P : doubleOmegaCopies 2 x+H x=H x := by
      have abs : doubleOmegaCopies 2 x+L x=L x := by
        unfold L at A ⊢
        rw [omegaMultiplePower_pureExponent ex] at A ⊢
        exact add_omega0_opow A
      obtain ⟨m,hm⟩ := exists_add_of_le (Order.one_le_iff_pos.mpr qp)
      unfold H
      rw [hm,mul_add,mul_one,←add_assoc,abs]
    change doubleOmegaCopies 2 x+(H x+V x)=H x+V x
    rw [←add_assoc,P]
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
    obtain ⟨T,mT,bT,fT⟩ := tail.trace ea ((le_max_right _ _).trans_lt fa)
    obtain ⟨P,mP,bP,fP⟩ := finite_omegaMultiple_coefficient_trace hR ea qp
      ((le_max_left _ _).trans_lt fa) kpos
    let M := ({1,a,a+1} : Finset O)∪omegaMultipleMarkers a k
    let Q := insert (G a) (U∪(M∪(P∪T)))
    have iU : U⊆Q := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have iM : M⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have iP : P⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    have iT : T⊆Q := fun _ h=>Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
    have mG : G a∈Q := Finset.mem_insert_self _ _
    have mk (i : ℕ) (ik : i≤k) :
        omegaMultiplePower a i∈Q ∧ omegaMultipleEnd a i∈Q := by
      have m := omegaMultiple_mem_markers (a:=a) ik
      exact ⟨iM (Finset.mem_union_right _ m.1),iM (Finset.mem_union_right _ m.2)⟩
    have LH : L a≤H a := by
      simpa only [H,mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr qp) (L a)
    have full : omegaMultipleEnd a k≤G a :=
      add_le_add LH room
    have aH : a<H a := (omegaMultiplePower_gt_source ea kpos).trans_le LH
    have cap : ∀ x∈Q,x≤doubleOmegaCopies 2 a+G a+r := by
      rw [E ea]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact le_self_add
      rcases Finset.mem_union.mp hx with hj|hx
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
        exact (bJ i _ hi).trans ((add_le_add (double_tower_lt_omegaMultiple ea kp _).le
          (le_self_add : a≤a+1)).trans (full.trans le_self_add))
      rcases Finset.mem_union.mp hx with hm|ht
      · rcases Finset.mem_union.mp hm with hd|ho
        · have A := aH
          have a1 : a+1≤H a := Order.succ_eq_add_one a ▸ Order.succ_le_of_lt A
          have B : (1:O)≤a := Order.one_le_iff_pos.mpr (epsilon_pos ea)
          simp only [Finset.mem_insert,Finset.mem_singleton] at hd
          rcases hd with rfl|rfl|rfl
          · exact B.trans (A.le.trans (le_self_add.trans le_self_add))
          · exact A.le.trans (le_self_add.trans le_self_add)
          · exact a1.trans (le_self_add.trans le_self_add)
        · exact (omegaMultipleMarkers_le ea ho).trans (full.trans le_self_add)
      · rcases Finset.mem_union.mp ht with hp|ht
        · exact (bP _ hp).trans ((add_le_add_right
            (((scaleTail_le q).trans ((le_max_left _ _).trans_lt fa).le).trans (le_self_add.trans room)) _).trans le_self_add)
        · exact (bT _ ht).trans (((double_tower_lt_omegaMultiple ea kp _).le.trans LH).trans
            (le_self_add.trans le_self_add))
    have lift (f : O→O) (C : AddCopy R 1 Q f) (fix : ∀ x∈Q,x<a→f x=x)
        (ef : (ω:O)^(f a)=f a) (ff : max q floor<f a)
        (nested : ∀ i≤D,nestedPower (f a) i≤f (nestedPower a i))
        (higher : ∀ i≤N,higherOmegaPower (f a) i≤f (higherOmegaPower a i))
        (double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2))
        (_ : doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a)) : G (f a)≤f (G a) := by
      have fA : a∈Q := iM (by simp [M])
      have fA1 : a+1∈Q := iM (by simp [M])
      have f1 : (1:O)∈Q := iM (by simp [M])
      have Kforce (i : ℕ) (hi : i<j) :
          multipleSuccessorPower (f a) 2 i≤f (multipleSuccessorPower a 2 i) := by
        cases i with
        | zero=>simpa only [multipleSuccessorPower_zero] using double
        | succ i=>
          let z : Fin j := ⟨i,by omega⟩
          have m : J z⊆Q := (inc z).trans iU
          exact fJ z f (C.restrict m) (fun x h=>fix x (m h)) ef
      have main := protected_omegaMultiplePowers hR ea ef fA fA1 f1
        (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C k kpos
        (fun i _ ik=>mk i ik)
      have first := fP f (C.restrict iP) (fun x h=>fix x (iP h)) ef
        ((le_max_left _ _).trans_lt ff) main
      have last := fT f (C.restrict iT) (fun x h=>fix x (iT h)) ef ((le_max_right _ _).trans_lt ff) nested higher Kforce
      exact (add_le_add first last).trans_eq (C.add _ (iP mP) _ (iT mT) _ mG rfl)
    have H := protected_anchor_head_trace hR (by decide : 2≤(2:ℕ)) D N ea fa ra Q cap lift
      (by rw [E ea]; exact reach)
    intro p pa
    obtain ⟨e,pe,el,ec,er,ee,d⟩ := H p pa
    rw [E ee] at d
    exact ⟨e,pe,el,ec,er,ee,d⟩
  · intro cof
    obtain ⟨T,new,VT⟩ := omegaMultiple_coefficient_term (k:=k) kpos floor (fun x s=>V x+s)
      (fun e f r=>(tail.small e f r).trans (double_tower_lt_omegaMultiple e kp j)) tail.term q qp
    obtain ⟨VK,F⟩ := VT ea ((le_max_left _ _).trans_lt fa) ((le_max_right _ _).trans_lt fa) ra
    have J := rowOne_succ_of_cofinal_bandTerms hR ea VK (new r) (by
      intro p pa
      obtain ⟨d,pd,da,fl,rd,de,reach⟩ := cof p pa
      obtain ⟨v,e⟩ := VT de ((le_max_left _ _).trans_lt fl) ((le_max_right _ _).trans_lt fl) rd
      exact ⟨d,da,pd,de,v,by simpa only [e,←add_assoc] using reach⟩)
    rw [F,Order.succ_eq_add_one] at J
    simpa only [add_assoc] using J

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_scaled_multiple_tower_short_succ
