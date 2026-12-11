import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaSquaredMinimum

/-! A shared finite witness for two double-omega anchors and a protected source tail. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
set_option maxHeartbeats 2500000
variable {R : Rows}

private theorem source_lt_anchor {a : O} (ea : (ω:O)^a=a) : a<doubleOmegaAnchor a :=
  epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1

private theorem anchor_le_copies {a : O} (ea : (ω:O)^a=a) {c : ℕ} (c0 : 0<c) :
    doubleOmegaAnchor a≤doubleOmegaCopies c a := by
  have T : (1:O)≤(c:O) := by exact_mod_cast c0
  simpa only [doubleOmegaCopies,mul_one] using
    (isNormal_mul_right ((epsilon_pos ea).trans (source_lt_anchor ea))).monotone T

private noncomputable def coefficientMarks (b : O) (k : ℕ) : Finset O :=
  (Finset.range (k+1)).image (fun i : ℕ=>b*(i:O))

private theorem coefficientMarks_mem {b : O} {k i : ℕ} (hi : i≤k) :
    b*(i:O)∈coefficientMarks b k :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

private theorem coefficientMarks_le {b x : O} {k : ℕ} (h : x∈coefficientMarks b k) :
    x≤b*(k:O) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have le : i≤k := by have := Finset.mem_range.mp hi; omega
  exact mul_le_mul_right (by exact_mod_cast le) b

private theorem protect_coefficients {S : Finset O} {f : O→O} {b B : O} {k : ℕ}
    (cp : AddCopy R 1 S f) (keep0 : f 0=0) (marks : coefficientMarks b k⊆S) (base : B≤f b) :
    B*(k:O)≤f (b*(k:O)) := by
  have all (i : ℕ) (hi : i≤k) : B*(i:O)≤f (b*(i:O)) := by
    induction i with
    | zero=>simp [keep0]
    | succ i ih=>
      have H (x : O) : x*((i+1:ℕ):O)=x*(i:O)+x := by rw [Nat.cast_succ,mul_add,mul_one]
      have bS : b∈S := by
        simpa only [Nat.cast_one,mul_one] using marks (coefficientMarks_mem (show 1≤k by omega))
      rw [H]
      exact (add_le_add (ih (by omega)) base).trans_eq
        (cp.add _ (marks (coefficientMarks_mem (show i≤k by omega))) _ bS
          _ (marks (coefficientMarks_mem hi)) (H b).symm)
  exact all k le_rfl

/-- Attach a bounded tail under copies of the original fixed anchor. -/
noncomputable def attachDoubleOmegaAnchors (c : ℕ) (U : BandTerm) : BandTerm :=
  .node (multipleSuccessorExpTerm 2 1) c U

theorem attachDoubleOmegaAnchors_ok {a : O} {U : BandTerm} {c : ℕ}
    (ea : (ω:O)^a=a) (c0 : 0<c) (u : U.Valid a) (bound : U.val a<doubleOmegaAnchor a) :
    (attachDoubleOmegaAnchors c U).IsNew ∧ (attachDoubleOmegaAnchors c U).Valid a ∧
      (attachDoubleOmegaAnchors c U).val a=doubleOmegaCopies c a+U.val a := by
  obtain ⟨head,eq⟩ := multiple_successor_exp_term ea (by decide : 0<(2:ℕ)) 1
  have ex : (ω:O)^((multipleSuccessorExpTerm 2 1).val a)=doubleOmegaAnchor a := by
    rw [eq,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]
  have E : (attachDoubleOmegaAnchors c U).val a=doubleOmegaCopies c a+U.val a := by
    simp only [attachDoubleOmegaAnchors,BandTerm.val,ex,doubleOmegaCopies]
  refine ⟨trivial,⟨head,u,?_,c0,?_,?_⟩,E⟩
  · rw [eq]
    exact multipleSuccessorExponent_lower ea (by decide : 0<(2:ℕ)) 1
  · rwa [ex]
  · change a<(attachDoubleOmegaAnchors c U).val a
    rw [E]
    exact (source_lt_anchor ea).trans_le ((anchor_le_copies ea c0).trans le_self_add)

theorem nested_power_end_le_double_anchor {a : O} (ea : (ω:O)^a=a) (D : ℕ) :
    nestedPower a D+a≤doubleOmegaAnchor a := by
  have H : nestedPower a (D+1)≤omegaMultiplePower a 2 :=
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone
      ((natCast_lt_omega0 (D+1+2)).le.trans (by
        simpa only [mul_one,Nat.cast_two] using mul_le_mul_right
          (show (1:O)≤(2:O) by norm_num) (ω:O)))
  exact (epsilon_nestedPower_separated ea (Nat.lt_succ_self D)).le.trans
    (H.trans (omegaMultiple_le_multipleSuccessor ea 2 1))

theorem nested_square_end_le_double_anchor {a : O} (ea : (ω:O)^a=a) :
    nestedPower a 0+a≤doubleOmegaAnchor a := nested_power_end_le_double_anchor ea 0

theorem higher_omega_end_le_double_anchor {a : O} (ea : (ω:O)^a=a) (N : ℕ) :
    higherOmegaPowerEnd a N≤doubleOmegaAnchor a := by
  have E (i : ℕ) : higherOmegaPower a i=multipleSuccessorPower a 1 i := by
    simp only [higherOmegaPower,multipleSuccessorPower,Nat.cast_one,mul_one]
  have pad : higherOmegaPowerEnd a N≤higherOmegaPower a N+(a+1) := by
    unfold higherOmegaPowerEnd
    split <;> simp [le_self_add]
  rw [E] at pad
  exact pad.trans ((multipleSuccessorPower_separated ea (by decide : 0<(1:ℕ)) N).le.trans
    ((multipleSuccessorPower_lt_next ea 1 (N+1)).le.trans (omegaMultiple_le_multipleSuccessor ea 2 1)))

/-- Copy two fixed anchor blocks and an independently protected tail
using one finite witness. The tail guard is local to q; the older
nested-power guard is supplied for free. -/
theorem protected_anchor_head_trace (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) (D N : ℕ) {G : O→O} {floor a r : O} (ea : (ω:O)^a=a)
    (faFloor : floor<a) (ra : r<a)
    (q : Finset O) (qBound : ∀ x∈q,x≤doubleOmegaCopies c a+G a+r)
    (qLift : ∀ f : O→O, AddCopy R 1 q f → (∀ x∈q,x<a→f x=x) →
      (ω:O)^(f a)=f a → floor<f a →
      (∀ i ≤ D, nestedPower (f a) i≤f (nestedPower a i)) →
      (∀ i ≤ N, higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
      omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2) →
      doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a) → G (f a)≤f (G a))
    (reach : R 1 a (doubleOmegaCopies c a+G a+(r+1))) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (doubleOmegaCopies c d+G d+r) := by
  classical
  have c0 : 0<c := by omega
  intro p pa
  let A := doubleOmegaAnchor a
  let B := doubleOmegaCopies c a
  let S := B+G a
  let t := S+r
  let ca := coefficientMarks A c
  let cf := ca∪(q∪higherOmegaCopyMarkers a N)
  let F : Finset O := (((({0,1,p,a,a+1,r,floor,A,B,G a,S,t} : Finset O)∪cf)∪
    nestedCopyMarkers a D)∪omegaMultipleMarkers a 2)∪multipleSuccessorMarkers a 2 1
  have aA : a<A := source_lt_anchor ea
  have AB : A≤B := anchor_le_copies ea c0
  have St : S≤t := le_self_add
  have Bt : B≤t := le_self_add.trans St
  have old : omegaMultipleEnd a 2≤A :=
    omegaMultiple_end_le_multipleSuccessor ea (by decide) (by decide)
  have sqEnd : nestedPower a D+a≤A := nested_power_end_le_double_anchor ea D
  have newEnd : multipleSuccessorPowerEnd a 2 1≤B := by
    have big : A+A≤B := by
      have C : (2:O)≤(c:O) := by exact_mod_cast (show 2≤c from by omega)
      simpa only [doubleOmegaCopies,A,B,show (2:O)=1+1 by norm_num,mul_add,mul_one] using
        (isNormal_mul_right ((epsilon_pos ea).trans aA)).monotone C
    have low : A+a≤A+A := add_le_add_right (source_lt_anchor ea).le A
    simpa only [multipleSuccessorPowerEnd,if_neg (by decide : (1:ℕ)≠0),A,doubleOmegaAnchor] using low.trans big
  have star : doubleOmegaCopies c a+G a+(r+1)=Order.succ t := by
    simp only [t,S,B,Order.succ_eq_add_one,add_assoc]
  have aB : a<B := aA.trans_le AB
  have bound (x : O) (hx : x∈F) : x<doubleOmegaCopies c a+G a+(r+1) := by
    rw [star]
    apply (Order.lt_succ_iff).mpr
    have at' : a≤t := aB.le.trans Bt
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · rcases Finset.mem_union.mp hx with hx|hx
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
            rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact zero_le
            · exact (one_lt_omega0.trans (omega_lt_of_epsilon ea)).le.trans at'
            · exact pa.le.trans at'
            · exact at'
            · exact (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt aB).trans Bt
            · exact ra.le.trans at'
            · exact faFloor.le.trans at'
            · exact AB.trans Bt
            · exact Bt
            · exact le_add_self.trans St
            · exact St
            · rfl
          · rcases Finset.mem_union.mp hx with hx|hx
            · exact (coefficientMarks_le hx).trans Bt
            · rcases Finset.mem_union.mp hx with hq|hN
              · exact qBound _ hq
              · exact ((higherOmegaCopyMarkers_le ea hN).trans
                  (higher_omega_end_le_double_anchor ea N)).trans (AB.trans Bt)
        · exact (nestedCopyMarkers_le ea hx).trans (sqEnd.trans (AB.trans Bt))
      · exact (omegaMultipleMarkers_le ea hx).trans (old.trans (AB.trans Bt))
    · exact (multipleSuccessorMarkers_le ea (by decide) hx).trans (newEnd.trans Bt)
  obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
  have f0 : (0:O)∈F := by simp [F]
  have f1 : (1:O)∈F := by simp [F]
  have fp : p∈F := by simp [F]
  have fa : a∈F := by simp [F]
  have fa1 : a+1∈F := by simp [F]
  have fr : r∈F := by simp [F]
  have fA : A∈F := by simp [F]
  have fB : B∈F := by simp [F]
  have fl : floor∈F := by simp [F]
  have fG : G a∈F := by simp [F]
  have fS : S∈F := by simp [F]
  have ft : t∈F := by simp [F]
  have mc : coefficientMarks A c⊆F := fun _ h=>by simp [F,cf,ca,h]
  have mq : q⊆F := fun _ h=>by simp [F,cf,h]
  have mH : higherOmegaCopyMarkers a N⊆F := fun _ h=>by simp [F,cf,h]
  have incN : nestedCopyMarkers a D⊆F :=
    fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have incO : omegaMultipleMarkers a 2⊆F :=
    fun _ hx=>Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have incJ : multipleSuccessorMarkers a 2 1⊆F :=
    fun _ hx=>Finset.mem_union_right _ hx
  have lt {x y : O} (hx : x∈F) (hy : y∈F) (h : x<y) : f x<f y :=
    lt_of_not_ge (fun ge=>h.not_ge ((ord y hy x hx).mpr ge))
  have dp : p<f a := (fix p fp pa) ▸ lt fp fa pa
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
  have orig := rowOne_between hR le_rfl (aA.le.trans (AB.trans Bt)) (bound t ft).le reach
  have origSq := rowOne_between hR le_rfl
    ((epsilon_lt_nestedPower ea D).le.trans le_self_add) (sqEnd.trans (AB.trans Bt)) orig
  obtain ⟨de,sq⟩ := protected_nested_powers hR ea fa (zero_le.trans_lt dp) incN C origSq
  have one : doubleOmegaAnchor (f a)≤f A :=
    protected_multipleSuccessorPowers hR ea de fa fa1 f1
      (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C (by decide) 1 incO incJ
  have keep0 : f 0=0 := fix 0 f0 (epsilon_pos ea)
  have first := protect_coefficients C keep0 mc one
  have md : floor<f a := (fix floor fl faFloor) ▸ lt fl fa faFloor
  have higher (i : ℕ) (iN : i≤N) : higherOmegaPower (f a) i≤f (higherOmegaPower a i) := by
    apply protected_higherOmegaPowers hR ea de fa fa1 f1
      (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C i
    intro x hx
    apply mH
    rcases Finset.mem_union.mp hx with H|H
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp H
      exact higherOmegaPower_mem_markers ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans iN)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp H
      exact higherOmegaPowerEnd_mem_markers ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans iN)
  have double : omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2) :=
    protected_omegaMultiplePowers hR ea de fa fa1 f1
      (fix 1 f1 (one_lt_omega0.trans (omega_lt_of_epsilon ea))) C 2 (by decide)
      (fun i _ i2=>⟨incO (omegaMultiple_mem_markers i2).1,incO (omegaMultiple_mem_markers i2).2⟩)
  have blocks := qLift f (C.restrict mq) (fun x hx xa=>fix x (mq hx) xa)
    de md sq higher double one
  have sE := C.add _ fB _ fG _ fS (show B+G a=S from rfl)
  have tE := C.add _ fS _ fr _ ft (show S+r=t from rfl)
  have low : doubleOmegaCopies c (f a)+G (f a)+r≤f t := by
    rw [←tE,←sE,fix r fr ra]
    exact add_le_add_left (add_le_add first blocks) _
  have reachD := C.row 1 le_rfl _ fa _ ft orig
  exact ⟨f a,dp,hf a fa,md,dr,de,rowOne_between hR le_rfl
    ((source_lt_anchor de).le.trans ((anchor_le_copies de c0).trans (le_self_add.trans le_self_add))) low reachD⟩

theorem protected_two_anchor_tail_reflect_with_bands (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) (D N : ℕ) {G : O→O} {floor a r : O} (ea : (ω:O)^a=a)
    (faFloor : floor<a) (ra : r<a) (Ga : G a≤doubleOmegaAnchor a)
    (q : Finset O) (qBound : ∀ x∈q,x≤doubleOmegaAnchor a)
    (qLift : ∀ f : O→O, AddCopy R 1 q f → (∀ x∈q,x<a→f x=x) →
      (ω:O)^(f a)=f a → floor<f a →
      (∀ i ≤ D, nestedPower (f a) i≤f (nestedPower a i)) →
      (∀ i ≤ N, higherOmegaPower (f a) i≤f (higherOmegaPower a i)) →
      omegaMultiplePower (f a) 2≤f (omegaMultiplePower a 2) → G (f a)≤f (G a))
    (reach : R 1 a (doubleOmegaCopies c a+G a+(r+1))) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (doubleOmegaCopies c d+G d+r) := by
  have ab := anchor_le_copies ea (by omega : 0<c)
  exact protected_anchor_head_trace hR c2 D N ea faFloor ra q
    (fun x hx=>(qBound x hx).trans (ab.trans (le_self_add.trans le_self_add)))
    (fun f C fix e fl nested higher second _=>qLift f C fix e fl nested higher second) reach

theorem protected_two_anchor_tail_reflect_with_omega (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) (D N : ℕ) {G : O→O} {floor a r : O} (ea : (ω:O)^a=a)
    (faFloor : floor<a) (ra : r<a) (Ga : G a≤doubleOmegaAnchor a)
    (q : Finset O) (qBound : ∀ x∈q,x≤doubleOmegaAnchor a)
    (qLift : ∀ f : O→O, AddCopy R 1 q f → (∀ x∈q,x<a→f x=x) →
      (ω:O)^(f a)=f a → floor<f a →
      (∀ i ≤ D, nestedPower (f a) i≤f (nestedPower a i)) →
      (∀ i ≤ N, higherOmegaPower (f a) i≤f (higherOmegaPower a i)) → G (f a)≤f (G a))
    (reach : R 1 a (doubleOmegaCopies c a+G a+(r+1))) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (doubleOmegaCopies c d+G d+r) := by
  exact protected_two_anchor_tail_reflect_with_bands hR c2 D N ea faFloor ra Ga q qBound
    (fun f C fix e fl nested higher _=>qLift f C fix e fl nested higher) reach

theorem protected_two_anchor_tail_reflect_through (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) (D : ℕ) {G : O→O} {floor a r : O} (ea : (ω:O)^a=a)
    (faFloor : floor<a) (ra : r<a) (Ga : G a≤doubleOmegaAnchor a)
    (q : Finset O) (qBound : ∀ x∈q,x≤doubleOmegaAnchor a)
    (qLift : ∀ f : O→O, AddCopy R 1 q f → (∀ x∈q,x<a→f x=x) →
      (ω:O)^(f a)=f a → floor<f a →
      (∀ i ≤ D, nestedPower (f a) i≤f (nestedPower a i)) → G (f a)≤f (G a))
    (reach : R 1 a (doubleOmegaCopies c a+G a+(r+1))) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (doubleOmegaCopies c d+G d+r) := by
  exact protected_two_anchor_tail_reflect_with_omega hR c2 D 0 ea faFloor ra Ga q qBound
    (fun f C fix e fl nested _=>qLift f C fix e fl nested) reach

theorem protected_two_anchor_tail_reflect (hR : presents (·≤1) true R)
    {c : ℕ} (c2 : 2≤c) {G : O→O} {floor a r : O} (ea : (ω:O)^a=a)
    (faFloor : floor<a) (ra : r<a) (Ga : G a≤doubleOmegaAnchor a)
    (q : Finset O) (qBound : ∀ x∈q,x≤doubleOmegaAnchor a)
    (qLift : ∀ f : O→O, AddCopy R 1 q f → (∀ x∈q,x<a→f x=x) →
      (ω:O)^(f a)=f a → floor<f a →
      nestedPower (f a) 0≤f (nestedPower a 0) → G (f a)≤f (G a))
    (reach : R 1 a (doubleOmegaCopies c a+G a+(r+1))) :
    ∀ p<a, ∃ d, p<d ∧ d<a ∧ floor<d ∧ r<d ∧ (ω:O)^d=d ∧
      R 1 d (doubleOmegaCopies c d+G d+r) := by
  exact protected_two_anchor_tail_reflect_through hR c2 0 ea faFloor ra Ga q qBound
    (fun f C fix e fl old=>qLift f C fix e fl (old 0 le_rfl)) reach

end LogicUnity.CrossRepo
