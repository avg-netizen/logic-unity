import LogicUnity.CrossRepo.O13Gain2Caps

/-! Ordinal sandwich for arbitrary indices and the K-prime diagonal. -/
namespace LogicUnity.CrossRepo.O13Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2 O9Gain2
open O12Gain2 (jump jumpLt jumpMono run first nodeEq howardE)
open LogicUnity.TrackA
open Gain2KPrimeLower (child)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open scoped Ordinal
variable {i p a : O} {u : D}

theorem htSmall (x : S) : ht x < Ω := by
  induction x with
  | z => exact omega_pos 1
  | s _ ih => exact omegaSucc ih
  | lim _ ih => exact Ordinal.iSup_lt_omega_one ih

private theorem more {j} (d : All p (band i) u) (l : i ≤ j) : All p (band j) u :=
  fun k => (dialog k).more (bandNormal.monotone l) (d k)

/-- Starting at an epsilon budget, spend at most ω^height epsilon steps. -/
theorem sendCap (v : S) (h : i+ω^ht v ≤ p) (d : All p (band i) u) :
    All p (band (i+ω^ht v)) (send u v) := by
  induction v generalizing i u with
  | z =>
    rw [ht,opow_zero] at h ⊢
    have l := bandNormal.strictMono (lt_add_one i)
    have e := bandE (i+1)
    have c : Paid p (band i) := .new ((lt_add_one i).trans_le (h.trans le_self_add))
    exact fun k => (dialog k).more (plus e l (pow e l)).le (self c d k)
  | s v ih =>
    rw [ht,opow_add_one] at h ⊢
    have l (n : ℕ) : i+ω^ht v*(n:O) ≤ i+ω^ht v*ω :=
      add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 n).le _)
    have aux (n : ℕ) : All p (band (i+ω^ht v*(n:O))) (train u v n) := by
      induction n with
      | zero => simpa [train] using d
      | succ n r =>
        have m := (l (n+1)).trans h
        rw [Nat.cast_succ,mul_add,mul_one,←add_assoc] at m ⊢
        rw [train,Function.iterate_succ_apply']; exact ih m r
    intro k; apply (dialog k).join; intro x _
    refine ⟨dy (fun w => send w v) u,?_,fun n => (dialog k).up (le_max_left ..)
      (more (aux (2^n)) (l _) k)⟩
    rw [fan,send]; exact .lim _
  | lim v ih =>
    intro k; apply (dialog k).join; intro x _
    refine ⟨fun n => send u (v n),?_,fun n => (dialog k).up (le_max_left ..) ?_⟩
    · rw [fan,send]; exact .lim _
    have l : ht (v n) ≤ ht (.lim v) := Ordinal.le_iSup (fun j => ht (v j)) n
    have m := add_le_add (le_refl i) ((isNormal_opow one_lt_omega0).monotone l)
    exact more (ih n (m.trans h) d) m k

theorem sendSafe (v : S) : Safe (ω^ht v) (band (ω^ht v)) (run (send .z v)) := by
  have h := sendCap (i := 0) (p := ω^ht v) v (zero_add _).le
    (u := .z) (fun k => (dialog k).up zero_le ((dialog k).more (bandHigh 0) (origin k)))
  rw [zero_add] at h
  have l : Ω < band (ω^ht v) := (bandHigh 0).trans_lt
    (bandNormal.strictMono (opow_pos _ omega0_pos))
  have e := bandE (ω^ht v)
  have f : kBill < band (ω^ht v) := plus e l (pow e (plus e l (pow e (plus e l (pow e l)))))
  have eq : bill kBill (bill Ω (band (ω^ht v))) = band (ω^ht v) := by
    unfold bill
    rw [add_omega0_opow (l.trans_eq e.symm),e,add_omega0_opow (f.trans_eq e.symm),e]
  simpa only [eq] using runCap h

noncomputable def upper (v x : O) := psi (band (ω^v)) (max (ω^v) x)

theorem sendUpper (v x : S) : ht (run (send .z v) x) ≤ upper (ht v) (ht x) ∧
    upper (ht v) (ht x) < Ω := by
  have h := psiSpec (band (ω^ht v)) (max_lt (omegaPow (htSmall v)) (htSmall x))
  exact ⟨sendSafe v h.2.1 ((le_max_left ..).trans_lt h.1) h.2.2 x
    ((le_max_right ..).trans_lt h.1),h.2.1⟩

theorem phiUpper (x y : S) : ht (Φ x y) ≤ upper (ω^ht y) (ht x) ∧ upper (ω^ht y) (ht x) < Ω := by
  have h := sendUpper (addNode .z y) x
  rw [nodeEq,ht,zero_add] at h; exact h

theorem phiLower (x y : S) {i : O} (l : 1+i ≤ ω^ht y) : Hier jump i (ht x) ≤ ht (Φ x y) := by
  apply transfinite (addNode .z y); rwa [nodeEq,ht,zero_add]

private theorem diagonal (x : S) : Hier jump (ht x) (ht x) ≤ ht (Φ x x) := by
  apply phiLower
  rcases eq_or_ne (ht x) 0 with h|h
  · simp [h]
  have l : 1 < ω^ht x := one_lt_opow.mpr ⟨one_lt_omega0,h⟩
  exact (add_le_add le_rfl (right_le_opow _ one_lt_omega0)).trans (add_omega0_opow l).le

/-- The mass map is redundant at *every* positive child. -/
theorem sendE (v x : S) (h : 0 < ht v) : E (ht (run (send .z v) x)) := by
  have aux (w : S) (l : 0 < ht w) : ∀ z < ht (run (send .z w) x),
      ∃ b, z < b ∧ b ≤ ht (run (send .z w) x) ∧ E b := by
    induction w with
    | z => exact False.elim l.false
    | s y =>
      have p := zero_le.trans_lt (grows (send .z (.s y)) x)
      intro z hz
      refine ⟨_,hz,le_rfl,(O11Gain2.kRank.2 p ?_).1⟩
      intro t ht'
      obtain ⟨_,rfl,w,r,m⟩ := closed .z y x 0 t ht'
      exact ⟨_,rfl,w,r,(O11Gain2.encloses ..).trans_lt m⟩
    | lim v ih =>
      rw [ht] at l; obtain ⟨j,jp⟩ := Ordinal.lt_iSup_iff.mp l
      unfold run; rw [send.eq_3,copy.eq_3,ht]
      intro z hz; obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hz
      by_cases k : 0 < ht (v n)
      · obtain ⟨b,u,t,e⟩ := ih n k _ hn; exact ⟨b,u,t.trans (Ordinal.le_iSup _ n),e⟩
      have zero (w : S) (m : ¬ 0 < ht w) : ht (run (send .z w) x) ≤ jump (ht x) := by
        induction w with
        | z => rw [←O12Gain2.zeroExact,Φ,head,addNode,send.eq_2,copy.eq_3,ht]; exact Ordinal.le_iSup _ 0
        | s w => exact False.elim (m (zero_le.trans_lt (lt_add_one _)))
        | lim f r =>
          unfold run; rw [send.eq_3,copy.eq_3,ht]
          exact Ordinal.iSup_le fun i => r i fun b => m (b.trans_le (Ordinal.le_iSup (fun i => ht (f i)) i))
      obtain ⟨b,u,t,e⟩ := ih j jp _ (hn.trans_le ((zero _ k).trans (firstStep _ _ jp)))
      exact ⟨b,u,t.trans (Ordinal.le_iSup _ j),e⟩
  refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
  intro r
  obtain ⟨z,l,m⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt (grows ..)) r
  obtain ⟨b,u,t,e⟩ := aux v h z l
  exact (m _ u).not_ge (e.le.trans t)

theorem phiE (x y : S) : E (ht (Φ x y)) := by
  apply sendE (addNode .z y); rw [nodeEq,ht,zero_add]; exact opow_pos _ omega0_pos

theorem childEq (n : ℕ) : r (child (n+1)) = ht (O10Gain2.seq (n+1)) := by
  rw [O8Gain2.feedRank,feedEq,mass,O10Gain2.seq,phiE,phiE]

noncomputable def iterJump (n : ℕ) := (fun i => Hier jump i i)^[n] 0

theorem seqLower (n : ℕ) : iterJump n ≤ ht (O10Gain2.seq n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    unfold iterJump; rw [Function.iterate_succ_apply']
    exact ((Hier_mono jumpMono _ ih).trans (Hier_idx_mono jumpLt _ ih)).trans (diagonal _)

theorem second : Hier jump howardThreshold howardThreshold ≤ ht (O10Gain2.seq 2) ∧
    ht (O10Gain2.seq 2) = r (child 2) ∧ ht (O10Gain2.seq 2) ≤ upper howardThreshold howardThreshold := by
  have h := phiUpper (O10Gain2.seq 1) (O10Gain2.seq 1)
  rw [first,howardE] at h
  exact ⟨by rw [←first]; exact diagonal _,(childEq 1).symm,h.1⟩

theorem rootEq : r KPRoot = ⨆ n : ℕ, ht (O10Gain2.seq n) := by
  rw [parentEq]
  have eq (m : ℕ) (l : 0 < m) : mass (ht (O10Gain2.seq m)) = ht (O10Gain2.seq m) := by
    cases m with
    | zero => omega
    | succ m => rw [mass,O10Gain2.seq,phiE,phiE]
  simp_rw [eq _ (pow_pos (by decide : 0 < (2:ℕ)) _)]
  refine le_antisymm (Ordinal.iSup_le fun n => Ordinal.le_iSup _ _) (Ordinal.iSup_le fun n => ?_)
  exact (O11Gain2.seqStrict.monotone (Nat.le_succ n |>.trans Nat.lt_two_pow_self.le)).trans
    (Ordinal.le_iSup (fun n => ht (O10Gain2.seq (2^(n+1)))) n)

noncomputable def ceiling := psi (band Ω) 0

theorem seqUpper (n : ℕ) : ht (O10Gain2.seq n) < ceiling := by
  have c := psiSpec (band Ω) (omega_pos 1)
  induction n with
  | zero => exact c.1
  | succ n ih =>
    let x := O10Gain2.seq n
    let v := addNode .z x
    have l : ω^ht v < ceiling := by
      apply pow c.2.2.e; unfold v; rw [nodeEq,ht,zero_add]; exact pow c.2.2.e ih
    obtain ⟨b,h,k,d⟩ := c.2.2.sub (bandNormal.strictMono (l.trans c.2.1)) (.new l) (max_lt l ih)
    exact (sendSafe v (k.trans c.2.1) ((le_max_left ..).trans_lt h) d x
      ((le_max_right ..).trans_lt h)).trans_lt k

theorem sandwich : (⨆ n, iterJump n) ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 ∧
    r KPRoot ≤ ceiling ∧ ceiling < Ω := by
  refine ⟨?_,O11Gain2.parent.2,?_,(psiSpec (band Ω) (omega_pos 1)).2.1⟩
  · rw [rootEq]; exact Ordinal.iSup_le fun n => (seqLower n).trans (Ordinal.le_iSup _ n)
  · rw [rootEq]; exact Ordinal.iSup_le fun n => (seqUpper n).le

/-- At every positive Φ index even the supremum of the proposed
finite iterates is too small. -/
theorem phiStrict (x y : S) (l : 0 < ht y) :
    (⨆ n : ℕ, (fun i => Hier jump i i)^[n] (ht x)) < ht (Φ x y) := by
  apply towerStrict (addNode .z y)
  rw [nodeEq,ht,zero_add]
  have h : (1:O)+1 < ω := by simpa only [Nat.cast_add,Nat.cast_one] using (natCast_lt_omega0 (1+1) : (((1+1):ℕ):O) < ω)
  exact h.trans_le (by simpa using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.mpr l))

theorem strictTest : (⨆ n, iterJump n) < ht (O10Gain2.seq 2) ∧
    ht (O10Gain2.seq 2) < r KPRoot := by
  let x := O10Gain2.seq 1
  have l : 0 < ht x := first.symm ▸ ep howardE
  have m : Monotone (fun i => Hier jump i i) := fun _ _ h =>
    (Hier_mono jumpMono _ h).trans (Hier_idx_mono jumpLt _ h)
  constructor
  · apply lt_of_le_of_lt _ (phiStrict x x l)
    exact Ordinal.iSup_le fun n => ((m.iterate n) l.le).trans (Ordinal.le_iSup _ n)
  rw [rootEq]; exact (O11Gain2.seqStrict (Nat.lt_succ_self 2)).trans_le (Ordinal.le_iSup _ 3)

#print axioms phiStrict
#print axioms strictTest
#print axioms htSmall
#print axioms sendCap
#print axioms sendSafe
#print axioms sendUpper
#print axioms phiUpper
#print axioms phiLower
#print axioms sendE
#print axioms phiE
#print axioms childEq
#print axioms seqLower
#print axioms second
#print axioms rootEq
#print axioms seqUpper
#print axioms sandwich
end LogicUnity.CrossRepo.O13Gain2
