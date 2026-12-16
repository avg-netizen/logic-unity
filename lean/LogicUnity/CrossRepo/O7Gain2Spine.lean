import LogicUnity.CrossRepo.O7Gain2Rate

/-! Carry the single-exponential rate through both depth recursions. -/
namespace LogicUnity.CrossRepo.O7Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA (Delta)
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep pdeep_zero pdeep_succ pdeep_limit)
open LogicUnity.CrossRepo.Gain2CalibNest (H H_zero H_succ Z)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop)
open LogicUnity.CrossRepo.O6Gain2
open scoped Ordinal
variable {a b p q c : O} {F t u : Op} {S : Transformer} {j : ℕ} {D : Device}

def Adds (j : ℕ) (c : O) (D : Device) := ∀ ⦃p : O⦄ ⦃t : Op⦄ ⦃S : Transformer⦄,
    c ≤ p → Scale p t → Rate p t S → Rate p (fun a => t a + block (key j) c a) (D S)

theorem room (e : E a) (j : ℕ) (x : O) (h : c < b) :
    x + R (key j) a*c + a ≤ x + R (key j) a*b := by
  rw [add_assoc]
  have le := Order.succ_le_of_lt h
  rw [Order.succ_eq_add_one] at le
  have m := mul_le_mul_right le (R (key j) a)
  rw [mul_add,mul_one] at m
  exact add_le_add_right ((add_le_add le_rfl ((key_scale j).low e (ep e))).trans m) _

theorem room' (e : E a) (j : ℕ) (x : O) (h : c < b) :
    x + block (key j) c a + a ≤ x + block (key j) b a := by
  rw [block_eq,block_eq]
  apply room e
  simp only [←Order.succ_eq_add_one]
  exact Order.succ_lt_succ (Order.succ_lt_succ h)

theorem Adds.more (d : Adds j c D) (h : c < b) : Adds j b D := by
  intro p t S bp v r
  exact raiseRate (append v j (h.le.trans bp)) (append v j bp) (d (h.le.trans bp) v r)
    (fun e _ => room' e j _ h)

theorem Adds.chain (i : O) (d : Adds j (width i) D)
    (v : Scale p t) (r : Rate p t S) (wp : ω^(i+1+1) ≤ p) (n : ℕ) :
    Rate p (fun a => t a + block (key j) (ω^(i+1+1)) a) (D^[n] S) := by
  have l : width i ≤ p := by
    unfold width
    rw [←Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))).trans wp
  have chain (m : ℕ) : Scale p (fun a => t a + block (key j) (width i) a * (m:O)) ∧
      Rate p (fun a => t a + block (key j) (width i) a * (m:O)) (D^[m] S) := by
    induction m with
    | zero => simpa using And.intro v r
    | succ m ih =>
      simp only [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
      exact ⟨append ih.1 j l,d l ih.1 ih.2⟩
  refine raiseRate (chain n).1 (append v j wp) (chain n).2 (fun {a} e _ => ?_)
  rw [block_eq,mul_assoc,block_eq]
  exact room e j _ ((coeff_lt i n).trans_le (le_self_add.trans le_self_add))

theorem depthRate (D : O → Device) (zero : Adds j 0 (D 0))
    (step : ∀ i S g x, D (i+1) S g x = ⨆ n : ℕ, (D i)^[n+1] S g x)
    (lim : ∀ i, IsSuccLimit i → ∀ S g x, D i S g x = ⨆ l : Set.Iio i, D l.1 S g x)
    (i : O) : Adds j (width i) (D i) := by
  induction i using Ordinal.limitRecOn with
  | zero => exact zero.more (zero_lt_one.trans_le le_add_self)
  | add_one i ih =>
    intro p t S wp v r
    have cp : ω^(i+1+1) ≤ p := le_self_add.trans wp
    exact supRate (T := fun n : ℕ => (D i)^[n+1] S) (append v j cp) (append v j wp)
      (fun n => ih.chain i v r cp (n+1)) (fun e _ => room' e j _ (lt_add_one _)) (step i S)
  | limit i li ih =>
    intro p t S wp v r
    have cp : ω^(i+1) ≤ p := le_self_add.trans wp
    refine supRate (T := fun l : Set.Iio i => D l.1 S) (append v j cp) (append v j wp)
      (fun l => ?_) (fun e _ => room' e j _ (lt_add_one _)) (lim i li S)
    have h : width l.1 ≤ (ω:O)^i := by
      unfold width
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (li.add_one_lt l.2))
    exact ((ih l.1 l.2).more (h.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_add_one _)))) cp v r

theorem deepRate (i : O) : Adds 0 (width i) (fun S => deepStem i S 0) := by
  apply depthRate (fun i S => deepStem i S 0) _ _ _ i
  · intro p t S h v r
    simp only [deepStem_zero]
    exact copyRate v (append v 0 h) r (fun e _ => add_le_add_right
      (((key_scale 0).low e (ep e)).trans le_add_self) _) h
  · intro i S g x
    rw [deepStem_succ]
    rfl
  · intro i li S g x
    exact deepStem_limit li _ _ _ _

theorem pointRate {M : Map} (h : Adds j 0 (fun S => M S (fun _ => 0)))
    (i : O) : Adds j (width i) (fun S => pdeep i M S (fun _ => 0)) := by
  apply depthRate (fun i S => pdeep i M S (fun _ => 0)) _ _ _ i
  · rw [pdeep_zero]; exact h
  · intro i S g x
    rw [pdeep_succ]
    rfl
  · intro i li S g x
    exact pdeep_limit li _ _ _ _ _

theorem atPoint {T : O → Device} (d : ∀ i, Adds j (width i) (T i)) (v : Scale p t) (r : Rate p t S)
    (bound : ∀ {a}, E a → p < a → t a + R (key (j+1)) a ≤ u a)
    {g : Op} (pq : p ≤ q) (f : Code q F) (s : Pays q F g)
    (e : E a) (qa : q < a) (h : Hit a (pay F u 0 a)) {x i : O} (xa : x < a) (ia : i < a) :
    T i S g x < a := by
  let m := max q (width i)
  have qm : q ≤ m := le_max_left _ _
  have pm := pq.trans qm
  have im : width i ≤ m := le_max_right _ _
  have wi := width_small e ia
  have ma := max_lt qa wi
  have lt : t a + block (key j) (width i) a + a ≤ u a := by
    refine le_trans ?_ (bound e (pq.trans_lt qa))
    rw [block_eq,key_step e j]
    exact room e j _ (plus e (plus e wi (big e)) (big e))
  exact d i im (v.up pm) (r.up pm) le_rfl (f.up qm) (s.up qm) e ma (down h
    ((code (f.up qm) (append (v.up pm) j im) zero_le).low e ma)
    (gap F e (ep e) lt).le) x xa

theorem keyMono (e : E a) : Monotone (fun j => R (key j) a) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [key_step e]
  simpa using mul_le_mul_right (big e).le (R (key j) a)

theorem headRate (j : ℕ) : Adds (j+1) 0 (fun S => H j S (fun _ => 0)) := by
  induction j with
  | zero =>
    rw [H_zero]
    intro p t S _ v r q F g pq f s a e qa h x xa
    exact max_lt (atPoint (T := fun i S => deepStem i S 0) deepRate v r
      (fun _ _ => add_le_add_right le_add_self _) pq f s e qa h xa (pow e xa)) (ep e)
  | succ j ih =>
    rw [H_succ]
    intro p t S _ v r q F g pq f s a e qa h x xa
    refine max_lt (atPoint (T := fun i S => deepStem i S 0) deepRate v r
      (fun e _ => add_le_add_right ((keyMono e (show 1 ≤ j+1+1 by omega)).trans le_add_self) _)
      pq f s e qa h xa (sp_small e xa (j+1))) ?_
    exact atPoint (T := fun i S => pdeep i (H j) S (fun _ => 0)) (pointRate (M := H j) ih) v r
      (fun _ _ => add_le_add_right le_add_self _) pq f s e qa h xa (pow e xa)

noncomputable def price (K : ℕ) : Op := pay (fee 0) (fun a => a + block (key (K+2)) 0 a) 0

theorem price_code (K : ℕ) : Code 0 (price K) := code (fee_code 0) (append (seed 0) _ zero_le) zero_le

theorem price_Z (K : ℕ) : Pays 0 (price K) (Z K kfop) :=
  headRate (K+1) zero_le (seed 0) (delta (seed 0)) le_rfl (fee_code 0) kf_cost

#print axioms Adds.chain
#print axioms depthRate
#print axioms deepRate
#print axioms pointRate
#print axioms atPoint
#print axioms headRate
#print axioms price_code
#print axioms price_Z
end LogicUnity.CrossRepo.O7Gain2
