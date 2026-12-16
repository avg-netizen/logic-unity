import LogicUnity.CrossRepo.O7Gain2BeyondTower2

/-! Carry a live body through the first member of every successor chain.
The remaining members reset the body, but use the increased stem rate. -/
namespace LogicUnity.CrossRepo.O8Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep pv hd pdeep_zero pdeep_succ pdeep_limit)
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O7Gain2
open scoped Ordinal
variable {a p q c : O} {t F V : Op} {S : Transformer} {j : ℕ} {M : Map}

noncomputable def d (j : ℕ) : Op := fun a => a + block (key j) 0 a
noncomputable def cost (j : ℕ) := block (d j) 0

theorem ds (j : ℕ) : Scale p (d j) := append (seed p) j zero_le

theorem credit (v : Scale p t) : Code p (block t 0) := by
  refine ⟨v.trace zero_le, fun e h => ?_⟩
  simp only [block,mul_zero,zero_add]
  exact add_le_add (v.low e h) (v.low e h)

theorem bm {u : Op} (l : t a ≤ u a) : block t 0 a ≤ block u 0 a := by
  simp only [block,mul_zero,zero_add]
  have h := (isNormal_opow one_lt_omega0).monotone l
  exact add_le_add h h

/-- `p` bounds the external environment. `j` pays for embedded point
expressions. The continuation V need only be closed at the input rate. -/
def Live (p : O) (j : ℕ) (c : O) (M : Map) : Prop :=
  ∀ ⦃q t S V⦄, p ≤ q → c ≤ q → Scale q t → Rate q t S →
    (∀ {a}, E a → q < a → d j a ≤ t a) → Pays q (block t 0) V →
    Rate q (fun a => t a + block (key j) c a) (M S V)

private theorem more {b : O} (u : Live p j c M) (l : c < b) : Live p j b M := by
  intro q t S V pq bq v r f k
  exact raiseRate (append v j (l.le.trans bq)) (append v j bq)
    (u pq (l.le.trans bq) v r f k) (fun e _ => room' e j _ l)

private theorem chainLive (i : O) (u : Live p j (width i) M) (pq : p ≤ q)
    (v : Scale q t) (r : Rate q t S) (f : ∀ {a}, E a → q < a → d j a ≤ t a)
    (k : Pays q (block t 0) V) (wp : ω^(i+1+1) ≤ q) (n : ℕ) :
    Rate q (fun a => t a + block (key j) (ω^(i+1+1)) a)
      ((fun X => M X (fun _ => 0))^[n] (M S V)) := by
  have l : width i ≤ q := by
    unfold width
    rw [←Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _))).trans wp
  let D := fun X => M X (fun _ => 0)
  let w := block (key j) (width i)
  have it (m : ℕ) : Scale q (fun a => t a + w a * ((m+1:ℕ):O)) ∧
      Rate q (fun a => t a + w a * ((m+1:ℕ):O)) (D^[m] (M S V)) := by
    induction m with
    | zero => simpa [w] using And.intro (append v j l) (u pq l v r f k)
    | succ m ih =>
      simp only [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
      simp only [Nat.cast_succ,mul_add,mul_one,←add_assoc] at ih
      exact ⟨append ih.1 j l,u pq l ih.1 ih.2 (fun e h => (f e h).trans (le_self_add.trans le_self_add))
        (fun e _ _ _ _ => ep e)⟩
  refine raiseRate (it n).1 (append v j wp) (it n).2 (fun {a} e _ => ?_)
  unfold w
  rw [block_eq,mul_assoc,block_eq]
  exact room e j _ ((coeff_lt i (n+1)).trans_le (le_self_add.trans le_self_add))

theorem liveDepth (D : O → Map) (z : Live p j 0 (D 0))
    (s : ∀ i S V g x, D (i+1) S V g x = ⨆ n : ℕ,
      ((fun X => D i X (fun _ => 0))^[n] (D i S V)) g x)
    (l : ∀ i, IsSuccLimit i → ∀ S V g x, D i S V g x = ⨆ b : Set.Iio i, D b.1 S V g x)
    (i : O) : Live p j (width i) (D i) := by
  induction i using Ordinal.limitRecOn with
  | zero => exact more z (zero_lt_one.trans_le le_add_self)
  | add_one i ih =>
    intro q t S V pq w v r f k
    have cp : ω^(i+1+1) ≤ q := le_self_add.trans w
    exact supRate (T := fun n : ℕ => (fun X => D i X (fun _ => 0))^[n] (D i S V))
      (append v j cp) (append v j w) (chainLive i ih pq v r f k cp)
      (fun e _ => room' e j _ (lt_add_one _)) (s i S V)
  | limit i li ih =>
    intro q t S V pq w v r f k
    have cp : ω^(i+1) ≤ q := le_self_add.trans w
    refine supRate (T := fun b : Set.Iio i => D b.1 S V) (append v j cp) (append v j w)
      (fun b => ?_) (fun e _ => room' e j _ (lt_add_one _)) (l i li S V)
    have h : width b.1 ≤ (ω:O)^i := by
      unfold width
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono (li.add_one_lt b.2))
    exact more (ih b.1 b.2) (h.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_add_one _))) pq cp v r f k

theorem livePoint (u : Live p j 0 M) (i : O) : Live p j (width i) (pdeep i M) := by
  apply liveDepth (fun i => pdeep i M) _ _ _ i
  · rw [pdeep_zero]; exact u
  · exact fun i => pdeep_succ i M
  · exact fun _ h => pdeep_limit h M

theorem liveDeep (p : O) (j : ℕ) (i : O) :
    Live p j (width i) (fun S V => deepStem i S (V 0)) := by
  apply liveDepth (fun i S V => deepStem i S (V 0)) _ _ _ i
  · intro q t S V _ w v r _ k b F g qb f s a e ba h x xa
    have qa := qb.trans_lt ba
    have ll : block t 0 a ≤ block (fun b => t b + block (key j) 0 b) 0 a :=
      bm (t := t) (u := fun b => t b + block (key j) 0 b) le_self_add
    have va := k e qa (down h ((credit v).low e qa) (ll.trans le_add_self)) 0 (ep e)
    let m := max b (V 0)
    have l : b ≤ m := le_max_left _ _
    simp only [deepStem_zero]
    exact copyRate (v.up (qb.trans l)) ((append v j w).up (qb.trans l)) (r.up (qb.trans l))
      (fun e _ => add_le_add_right (((key_scale j).low e (ep e)).trans le_add_self) _)
      (le_max_right b (V 0)) le_rfl (f.up l) (s.up l) e (max_lt ba va) h x xa
  · exact fun i S V => deepStem_succ i S (V 0)
  · exact fun _ h S V => deepStem_limit h S (V 0)

#print axioms ds
#print axioms credit
#print axioms bm
#print axioms liveDepth
#print axioms livePoint
#print axioms liveDeep
end LogicUnity.CrossRepo.O8Gain2
