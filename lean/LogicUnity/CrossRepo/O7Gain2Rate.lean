import LogicUnity.CrossRepo.O7Gain2Scale

/-! Single-exponential spending. One copy head needs a gap of a in
exponent, not a new multiplicatively principal double power. -/
namespace LogicUnity.CrossRepo.O7Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.Lanes.AstraA
private abbrev O := Ordinal.{0}
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_succ iter_limit)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.O6Gain2
open scoped Ordinal
variable {a b p q c : O} {F t u : Op} {S : Transformer}

noncomputable def pay (F t : Op) (c : O) (a : O) := F a + block t c a

theorem code (f : Code p F) (v : Scale p t) (h : c ≤ p) : Code p (pay F t c) :=
  f.add (v.trace h)

def Rate (p : O) (t : Op) (S : Transformer) : Prop :=
  ∀ ⦃q F g⦄, p ≤ q → Code q F → Pays q F g → Pays q (pay F t 0) (S g)

theorem Rate.up (d : Rate p t S) (l : p ≤ q) : Rate q t S :=
  by intro a F g h; exact d (l.trans h)

theorem gap (F : Op) (e : E a) (ca : c < a) (h : t a + a ≤ u a) :
    pay F t c a < pay F u 0 a := by
  apply (isNormal_add_right _).strictMono
  have le := (isNormal_opow one_lt_omega0).monotone h
  rw [opow_add,e] at le
  exact (block_lt _ _ (plus e (plus e ca (big e)) (big e))).trans_le (le.trans le_add_self)

theorem raiseRate (v : Scale p t) (_w : Scale p u) (d : Rate p t S)
    (h : ∀ {a}, E a → p < a → t a + a ≤ u a) : Rate p u S := by
  intro q F g pq f r a e qa H
  exact d pq f r e qa (down H ((code f (v.up pq) zero_le).low e qa)
    (gap F e (ep e) (h e (pq.trans_lt qa))).le)

theorem supRate {ι : Type*} [Small.{0} ι] {T : ι → Transformer} {U : Transformer}
    (v : Scale p t) (_w : Scale p u) (d : ∀ i, Rate p t (T i))
    (lt : ∀ {a}, E a → p < a → t a + a ≤ u a)
    (eq : ∀ g x, U g x = ⨆ i, T i g x) : Rate p u U := by
  intro q F g l f r a e qa H x xa
  rw [eq]
  obtain ⟨b,eb,qb,xb,ba,hb⟩ := reflect (code f (v.up l) zero_le) e qa H
    (gap F e (ep e) (lt e (l.trans_lt qa))) x xa
  exact lt_of_le_of_lt (Ordinal.iSup_le (fun i => (d i l f r eb qb hb x xb).le)) ba

theorem delta (v : Scale p t) : Rate p t Delta := by
  intro q F g pq f r a e qa H x xa
  apply hier_bound f r e qa _ (pow e xa) _ _ xa
  rw [add_assoc]
  exact down H ((f.low e qa).trans le_self_add) (add_le_add_right
    ((plus e (pow e xa) (big e)).le.trans ((v.low e (pq.trans_lt qa)).trans le_add_self)) _)

theorem iterate {g : Op} (f : Code p F) (r : Pays p F g) (v : Scale p t) (d : Rate p t S) :
    ∀ i : O, ∀ {q}, p ≤ q → ω*i+1 ≤ q → Pays q (pay F t (ω*i+1)) (it S i g) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro q l _ a e qa H
    rw [iter_zero]
    exact r e (l.trans_lt qa) (down H (f.low e (l.trans_lt qa)) le_self_add)
  | add_one i ih =>
    intro q l iq a e qa H
    have ll : ω*i+1 ≤ ω*(i+1)+1 := add_le_add (mul_le_mul_right le_self_add _) le_rfl
    have c := code (f.up l) (v.up l) (ll.trans iq)
    rw [iter_succ]
    refine d l c (ih l (ll.trans iq)) e qa (down H ((code c (v.up l) zero_le).low e qa) ?_)
    simp only [pay,block_eq,add_assoc,←mul_add]
    apply add_le_add_right
    apply mul_le_mul_right
    rw [mul_add,mul_one,add_assoc]
    apply add_le_add_right
    refine le_trans ?_ (le_self_add : (ω:O) ≤ ω + _)
    exact (show (1:O)+(1+(1+(0+(1+1)))) < ω from by
      convert natCast_lt_omega0 5 using 1; norm_num).le
  | limit i li ih =>
    intro q l iq a e qa H x xa
    have ci := (le_self_add.trans iq : ω*i ≤ q)
    obtain ⟨b,eb,qb,xb,ba,hb⟩ := reflect (code (f.up l) (v.up l) ci) e qa H
      ((isNormal_add_right _).strictMono (by
        rw [block_eq,block_eq]; exact (isNormal_mul_right (bpos _ _)).strictMono
          (lt_add_one _))) x xa
    rw [iter_limit _ _ li]
    refine lt_of_le_of_lt (Ordinal.iSup_le fun j => le_of_lt ?_) ba
    have h : ω*j.1+1 ≤ ω*i := by
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((isNormal_mul_right omega0_pos).strictMono j.2)
    exact ih j.1 j.2 l (h.trans ci) eb qb (down hb
      ((code (f.up l) (v.up l) (h.trans ci)).low eb qb) (add_le_add_right (block_mono _ _ h) _)) x xb

theorem copyRate (v : Scale p t) (_w : Scale p u) (d : Rate p t S)
    (lt : ∀ {a}, E a → p < a → t a + a ≤ u a) (h : c ≤ p) : Rate p u (cp S c) := by
  intro q F g pq f r a e qa H x xa
  let i := (ω:O) ^ (c+ω^x)
  have ia : i < a := pow e (plus e ((h.trans pq).trans_lt qa) (pow e xa))
  have ca := plus e (times e (omega_lt_of_epsilon e) ia) (big e)
  let m := max q (ω*i+1)
  have l : q ≤ m := le_max_left _ _
  have j : ω*i+1 ≤ m := le_max_right _ _
  exact iterate f r (v.up pq) (d.up pq) i l j e (max_lt qa ca) (down H
    ((code (f.up l) (v.up (pq.trans l)) j).low e (max_lt qa ca))
    (gap F e ca (lt e (pq.trans_lt qa))).le) x xa

#print axioms raiseRate
#print axioms supRate
#print axioms delta
#print axioms iterate
#print axioms copyRate
end LogicUnity.CrossRepo.O7Gain2
