import LogicUnity.CrossRepo.O6Gain2Trace

/-! Row costs for operators. A transformer of rank t spends two copies
of the double power of t. Iterating it for an old ordinal only changes
the coefficient, so one copy head costs one rank increment. -/
namespace LogicUnity.CrossRepo.O6Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_succ iter_limit)
open LogicUnity.CrossRepo.DeepStem
open scoped Ordinal
variable {a b p q c : O} {F G t u k : Op} {S : Transformer}

def Hit (a b : O) := Q 1 a b

theorem down (r : Hit a b) (l : a ≤ c) (h : c ≤ b) : Hit a c :=
  rowOne_between hQ le_rfl l h r

theorem Code.low (t : Code p F) (e : E a) (h : p < a) : a ≤ F a :=
  le_self_add.trans (t.large e h)

noncomputable def spend (F t : Op) (c : O) (a : O) := F a + block (expK t) c a

theorem Code.spend (f : Code p F) (v : Code p t) (h : c ≤ p) : Code p (O6Gain2.spend F t c) :=
  f.add (v.scale.trace h)

theorem bpos (k : Op) (a : O) : 0 < R k a := opow_pos _ omega0_pos

theorem block_eq (k : Op) (c a : O) : block k c a = R k a * (c+1+1) := by
  simp only [block,mul_add,mul_one]

theorem block_lt (k : Op) (a : O) (h : c+1+1 < b) : block k c a < R k a*b := by
  rw [block_eq]; exact (isNormal_mul_right (bpos k a)).strictMono h

theorem double_lt {x y : O} (h : x < y) : (ω:O) ^ ω ^ x < ω ^ ω ^ y :=
  (isNormal_opow one_lt_omega0).strictMono ((isNormal_opow one_lt_omega0).strictMono h)

theorem block_gap (v : Code p u) (e : E a) (pa : p < a) (ca : c < a)
    (h : t a < u a) : block (expK t) c a < R (expK u) a := by
  rw [block_eq]
  have r := v.scale.low e pa
  exact isPrincipal_mul_omega0_opow_opow _ (double_lt h)
    ((plus e (plus e ca (big e)) (big e)).trans_le r)

theorem spend_gap (F : Op) (v : Code p u) (e : E a) (pa : p < a) (ca : c < a)
    (h : t a < u a) : spend F t c a < spend F u 0 a :=
  (isNormal_add_right _).strictMono ((block_gap v e pa ca h).trans_le (le_add_self :
    R (expK u) a ≤ block (expK u) 0 a))

def Pays (p : O) (F g : Op) : Prop :=
  ∀ {a}, E a → p < a → Hit a (F a) → ∀ x, x < a → g x < a

def Rank (p : O) (t : Op) (S : Transformer) : Prop :=
  ∀ ⦃q F g⦄, p ≤ q → Code q F → Pays q F g → Pays q (spend F t 0) (S g)

theorem Pays.up {g : Op} (d : Pays p F g) (l : p ≤ q) : Pays q F g :=
  fun e h => d e (l.trans_lt h)

theorem Rank.up (d : Rank p t S) (l : p ≤ q) : Rank q t S :=
  by intro a F g h; exact d (l.trans h)

theorem rank_raise {T : Transformer} (v : Code p t) (w : Code p u) (d : Rank p t T)
    (h : ∀ {a}, E a → p < a → t a < u a) : Rank p u T := by
  intro q F g pq f r a e qa H
  have pa := pq.trans_lt qa
  exact d pq f r e qa (down H ((f.spend (v.up pq) zero_le).low e qa)
    (spend_gap F w e pa (ep e) (h e pa)).le)

/-- Take a supremum of transformers at a common, strictly lower rank. -/
theorem sup_bound {ι : Type*} [Small.{0} ι] {T : ι → Transformer} {g : Op}
    (f : Code q F) (r : Pays q F g) (v : Code p t) (w : Code q u)
    (d : ∀ i, Rank p t (T i)) (e : E a) (qa : q < a) (pa : p < a)
    (H : Hit a (spend F u 0 a)) (h : t a < u a) (x : O) (xa : x < a) :
    (⨆ i, T i g x) < a := by
  let m := max q p
  have l : q ≤ m := le_max_left _ _
  have j : p ≤ m := le_max_right _ _
  obtain ⟨b,eb,mb,xb,ba,hb⟩ := reflect ((f.up l).spend (v.up j) zero_le) e (max_lt qa pa)
    H (spend_gap F w e qa (ep e) h) x xa
  exact lt_of_le_of_lt (Ordinal.iSup_le (fun i => ((d i j (f.up l) (r.up l) eb mb hb x xb)).le)) ba

theorem hier_bound {g : Op} (f : Code p F) (r : Pays p F g) (e : E a) (pa : p < a) :
    ∀ i : O, i < a → Hit a (F a+i+1) → ∀ x, x < a → Hier g i x < a := by
  intro i
  induction i using Ordinal.limitRecOn generalizing a with
  | zero =>
    intro _ H
    rw [add_zero] at H
    rw [Hier_zero]
    exact r e pa (down H (f.low e pa) le_self_add)
  | add_one i ih =>
    intro ia H x xa
    obtain ⟨b,eb,mb,xb,ba,hb⟩ := reflect ((f.up (le_max_left p (i+1))).add (trConst (le_max_right p (i+1))))
      e (max_lt pa ia) H (lt_add_one _) x xa
    rw [Hier_add_one]
    have sub (y : O) (yb : y < b) : Hier g i y < b := by
      rw [←add_assoc] at hb
      exact ih eb ((le_max_left _ _).trans_lt mb) ((lt_add_one i).trans ((le_max_right _ _).trans_lt mb)) hb y yb
    refine lt_of_le_of_lt (Ordinal.iSup_le fun n => le_of_lt ?_) ba
    induction n with
    | zero => exact xb
    | succ n hn => rw [Function.iterate_succ_apply']; exact sub _ hn
  | limit i li ih =>
    intro ia H x xa
    rw [Hier_limit _ li]
    obtain ⟨b,eb,mb,xb,ba,hb⟩ := reflect ((f.up (le_max_left p i)).add (trConst (le_max_right p i)))
      e (max_lt pa ia) H (lt_add_one _) x xa
    refine lt_of_le_of_lt (Ordinal.iSup_le fun j => le_of_lt ?_) ba
    have pb := (le_max_left _ _).trans_lt mb
    have jb := j.2.trans ((le_max_right _ _).trans_lt mb)
    apply ih j.1 j.2 eb pb jb _ x xb
    rw [add_assoc]
    exact down hb ((f.low eb pb).trans le_self_add) (add_le_add_right (li.add_one_lt j.2).le _)

theorem delta_rank (v : Code p t) : Rank p t Delta := by
  intro q F g pq f r a e qa H x xa
  apply hier_bound f r e qa _ (pow e xa) _ _ xa
  rw [add_assoc]
  exact down H ((f.low e qa).trans le_self_add) (add_le_add_right
    ((plus e (pow e xa) (big e)).le.trans ((v.scale.low e (pq.trans_lt qa)).trans le_add_self)) _)

theorem block_mono (k : Op) (a : O) (l : c ≤ b) : block k c a ≤ block k b a :=
  add_le_add (add_le_add (mul_le_mul_right l _) le_rfl) le_rfl

theorem iter_bound {g : Op} (f : Code p F) (r : Pays p F g) (v : Code p t) (d : Rank p t S) :
    ∀ i : O, ∀ {q}, p ≤ q → ω*i+1 ≤ q → Pays q (spend F t (ω*i+1)) (it S i g) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro q l _ a e qa H
    rw [iter_zero]
    exact r e (l.trans_lt qa) (down H (f.low e (l.trans_lt qa)) le_self_add)
  | add_one i ih =>
    intro q l iq a e qa H
    have ll : ω*i+1 ≤ ω*(i+1)+1 := add_le_add (mul_le_mul_right le_self_add _) le_rfl
    have c := (f.up l).spend (v.up l) (ll.trans iq)
    rw [iter_succ]
    refine d l c (ih l (ll.trans iq)) e qa (down H ((c.spend (v.up l) zero_le).low e qa) ?_)
    simp only [spend,block_eq,add_assoc,←mul_add]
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
    obtain ⟨b,eb,qb,xb,ba,hb⟩ := reflect ((f.up l).spend (v.up l) ci) e qa H
      ((isNormal_add_right _).strictMono (by
        rw [block_eq,block_eq]; exact (isNormal_mul_right (bpos _ _)).strictMono
          (lt_add_one _))) x xa
    rw [iter_limit _ _ li]
    refine lt_of_le_of_lt (Ordinal.iSup_le fun j => le_of_lt ?_) ba
    have h : ω*j.1+1 ≤ ω*i := by
      rw [←Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((isNormal_mul_right omega0_pos).strictMono j.2)
    exact ih j.1 j.2 l (h.trans ci) eb qb (down hb
      (((f.up l).spend (v.up l) (h.trans ci)).low eb qb) (add_le_add_right (block_mono _ _ h) _)) x xb

theorem cp_rank (v : Code p t) (w : Code p u) (d : Rank p t S)
    (lt : ∀ {a}, E a → p < a → t a < u a) (h : c ≤ p) : Rank p u (cp S c) := by
  intro q F g pq f r a e qa H x xa
  let i := (ω:O) ^ (c+ω^x)
  have ia : i < a := pow e (plus e ((h.trans pq).trans_lt qa) (pow e xa))
  have ca := plus e (times e (omega_lt_of_epsilon e) ia) (big e)
  let m := max q (ω*i+1)
  have l : q ≤ m := le_max_left _ _
  have j : ω*i+1 ≤ m := le_max_right _ _
  exact iter_bound f r (v.up pq) (d.up pq) i l j e (max_lt qa ca) (down H
    (((f.up l).spend (v.up (pq.trans l)) j).low e (max_lt qa ca))
    (spend_gap F w e (pq.trans_lt qa) ca (lt e (pq.trans_lt qa))).le) x xa

#print axioms hier_bound
#print axioms delta_rank
#print axioms iter_bound
#print axioms cp_rank
#print axioms sup_bound
end LogicUnity.CrossRepo.O6Gain2
