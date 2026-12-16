import LogicUnity.CrossRepo.O8Gain2Live

/-! Diagonalize the live depth bound, including the point-dependent
frozen value in a plain head and the reevaluated value in its extra branch. -/
namespace LogicUnity.CrossRepo.O8Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep pv hd)
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O7Gain2
open LogicUnity.CrossRepo.Gain2CalibNest (H H_zero H_succ)
open scoped Ordinal
variable {a p q c : O} {t F V A B g : Op} {S : Transformer} {j : ℕ} {M : Map}

private theorem point {D : O → Map} (u : ∀ i, Live p j (width i) (D i))
    (pq : p ≤ q) (v : Scale q t) (r : Rate q t S)
    (f : ∀ {a}, E a → q < a → d j a ≤ t a) (k : Pays q (block t 0) V)
    {b : O} (qb : q ≤ b) (w : Code b F) (s : Pays b F g) (e : E a) (ba : b < a)
    (h : Hit a (pay F (fun y => t y + block (key (j+1)) 0 y) 0 a))
    {x i : O} (xa : x < a) (ia : i < a) : D i S V g x < a := by
  let m := max b (width i)
  have l : b ≤ m := le_max_left _ _
  have qm := qb.trans l
  have im : width i ≤ m := le_max_right _ _
  have wi := width_small e ia
  have ma := max_lt ba wi
  have lt : t a + block (key j) (width i) a + a ≤ t a + block (key (j+1)) 0 a := by
    refine le_trans ?_ (add_le_add_right le_add_self _)
    rw [block_eq,key_step e j]
    exact room e j _ (plus e (plus e wi (big e)) (big e))
  exact u i (pq.trans qm) im (v.up qm) (r.up qm) (fun e h => f e (qm.trans_lt h)) (k.up qm)
    le_rfl (w.up l) (s.up l) e ma (down h ((code (w.up l) (append (v.up qm) j im) zero_le).low e ma)
      (gap F e (ep e) lt).le) x xa

private theorem dm (e : E a) : Monotone (fun i => d i a) := by
  intro i j ij
  simp only [d,block,mul_zero,zero_add]
  exact add_le_add le_rfl (add_le_add (keyMono e ij) (keyMono e ij))

private theorem head (u : Pays p (cost j) A) {L : Map}
    (l : L = (fun _ _ _ _ => 0) ∨ ∃ B M, L = pv B M ∧ Pays p (cost j) B ∧ Live p j 0 M) :
    Live p (j+1) 0 (hd A L) := by
  intro q t S V pq _ v r f k b F g qb w s a e ba h x xa
  have qa := qb.trans_lt ba
  have f' : ∀ {y}, E y → q < y → d j y ≤ t y := fun ey hy =>
    (dm ey (Nat.le_succ j)).trans (f ey hy)
  have ll : block t 0 a ≤ block (fun b => t b + block (key (j+1)) 0 b) 0 a :=
    bm (t := t) (u := fun b => t b + block (key (j+1)) 0 b) le_self_add
  have ht := down h ((credit v).low e qa) (ll.trans le_add_self)
  have hc := down ht ((credit (ds (p := q) j)).low e qa) (bm (f' e qa))
  refine max_lt ?_ ?_
  · let m := max b x
    have z : b ≤ m := le_max_left _ _
    have qm := qb.trans z
    exact point (D := fun i S W => deepStem i S (W 0)) (liveDeep p j) (pq.trans qm)
      (v.up qm) (r.up qm) (fun e h => f' e (qm.trans_lt h))
      (V := fun _ => V x) (fun e h h' _ _ => k e (qm.trans_lt h) h' x ((le_max_right b x).trans_lt h))
      le_rfl (w.up z) (s.up z) e (max_lt ba xa) h xa (u e (pq.trans_lt qa) hc x xa)
  · rcases l with rfl|⟨B,M,rfl,y,z⟩
    · exact ep e
    · exact point (D := fun i => pdeep i M) (livePoint z) pq v r f' k qb w s e ba h xa
        (y e (pq.trans_lt qa) hc x xa)

theorem plain (u : Pays p (cost j) A) : Live p (j+1) 0 (hd A (fun _ _ _ _ => 0)) :=
  head u (.inl rfl)

theorem branch (u : Pays p (cost j) A) (y : Pays p (cost j) B) (l : Live p j 0 M) :
    Live p (j+1) 0 (hd A (pv B M)) := head u (.inr ⟨B,M,rfl,y,l⟩)

theorem liveH (n j : ℕ) (l : n < j) : Live p j 0 (H n) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rw [H_zero]; exact plain (fun e _ _ _ h => pow e h)
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [H_succ]
      exact branch (fun e _ _ _ h => sp_small e h _) (fun e _ _ _ h => pow e h) (ih _ (by omega))

private theorem jump_d (e : E a) (j : ℕ) : d j a + block (key j) 0 a + a ≤ d (j+1) a := by
  have h := block_lt (key j) a (plus e (plus e (ep e) (big e)) (big e))
  rw [←key_step e j] at h
  have b := ((key_scale j).low e (ep e)).trans_lt (le_add_self.trans_lt h)
  have pr : IsPrincipal (·+·) (R (key (j+1)) a) := isPrincipal_add_omega0_opow _
  exact (pr (pr (pr b h) h) b).le.trans (le_add_self.trans le_add_self)

theorem nextRate (r : Rate p (d j) S) : Rate p (d (j+1)) S :=
  raiseRate (ds _) (ds _) r (fun e _ => (add_le_add le_self_add le_rfl).trans (jump_d e j))

theorem applyLive (u : Live p j 0 M) (r : Rate p (d j) S) (k : Pays p (cost j) V) :
    Rate p (d (j+1)) (M S V) :=
  raiseRate (append (ds j) j zero_le) (ds _) (u le_rfl zero_le (ds j) r (fun _ _ => le_rfl) k)
    (fun e _ => jump_d e j)

theorem cheaper (e : E a) (h : Hit a (cost (j+1) a)) : Hit a (cost j a) :=
  down h ((credit (ds (p := 0) j)).low e (ep e)) (bm (dm e (Nat.le_succ j)))

theorem nextPay (s : Pays p (cost j) g) : Pays p (cost (j+1)) g :=
  fun e l h => s e l (cheaper e h)

theorem funds (e : E a) (l : c < a) (j : ℕ) : pay (cost j) (d j) c a ≤ cost (j+1) a := by
  have b : d j a + a ≤ d (j+1) a := (add_le_add le_self_add le_rfl).trans (jump_d e j)
  have z := (isNormal_opow one_lt_omega0).monotone b
  rw [opow_add,e] at z
  have m {y : O} (hy : y < a) : block (d j) y a ≤ R (d (j+1)) a :=
    (block_lt _ _ (plus e (plus e hy (big e)) (big e))).le.trans z
  unfold pay cost
  refine (add_le_add (m (ep e)) (m l)).trans ?_
  simp only [block,mul_zero,zero_add,le_refl]

theorem run (r : Rate p (d j) S) (s : Pays p (cost j) g) (k : Pays p (cost j) V) :
    Pays p (cost (j+1)) (fun x => LogicUnity.Lanes.AstraA2.Operators.it S (ω^(V x)) g x) := by
  intro a e pa h x xa
  let i := (ω:O)^(V x)
  have ia := pow e (k e pa (cheaper e h) x xa)
  have ca := plus e (times e (omega_lt_of_epsilon e) ia) (big e)
  let m := max p (ω*i+1)
  have l : p ≤ m := le_max_left _ _
  have im : ω*i+1 ≤ m := le_max_right _ _
  have w : Code p (cost j) := credit (ds j)
  exact O7Gain2.iterate w s (ds _) r i l im e (max_lt pa ca)
    (down h ((code (w.up l) (ds _) im).low e (max_lt pa ca)) (funds e ca j)) x xa

#print axioms plain
#print axioms branch
#print axioms liveH
#print axioms nextRate
#print axioms applyLive
#print axioms cheaper
#print axioms nextPay
#print axioms funds
#print axioms run
end LogicUnity.CrossRepo.O8Gain2
