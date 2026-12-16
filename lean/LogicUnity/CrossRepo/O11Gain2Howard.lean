import LogicUnity.CrossRepo.O11Gain2Iteration

/-! Even the first diagonal sees arbitrarily many self-requests. Extract
one more copy iteration to turn each closure test into an actual witness. -/
namespace LogicUnity.CrossRepo.O11Gain2
open Ordinal Order Proofs.N61 O6Gain2 O10Gain2
open scoped Ordinal
open Gain2KPrimeProduct (r)
open Gain2KPrimePath (KPRoot)
open O7Gain2 (tower_lt_howard liftBill liftBill_sup)
open DeepRequests (Roots)
open Gain2PtOmegaValue (evq)

theorem nodeBound (x y : S) : ht x + ω ^ ht y ≤ ht (addNode x y) := by
  induction y generalizing x with
  | z => simp [addNode,ht]
  | s y ih =>
    let f := fun u => addNode u y
    have aux (k : ℕ) : ht x + ω ^ ht y * (k:O) ≤ ht (f^[k] x) := by
      induction k with
      | zero => simp
      | succ k h =>
        rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
        exact (add_le_add h le_rfl).trans (ih _)
    rw [ht,opow_add_one,addNode,ht]
    apply le_of_not_gt; intro l
    obtain ⟨j,h⟩ := dyCof ((isNormal_add_right (ht x)).comp (isNormal_mul_right
      (opow_pos (ht y) omega0_pos))) l
    exact h.not_ge ((aux _).trans (Ordinal.le_iSup (fun n => ht (dy f x n)) j))
  | lim v ih =>
    rw [ht,addNode,ht,Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small,
      Order.IsNormal.map_iSup (isNormal_add_right _) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun n => (ih n x).trans (Ordinal.le_iSup _ n)

theorem baseRank : Ground 0 id (one base) := by
  constructor
  · rintro _ rfl x _; exact (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le (nodeBound x x)
  intro a ha c
  have e : E a := by
    refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y,hy,m⟩ := pre (isNormal_opow one_lt_omega0) ha h
    obtain ⟨_,rfl,x,hx,l⟩ := c y hy
    have k := (m (ht x+1) ((lt_add_one _).trans_le (add_le_add hx le_rfl)))
    have xa := (le_self_add.trans (nodeBound x x)).trans_lt l
    obtain ⟨_,rfl,u,hu,v⟩ := c (ht x) xa
    have xu : ht x < ht (base u) := hu.trans_lt ((lt_add_of_pos_right _
      (opow_pos _ omega0_pos)).trans_le (nodeBound u u))
    obtain ⟨_,rfl,w,hw,b⟩ := c _ v
    exact k.not_ge (((isNormal_opow one_lt_omega0).monotone (by
      rw [←succ_eq_add_one]; exact succ_le_of_lt (xu.trans_le hw))).trans
      (le_add_self.trans ((nodeBound w w).trans b.le)))
  exact ⟨e,down ((rowOne_double_iff hQ ha).mpr e) le_rfl le_self_add⟩

private theorem bodyLow (b : B) (y : S) (g : F) (x : S) (n : ℕ) :
    ht (dy b g n x) ≤ ht (body b y g x) := by
  induction y with
  | z => rw [body,ht]; exact Ordinal.le_iSup _ n
  | s y ih => rw [body,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
  | lim v ih => rw [body,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)

theorem copyLow (b : B) (v : D) (g : F) (x : S) (n : ℕ) :
    ht (dy b g n x) ≤ ht (copy b v g x) := by
  induction v with
  | z => rw [copy]; exact bodyLow ..
  | s y ih => rw [copy,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
  | lim v ih => rw [copy,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)
  | ask v ih => rw [copy]; exact ih x

private theorem cover (g : F) (x : S) : ht (forest g .z x) ≤ ht (delta g x) := by
  have h (y : S) : ht (forest g .z x) ≤ ht (forest g y x) := by
    induction y with
    | z => exact le_rfl
    | s y ih => rw [forest.eq_2,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
    | lim v ih => rw [forest.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)
  exact h x

theorem encloses (v : D) (g : F) (x : S) : ht (g x) ≤ ht (copy delta v g x) := by
  have h : ht (g x) ≤ ht (forest g .z x) := by rw [forest,ht]; exact Ordinal.le_iSup _ 0
  exact h.trans ((cover g x).trans (copyLow delta v g x 0))

theorem kRank : Ground 0 id (one K) := by
  apply ground.project (anchor 0) baseRank
  rintro x _ _ rfl; exact ⟨_,rfl,encloses ..⟩

theorem seqStrict : StrictMono (fun n => ht (O10Gain2.seq n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (kRank.1 (g := K) rfl (x := O10Gain2.seq n) zero_le).trans_le (encloses ..)

noncomputable def price : ℕ → Cost
  | 0 => id
  | n+1 => bump (price n) (price n)

def pulse (n : ℕ) := (fun u => send u .z)^[n] D.z

theorem pulseRank (n : ℕ) : Form 0 (price n) ∧ ∀ k, (dialogues k).R 0 (price n) (one (pulse n)) := by
  induction n with
  | zero => exact ⟨anchor _,origin⟩
  | succ n ih =>
    refine ⟨ih.1.push ih.1,fun k => ?_⟩
    have d : Lift (dialogues k) request 0 (price n) (one (pulse n)) := ih.2 (k+1)
    apply (dialogues k).project (ih.1.push ih.1) (d le_rfl ih.1 (ih.2 k))
    rintro x _ _ rfl
    unfold pulse
    rw [branch,Function.iterate_succ_apply',send]
    exact ⟨_,⟨_,rfl,_,rfl,rfl⟩,.ask (.same _)⟩

theorem pulseCost (n : ℕ) :
    Ground 0 (bump id (bump id (price n))) (one (copy delta (pulse n) K)) := by
  have d : Lift bodies copy 0 (price n) (one (pulse n)) := (pulseRank n).2 0
  have b : Lift ground (fun g (c : B) => c g) 0 (bump id (price n)) _ :=
    d le_rfl (anchor 0) deltaRank
  apply ground.project ((anchor 0).push ((anchor 0).push (pulseRank n).1))
    (b le_rfl (anchor 0) kRank)
  rintro x _ _ rfl; exact ⟨_,⟨_,rfl,_,⟨_,rfl,_,rfl,rfl⟩,rfl⟩,le_rfl⟩

private theorem askLow (x : S) (u v : D) : Branch x (.s u) (request u v) := by
  induction v with
  | z =>
    rw [request]; apply Branch.ask
    have l (y : S) : Branch x (.s u) (hang u y) := by
      induction y with
      | z => rw [hang]; exact .same _
      | s y ih => rw [hang]; exact .lim (n := 0) ih
      | lim v ih => rw [hang]; exact .lim (n := 0) (ih 0)
    exact l x
  | s v ih => rw [request]; exact .lim (n := 0) ih
  | lim v ih => rw [request]; exact .lim (n := 0) (ih 0)
  | ask v ih => rw [request]; exact .ask (ih x)

theorem pulseBound (n j : ℕ) (l : 2^j = n+1) :
    ht (forest (copy delta (pulse n) K) .z .z) ≤ ht (O10Gain2.seq 1) := by
  have h : Branch .z (.s (pulse n)) (head .z) := by
    rw [head,addNode,send]; apply Branch.lim (n := j)
    rw [dy,l,Function.iterate_succ_apply',send]; exact .ask (askLow ..)
  have u : ht (copy delta (.s (pulse n)) K .z) ≤ ht (O10Gain2.seq 1) := by
    change ht _ ≤ ht (copy delta (head .z) K .z)
    generalize head .z = v at *
    induction h with
    | same => exact le_rfl
    | @lim f m _ ih => rw [copy.eq_3,ht]; exact ih.trans (Ordinal.le_iSup _ m)
    | ask _ ih => rw [copy.eq_4]; exact ih
  apply le_trans _ u
  rw [copy,ht]
  let b := copy delta (pulse n)
  exact (cover (b K) .z).trans ((copyLow delta (pulse n) (b K) .z 0).trans
    ((copyLow b (pulse n) K .z 1).trans (Ordinal.le_iSup _ 1)))

private theorem large {a : O} (e : E a) (k n : ℕ) (l : 2*k+1 ≤ n) :
    bandTower a k ≤ price n a := by
  have mo : Monotone (fun i => price i a) := monotone_nat_of_le_succ fun i => by
    change price i a ≤ price i a + ω ^ price i a; exact le_self_add
  apply le_trans _ (mo l)
  clear l n
  induction k with
  | zero =>
    change a+1 ≤ a + ω ^ a
    exact add_le_add le_rfl ((big e).le.trans_eq e.symm)
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    have h : ω ^ bandTower a k ≤ price (2*k+1+1) a :=
      ((isNormal_opow one_lt_omega0).monotone ih).trans le_add_self
    exact ((isNormal_opow one_lt_omega0).monotone h).trans le_add_self

theorem towerFirst (k : ℕ) : towerMinimum k ≤ ht (O10Gain2.seq 1) := by
  let j := 2*k+1
  let n := 2^j-1
  have h := Nat.lt_two_pow_self (n := j)
  have l : 2*k+1 ≤ n := Nat.le_sub_one_of_lt h
  have m : 2^j = n+1 := by unfold n; omega
  let g := copy delta (pulse n) K
  let a := ht (forest g .z .z)
  obtain ⟨_,e,u⟩ := orbit (pulseCost n) (g := g) rfl (x := .z) zero_le
  have low (x : O) (i : ℕ) : x ≤ bandTower x i := by
    induction i with
    | zero => exact le_self_add
    | succ k ih => exact ih.trans ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  have b := low a k
  have w (x : O) : x ≤ a + ω ^ x := (right_le_opow _ one_lt_omega0).trans le_add_self
  have minimum : towerMinimum k ≤ a := (towerMinimum_least k).2 ⟨e,down u b
    ((large e k n l).trans ((w _).trans (w _)))⟩
  exact minimum.trans (pulseBound n j m)

theorem howardFirst : howardThreshold ≤ ht (O10Gain2.seq 1) := Ordinal.iSup_le towerFirst

theorem howardSecond : howardThreshold < ht (O10Gain2.seq 2) :=
  howardFirst.trans_lt (seqStrict (Nat.lt_succ_self 1))

theorem allBills (i : ℕ) : liftBill i < ht (O10Gain2.seq 1) :=
  ((Ordinal.le_iSup liftBill i).trans_eq liftBill_sup).trans_lt ((tower_lt_howard 2).trans_le howardFirst)

theorem parent : howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 :=
  ⟨howardFirst.trans_lt (O7Gain2.read_strict (iter 1).tree.read),O3Gain2Bound.parent_good.2⟩

theorem calibration : (⨆ t : Roots, (evq t []).val 0) < liftBill 0 ∧
    liftBill 0 < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold ∧
    howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 := by
  refine ⟨O8Gain2.pointBarrier,?_,tower_lt_howard 2,parent⟩
  exact (O7Gain2.liftBill_strict (Nat.lt_succ_self 0)).trans_le
    ((Ordinal.le_iSup liftBill 1).trans_eq liftBill_sup)

#print axioms nodeBound
#print axioms baseRank
#print axioms copyLow
#print axioms encloses
#print axioms kRank
#print axioms seqStrict
#print axioms pulseRank
#print axioms pulseCost
#print axioms pulseBound
#print axioms towerFirst
#print axioms howardFirst
#print axioms howardSecond
#print axioms allBills
#print axioms parent
#print axioms calibration
end LogicUnity.CrossRepo.O11Gain2
