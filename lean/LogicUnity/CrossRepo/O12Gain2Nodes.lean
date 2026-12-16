import LogicUnity.CrossRepo.O12Gain2Caps

/-! Lift the same old-index bound through forests, bodies, and hanging
requests. Diagonalizing a node consumes one double-power block. -/
namespace LogicUnity.CrossRepo.O12Gain2
open Ordinal Order O6Gain2 O10Gain2 O11Gain2
open scoped Ordinal
variable {α : Type} {p : O} {T : Cost}

structure Nodes (A : Cap α) (op : α → S → α) : Prop where
  lim : ∀ x g v, A.sees x (op g (.lim v)) (fun n => op g (v n))
  suc : ∀ x g y, A.sees x (op g (.s y)) (dy (fun u => op u y) g)
  zero : ∀ {p T g}, Code p T → A.ok p T g → A.ok p (inc T) (op g .z)

private theorem oldPow {i : O} (t : Code p T) (h : i ≤ p) : Code p (shift T (ω^i)) :=
  t.add (oldCode fun _ e l => pow e (h.trans_lt l))

theorem indexed {A : Cap α} {op : α → S → α} (m : Nodes A op) {y : S} (l : ht y ≤ p)
    {g : α} (t : Code p T) (d : A.ok p T g) : A.ok p (shift T (ω ^ ht y)) (op g y) := by
  induction y generalizing T g with
  | z => rw [ht,opow_zero]; exact m.zero t d
  | s y ih =>
    have j : ht y ≤ p := (lt_add_one _).le.trans l
    apply A.join (oldPow t l)
    intro a e pa x _
    refine ⟨_,pa,_,m.suc x g y,fun n => repeatCap A _ (W := fun _ => ω ^ ht y) t d
      (fun f r => ⟨oldPow f j,ih j f r⟩) (oldPow t l) ?_ (2^n)⟩
    intro b _ _ k
    rw [shift,ht,opow_add_one]
    exact add_le_add le_rfl ((isNormal_mul_right (opow_pos _ omega0_pos)).monotone
      (natCast_lt_omega0 k).le)
  | lim v ih =>
    apply A.join (oldPow t l)
    intro a _ pa x _
    refine ⟨_,pa,_,m.lim x g v,fun n => ?_⟩
    have j : ht (v n) ≤ ht (.lim v) := Ordinal.le_iSup (fun i => ht (v i)) n
    exact A.more (oldPow t (j.trans l)) (oldPow t l) (ih n (j.trans l) t d)
      (fun _ _ _ => add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone j))

theorem diagonalCap {A : Cap α} {op : α → S → α} (m : Nodes A op) {g v : α}
    (t : Code p T) (d : A.ok p T g) (sel : ∀ x, A.sees x v (fun _ => op g x)) :
    A.ok p (spend T root 0) v := by
  apply A.join (t.spend (start p) zero_le)
  intro a e pa x xa
  let q := max p (ht x)
  have l : p ≤ q := le_max_left ..
  have j : ht x ≤ q := le_max_right ..
  refine ⟨q,max_lt pa xa,_,sel x,fun _ => A.more (oldPow (t.up l) j)
    ((t.up l).spend (start q) zero_le) (indexed m j (t.up l) (A.up l d)) ?_⟩
  intro b eb qb
  exact add_le_add le_rfl ((pow eb (j.trans_lt qb)).le.trans
    (((start q).scale.low eb qb).trans le_add_self))

theorem strictSafe {g} (t : Code p T) (d : Safe p T g) {a : O} (e : E a) (pa : p < a)
    (r : Hit a (inc T a)) (x) (h : ht x < a) : ht (g x) < a := by
  obtain ⟨b,eb,pb,xb,ba,hb⟩ := reflect t e pa r (lt_add_one _) _ h
  exact (d eb pb hb x xb).trans_lt ba

theorem forests : Nodes floorCap forest := by
  constructor
  · intro x g v; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_3,ht]
  · intro x g y; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_2,ht]
  intro p T g t d a e pa r x xa
  have l (k : ℕ) : ht (g^[k] x) < a := by
    induction k with
    | zero => exact xa
    | succ k ih => rw [Function.iterate_succ_apply']; exact strictSafe t d e pa r _ ih
  rw [forest,ht]; exact Ordinal.iSup_le fun n => (l (2^n)).le

theorem stemNodes : Nodes stemCap body := by
  constructor
  · intro x b v g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_3,ht]
  · intro x b y g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_2,ht]
  intro p T b t d
  exact riseCap floorCap (fun g (b : B) => b g) t d (fun x g => by
    change ht _ ≤ ⨆ n, ht _; rw [body.eq_1,ht])

theorem hangNodes (k : ℕ) : Nodes (dialog k) hang := by
  constructor
  · rw [fan]; intro x u v; rw [hang.eq_3]; exact .lim _
  · rw [fan]; intro x u y; rw [hang.eq_2]; exact .lim _
  intro p T u t d
  rw [hang]
  cases k with
  | zero => exact riseCap stemCap copy t d (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2,ht])
  | succ k => exact riseCap (dialog k) request t d (fun x v => by
      rw [fan,request.eq_2]; exact .lim _)

theorem deltaCap : stemCap.ok 0 root delta := by
  intro p V g _ t d
  exact diagonalCap forests t d (fun x => floorCap.same x (forest g x))

theorem originCap (k : ℕ) : (dialog k).ok 0 root D.z := by
  cases k with
  | zero =>
    intro p T b _ t d
    apply diagonalCap stemNodes t d
    intro x g; change ht _ ≤ ⨆ n, ht _; rw [copy]; exact Ordinal.le_iSup _ 0
  | succ k =>
    intro p T u _ t d
    apply diagonalCap (hangNodes k) t d
    intro x; rw [fan,request]; exact .ask (.same _)

/-- Height of arbitrary, possibly redundantly presented, nodes. -/
theorem nodeEq (x y : S) : ht (addNode x y) = ht x + ω ^ ht y := by
  refine le_antisymm ?_ (nodeBound x y)
  induction y generalizing x with
  | z => simp [ht,addNode]
  | s y ih =>
    let f := fun u => addNode u y
    have aux (k : ℕ) : ht (f^[k] x) ≤ ht x + ω ^ ht y * (k:O) := by
      induction k with
      | zero => simp
      | succ k h =>
        rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
        exact (ih _).trans (add_le_add h le_rfl)
    rw [addNode,ht,ht,opow_add_one]
    exact Ordinal.iSup_le fun n => (aux (2^n)).trans (add_le_add le_rfl
      ((isNormal_mul_right (opow_pos _ omega0_pos)).monotone (natCast_lt_omega0 _).le))
  | lim v ih =>
    rw [addNode,ht,ht]
    exact Ordinal.iSup_le fun n => (ih n x).trans (add_le_add le_rfl
      ((isNormal_opow one_lt_omega0).monotone (Ordinal.le_iSup _ n)))

theorem baseCap : Safe 0 root base := by
  intro a e _ _ x h
  rw [base,nodeEq]; exact (plus e h (pow e h)).le

noncomputable def kCost : Cost := spend root (spend root (spend root root 0) 0) 0

theorem kCode : Code 0 kCost :=
  (start _).spend ((start _).spend ((start _).spend (start _) zero_le) zero_le) zero_le

theorem kCap : Safe 0 kCost K := by
  have z : (dialog 0).ok 0 (spend root root 0) (.ask (hang .z)) := by
    apply diagonalCap (hangNodes 0) (start 0) (originCap 0)
    intro x; rw [fan]; exact .ask (.same _)
  have h := z (q := 0) le_rfl (start 0) deltaCap
  have r := h (q := 0) le_rfl (start 0) baseCap
  intro a e pa b x l
  have j := r e pa b x l
  rw [copy.eq_4] at j; exact j

#print axioms indexed
#print axioms diagonalCap
#print axioms strictSafe
#print axioms forests
#print axioms stemNodes
#print axioms hangNodes
#print axioms deltaCap
#print axioms originCap
#print axioms nodeEq
#print axioms baseCap
#print axioms kCode
#print axioms kCap
end LogicUnity.CrossRepo.O12Gain2
