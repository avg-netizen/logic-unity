import LogicUnity.CrossRepo.O13Gain2Collapse

/-! A cap semantics with absolute prices. Unlike finite-band codes, a price
need not itself be supported until used as an input to another operator. -/
namespace LogicUnity.CrossRepo.O13Gain2
open Ordinal Order O6Gain2 O10Gain2
open O12Gain2 (Fan View)
open scoped Ordinal
variable {α β : Type} {p q t w : O}

abbrev Paid (p t : O) := Hull (p+1) t
abbrev Test (α : Type) := O → O → α → Prop

structure Cap (α : Type) where
  sees : View α
  same : ∀ x v, sees x v (fun _ => v)
  ok : Test α
  up : ∀ {p q t v}, p ≤ q → ok p t v → ok q t v
  more : ∀ {p t w v}, t ≤ w → ok p t v → ok p w v
  join : ∀ {p t v}, (∀ x, ht x < Ω → ∃ w, sees x v w ∧ ∀ n, ok (max p (ht x)) t (w n)) → ok p t v

def Safe : Test F := fun p t g => ∀ ⦃a⦄, a < Ω → p < a → Reflect a t →
  ∀ x, ht x < a → ht (g x) ≤ a

def floorCap : Cap F where
  sees x g w := ht (g x) ≤ ⨆ n, ht (w n x)
  same _ _ := Ordinal.le_iSup _ 0
  ok := Safe
  up l h := fun _ k j => h k (l.trans_lt j)
  more l h := fun _ k j b => h k j (b.down l)
  join := by
    intro p t g sub a k pa b x l
    obtain ⟨w,r,h⟩ := sub x (l.trans k)
    exact r.trans (Ordinal.iSup_le fun n => h n k (max_lt pa l) b x l)

def Apply (A : Cap α) (op : α → β → α) : Test β := fun p t b =>
  ∀ ⦃q v g⦄, p ≤ q → Paid q v → A.ok q v g → A.ok q (v+ω^t) (op g b)

def promote (A : Cap α) (op : α → β → α) (r : View β) (re : ∀ x v, r x v (fun _ => v))
    (mo : ∀ {x v w}, r x v w → ∀ g, A.sees x (op g v) (fun n => op g (w n))) : Cap β where
  sees := r
  same := re
  ok := Apply A op
  up := by intro p q t v pq d j u g l; exact d (pq.trans l)
  more := by
    intro p t w v l d q u g pq f h
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l)) (d pq f h)
  join := by
    intro p t v sub q u g pq f h
    apply A.join; intro x l
    obtain ⟨w,rw,d⟩ := sub x l
    exact ⟨_,mo rw g,fun n => d n (max_le_max pq le_rfl)
      (f.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) h)⟩

def stems : Cap B := promote floorCap (fun g b => b g)
  (fun x b w => ∀ g, floorCap.sees x (b g) (fun n => w n g))
  (fun x b g => floorCap.same x (b g)) (fun h => h)

private theorem fanCopy {x v w} (h : Fan x v w) (b : B) :
    stems.sees x (copy b v) (fun n => copy b (w n)) := by
  induction h with
  | same => exact stems.same x _
  | lim w => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_3,ht]
  | ask _ ih => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_4]; exact ih g

private theorem fanReq {x v w} (h : Fan x v w) (u : D) :
    Fan x (request u v) (fun n => request u (w n)) := by
  induction h with
  | same => exact .same _
  | lim w => rw [request.eq_3]; exact .lim _
  | ask _ ih => rw [request.eq_4]; exact .ask ih

def levels : ℕ → {A : Cap D // A.sees = Fan}
  | 0 => ⟨promote stems copy Fan (fun _ => Fan.same) fanCopy,rfl⟩
  | n+1 => ⟨promote (levels n).1 request Fan (fun _ => Fan.same)
      (by rw [(levels n).2]; exact fanReq),rfl⟩

abbrev dialog (n : ℕ) := (levels n).1

theorem fan (n : ℕ) : (dialog n).sees = Fan := (levels n).2

private theorem repeatCap (A : Cap α) (f : α → α) {g} (c : Paid p t) (d : A.ok p t g)
    (u : Paid p w) (step : ∀ {v h}, Paid p v → A.ok p v h → A.ok p (v+ω^w) (f h)) (n : ℕ) :
    A.ok p (t+ω^(w+1)) (f^[n] g) := by
  have h : Paid p (t+ω^w*(n:O)) ∧ A.ok p (t+ω^w*(n:O)) (f^[n] g) := by
    induction n with
    | zero => simpa using And.intro c d
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
      exact ⟨.add ih.1 (.exp u),step ih.1 ih.2⟩
  rw [opow_add_one]
  exact A.more (add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 n).le _)) h.2

private theorem rise (A : Cap α) (op : α → β → α) {b c : β} (u : Paid p t) (d : Apply A op p t b)
    (sel : ∀ x g, A.sees x (op g c) (dy (fun v => op v b) g)) : Apply A op p (t+1) c := by
  intro q v g pq f h
  apply A.join; intro x _
  exact ⟨_,sel x g,fun n => A.up (le_max_left ..) (repeatCap A _ f h
    (u.up (add_le_add pq le_rfl)) (fun j r => d pq j r) (2^n))⟩

structure Nodes (A : Cap α) (op : α → S → α) : Prop where
  lim : ∀ x g v, A.sees x (op g (.lim v)) (fun n => op g (v n))
  suc : ∀ x g y, A.sees x (op g (.s y)) (dy (fun u => op u y) g)
  zero : ∀ {p t g}, Paid p t → A.ok p t g → A.ok p (t+1) (op g .z)

private theorem indexed {A : Cap α} {op : α → S → α} (m : Nodes A op) {y : S} (l : ht y ≤ p)
    {g : α} (c : Paid p t) (d : A.ok p t g) : A.ok p (t+ω^ht y) (op g y) := by
  induction y generalizing t g with
  | z => rw [ht,opow_zero]; exact m.zero c d
  | s y ih =>
    have j : ht y ≤ p := (lt_add_one _).le.trans l
    rw [ht]; apply A.join; intro x _
    exact ⟨_,m.suc x g y,fun n => A.up (le_max_left ..) (repeatCap A _ c d
      (.old (j.trans_lt (lt_add_one _))) (fun f r => ih j f r) (2^n))⟩
  | lim v ih =>
    apply A.join; intro x _
    refine ⟨_,m.lim x g v,fun n => A.up (le_max_left ..) ?_⟩
    have j : ht (v n) ≤ ht (.lim v) := Ordinal.le_iSup (fun i => ht (v i)) n
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone j)) (ih n (j.trans l) c d)

private theorem diagonal {A : Cap α} {op : α → S → α} (m : Nodes A op) {g v : α}
    (c : Paid p t) (d : A.ok p t g) (sel : ∀ x, A.sees x v (fun _ => op g x)) :
    A.ok p (t+ω^Ω) v := by
  apply A.join; intro x l
  exact ⟨_,sel x,fun _ => A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l.le))
    (indexed m (le_max_right ..) (c.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) d))⟩

private theorem forests : Nodes floorCap forest := by
  constructor
  · intro x g v; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_3,ht]
  · intro x g y; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_2,ht]
  intro p t g c d a k pa r x xa
  have l (j : ℕ) : ht (g^[j] x) < a := by
    induction j with
    | zero => exact xa
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨b,h,ba,s⟩ := r.sub (lt_add_one _) (c.up (add_one_le_of_lt pa)) (max_lt pa ih)
      exact (d (ba.trans k) ((le_max_left ..).trans_lt h) s _ ((le_max_right ..).trans_lt h)).trans_lt ba
  rw [forest,ht]; exact Ordinal.iSup_le fun n => (l (2^n)).le

private theorem bodies : Nodes stems body := by
  constructor
  · intro x b v g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_3,ht]
  · intro x b y g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_2,ht]
  intro p t b c d
  exact rise floorCap (fun g (b : B) => b g) c d (fun x g => by
    change ht _ ≤ ⨆ n, ht _; rw [body.eq_1,ht])

private theorem hanging (k : ℕ) : Nodes (dialog k) hang := by
  constructor
  · rw [fan]; intro x u v; rw [hang.eq_3]; exact .lim _
  · rw [fan]; intro x u y; rw [hang.eq_2]; exact .lim _
  intro p t u c d
  rw [hang]
  cases k with
  | zero => exact rise stems copy c d (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2,ht])
  | succ k => exact rise (dialog k) request c d (fun x v => by
      rw [fan,request.eq_2]; exact .lim _)

theorem deltaCap : stems.ok 0 Ω delta := by
  intro p v g _ t d; exact diagonal forests t d (fun x => floorCap.same x (forest g x))

theorem origin (k : ℕ) : (dialog k).ok 0 Ω D.z := by
  cases k with
  | zero =>
    intro p t b _ c d
    apply diagonal bodies c d
    intro x g; change ht _ ≤ ⨆ n, ht _; rw [copy]; exact Ordinal.le_iSup _ 0
  | succ k =>
    intro p t u _ c d
    apply diagonal (hanging k) c d
    intro x; rw [fan,request]; exact .ask (.same _)

noncomputable def bill (v t : O) := v+ω^t
noncomputable def kBill := bill Ω (bill Ω (bill Ω Ω))

theorem kCap : Safe 0 kBill K := by
  have baseCap : Safe 0 Ω base := by
    intro a _ _ r x l; rw [base,O12Gain2.nodeEq]; exact (plus r.e l (pow r.e l)).le
  have z : (dialog 0).ok 0 (Ω+ω^Ω) (.ask (hang .z)) := by
    apply diagonal (hanging 0) .top (origin 0)
    intro x; rw [fan]; exact .ask (.same _)
  have h := z (q := 0) le_rfl .top deltaCap
  have r := h (q := 0) le_rfl .top baseCap
  intro a e pa b x l
  have j := r e pa b x l
  rw [copy.eq_4] at j; exact j

abbrev All (p t : O) (u : D) := ∀ k, (dialog k).ok p t u

theorem self (c : Paid p t) {u} (d : All p t u) : All p (bill t t) (send u .z) := by
  intro k; apply (dialog k).join; intro x _
  have r : Apply (dialog k) request p t u := d (k+1)
  refine ⟨fun _ => request u u,?_,fun _ => (dialog k).up (le_max_left ..) (r le_rfl c (d k))⟩
  rw [fan,send]; exact .ask (.same _)

theorem runCap {u} (d : All p t u) : Safe p (bill kBill (bill Ω t)) (O12Gain2.run u) := by
  have r : Apply stems copy p t u := d 0
  have h := r le_rfl .top (stems.up zero_le deltaCap)
  exact h le_rfl (.add .top (.exp (.add .top (.exp (.add .top (.exp .top)))))) (floorCap.up zero_le kCap)

#print axioms fan
#print axioms deltaCap
#print axioms origin
#print axioms kCap
#print axioms self
#print axioms runCap
end LogicUnity.CrossRepo.O13Gain2
