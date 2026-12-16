import LogicUnity.CrossRepo.O11Gain2Howard

/-! A closed upper semantics. At a reflecting cap, the output may equal the
cap. This keeps arbitrary pointwise joins free, even with redundant limits.
Only the iterator at ground type has to buy reflection to a smaller cap. -/
namespace LogicUnity.CrossRepo.O12Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61 Proofs.N27 LogicUnity.Lanes.OpusA O6Gain2 O10Gain2 O11Gain2
open scoped Ordinal
variable {α β : Type} {p q a : O} {T U : Cost}

abbrev View (α : Type) := S → α → (ℕ → α) → Prop
abbrev Test (α : Type) := O → Cost → α → Prop

structure Cap (α : Type) where
  sees : View α
  same : ∀ x v, sees x v (fun _ => v)
  ok : Test α
  up : ∀ {p q T v}, p ≤ q → ok p T v → ok q T v
  more : ∀ {p T U v}, Code p T → Code p U → ok p T v →
    (∀ ⦃a⦄, E a → p < a → T a ≤ U a) → ok p U v
  join : ∀ {p T v}, Code p T → (∀ ⦃a⦄, E a → p < a → ∀ x, ht x < a →
    ∃ q < a, ∃ w, sees x v w ∧ ∀ n, ok q T (w n)) → ok p T v

def Safe : Test F := fun p T g =>
  ∀ ⦃a⦄, E a → p < a → Hit a (T a) → ∀ x, ht x < a → ht (g x) ≤ a

def floorCap : Cap F where
  sees x g w := ht (g x) ≤ ⨆ n, ht (w n x)
  same _ _ := Ordinal.le_iSup _ 0
  ok := Safe
  up l h := fun _ e j => h e (l.trans_lt j)
  more t _ h m := fun _ e j b => h e j (down b (t.low e j) (m e j))
  join := by
    intro p T g _ sub a e pa b x l
    obtain ⟨q,qa,w,r,h⟩ := sub e pa x l
    exact r.trans (Ordinal.iSup_le fun n => h n e qa b x l)

def Apply (A : Cap α) (op : α → β → α) : Test β := fun p T b =>
  ∀ ⦃q V g⦄, p ≤ q → Code q V → A.ok q V g → A.ok q (spend V T 0) (op g b)

private theorem spendLe (V : Cost) (_t : Code p T) (u : Code p U) (e : E a) (l : p < a)
    (h : T a ≤ U a) : spend V T 0 a ≤ spend V U 0 a := by
  rcases h.eq_or_lt with h|h
  · simp only [spend,block,R,expK,h,le_refl]
  exact (spend_gap V u e l (ep e) h).le

def promote (A : Cap α) (op : α → β → α) (r : View β) (re : ∀ x v, r x v (fun _ => v))
    (mo : ∀ {x v w}, r x v w → ∀ g, A.sees x (op g v) (fun n => op g (w n))) : Cap β where
  sees := r
  same := re
  ok := Apply A op
  up := by intro p q T v pq d j V g l; exact d (pq.trans l)
  more := by
    intro p T U v t u d l q V g pq f h
    exact A.more (f.spend (t.up pq) zero_le) (f.spend (u.up pq) zero_le) (d pq f h)
      fun _ e j => spendLe V t u e (pq.trans_lt j) (l e (pq.trans_lt j))
  join := by
    intro p T v t sub q V g pq f h
    apply A.join (f.spend (t.up pq) zero_le)
    intro a e qa x l
    obtain ⟨j,ja,w,rw,d⟩ := sub e (pq.trans_lt qa) x l
    exact ⟨_,max_lt qa ja,_,mo rw g,fun n => d n (le_max_right q j) (f.up (le_max_left ..))
      (A.up (le_max_left ..) h)⟩

def stemCap : Cap B := promote floorCap (fun g b => b g)
  (fun x b w => ∀ g, floorCap.sees x (b g) (fun n => w n g))
  (fun x b g => floorCap.same x (b g)) (fun h => h)

inductive Fan (x : S) : D → (ℕ → D) → Prop
  | same (v) : Fan x v (fun _ => v)
  | lim (w) : Fan x (.lim w) w
  | ask {f w} : Fan x (f x) w → Fan x (.ask f) w

private theorem fanCopy {x v w} (h : Fan x v w) (b : B) :
    stemCap.sees x (copy b v) (fun n => copy b (w n)) := by
  induction h with
  | same => exact stemCap.same x _
  | lim w => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_3,ht]
  | ask _ ih => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_4]; exact ih g

private theorem fanReq {x v w} (h : Fan x v w) (u : D) :
    Fan x (request u v) (fun n => request u (w n)) := by
  induction h with
  | same => exact .same _
  | lim w => rw [request.eq_3]; exact .lim _
  | ask _ ih => rw [request.eq_4]; exact .ask ih

def levels : ℕ → {A : Cap D // A.sees = Fan}
  | 0 => ⟨promote stemCap copy Fan (fun _ => Fan.same) fanCopy,rfl⟩
  | n+1 => ⟨promote (levels n).1 request Fan (fun _ => Fan.same)
      (by rw [(levels n).2]; exact fanReq),rfl⟩

abbrev dialog (n : ℕ) := (levels n).1

theorem fan (n : ℕ) : (dialog n).sees = Fan := (levels n).2

/-- Finite iteration in a common budget. -/
theorem repeatCap (A : Cap α) (f : α → α) {W : Cost} {g} (t : Code p T) (d : A.ok p T g)
    (step : ∀ {V v}, Code p V → A.ok p V v → Code p (fun a => V a + W a) ∧
      A.ok p (fun a => V a + W a) (f v)) (u : Code p U)
    (bound : ∀ ⦃a⦄, E a → p < a → ∀ n : ℕ, T a + W a * (n:O) ≤ U a) (n : ℕ) :
    A.ok p U (f^[n] g) := by
  have h : Code p (fun a => T a + W a * (n:O)) ∧
      A.ok p (fun a => T a + W a * (n:O)) (f^[n] g) := by
    induction n with
    | zero => simpa using And.intro t d
    | succ n ih =>
      simp only [Nat.cast_succ,mul_add,mul_one,←add_assoc,Function.iterate_succ_apply']
      exact step ih.1 ih.2
  exact A.more h.1 u h.2 (fun _ e l => bound e l n)

noncomputable def inc (T : Cost) : Cost := fun a => T a + 1

theorem oldCode {i : O} (h : ∀ ⦃a⦄, E a → p < a → i < a) : Trace p (fun _ => i) :=
  ⟨fun e u => (h e u).trans (nxL _),fun e u => ⟨{i},by simp,by simp,
    fun _ _ w _ _ => (w i (by simp) (h e u)).ge⟩⟩

theorem nextCode (t : Code p T) : Code p (inc T) := t.add (oldCode fun _ e _ => big e)

theorem riseCap (A : Cap α) (op : α → β → α) {b c : β} (t : Code p T) (d : Apply A op p T b)
    (sel : ∀ x g, A.sees x (op g c) (dy (fun v => op v b) g)) : Apply A op p (inc T) c := by
  intro q V g pq f h
  have u := (nextCode t).up pq
  apply A.join (f.spend u zero_le)
  intro a e qa x _
  refine ⟨_,qa,_,sel x g,fun n => repeatCap A _ (W := block (expK T) 0) f h
    (fun j r => ⟨j.spend (t.up pq) zero_le,d pq j r⟩) (f.spend u zero_le) ?_ (2^n)⟩
  intro z ez qz m
  apply add_le_add le_rfl
  have l := block_gap (t := T) u ez qz (ep ez) (lt_add_one _)
  exact (isPrincipal_mul_omega0_opow_opow _ l ((natCast_lt_omega0 m).trans
    ((omega_lt_of_epsilon ez).trans_le (u.scale.low ez qz)))).le.trans le_add_self

#print axioms fan
#print axioms repeatCap
#print axioms oldCode
#print axioms nextCode
#print axioms riseCap
end LogicUnity.CrossRepo.O12Gain2
