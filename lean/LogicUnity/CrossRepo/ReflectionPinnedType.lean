import Mathlib.ModelTheory.ElementaryMaps

/-! The finite-type reflection forced by a pinned elementary jump.
No set-theoretic choice of models is used: the relation
symbol can be membership itself or an order in an expanded language. -/

namespace LogicUnity.CrossRepo.ReflectionPinnedType

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.Structure

variable {L : Language} {M N α : Type*} [L.Structure M] [L.Structure N]

/-- A unary formula evaluated with a specified free-parameter tuple. -/
def Holds {X : Type*} [L.Structure X] (p : L.BoundedFormula α 1) (v : α → X) (x : X) : Prop :=
  p.Realize v (fun _ => x)

/-- Relation on two designated points; it need not be an order on the whole model. -/
def Rel {X : Type*} [L.Structure X] (r : L.Relations 2) (x y : X) : Prop :=
  RelMap r ![x,y]

/-- A unary test and the two relations pinning a witness between the endpoints. -/
def between (r : L.Relations 2) (p : L.BoundedFormula α 1) : L.Formula (α ⊕ Bool) :=
  (r.boundedFormula₂ (.var (.inl (.inr false))) (.var (.inr 0)) ⊓
    r.boundedFormula₂ (.var (.inr 0)) (.var (.inl (.inr true))) ⊓
    p.relabel (n := 0) (fun i => .inl (.inl i))).ex

theorem realize_between {X : Type*} [L.Structure X]
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → X) (q a : X) :
    (between r p).Realize (Sum.elim v (fun i => if i then a else q)) ↔
      ∃ x, Rel r q x ∧ Rel r x a ∧ Holds p v x := by
  unfold between Formula.Realize
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro x
  have sn : Fin.snoc (default : Fin 0 → X) x = fun _ : Fin 1 => x := by
    funext i
    exact Fin.lastCases (Fin.snoc_last _ _) (fun k : Fin 0 => Fin.elim0 k) i
  rw [sn]
  simp [Holds,Rel,and_assoc,Function.comp_def]

/-- The relation and unary condition move together, including parameters. -/
theorem exists_between_map (e : M ↪ₑ[L] N)
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → M) (q a : M) :
    (∃ x : N, Rel r (e q) x ∧ Rel r x (e a) ∧ Holds p (e ∘ v) x) ↔
      ∃ x : M, Rel r q x ∧ Rel r x a ∧ Holds p v x := by
  have assign :
      e ∘ Sum.elim v (fun i : Bool => if i then a else q) =
      Sum.elim (e ∘ v) (fun i : Bool => if i then e a else e q) := by
    funext i
    rcases i with i | i
    · rfl
    · cases i <;> rfl
  have h := e.map_formula (between r p) (Sum.elim v (fun i : Bool => if i then a else q))
  rw [assign, realize_between, realize_between] at h
  exact h

/-- If the jump moves a marked point across an identified lower cut, the
point's finite unary type is realized arbitrarily close below that cut.
The two cut hypotheses are automatic below a set-theoretic critical ordinal. -/
theorem cofinal_below_pin (e : M ↪ₑ[L] N)
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → M) (a : M) (b : N)
    (jump : Rel r b (e a))
    (left : ∀ x : M, Rel r x a → Rel r (e x) b)
    (onto : ∀ q : N, Rel r q b → ∃ q₀ : M, e q₀ = q)
    (pin : Holds p (e ∘ v) b) :
    ∀ q : N, Rel r q b → ∃ x : M, Rel r q (e x) ∧ Rel r (e x) b ∧ Holds p (e ∘ v) (e x) := by
  intro q hq
  obtain ⟨q₀, heq⟩ := onto q hq
  have hq₀ : Rel r (e q₀) b := by rwa [heq]
  obtain ⟨x, qx, xa, px⟩ := (exists_between_map e r p v q₀ a).mp ⟨b,hq₀,jump,pin⟩
  refine ⟨x, ?_, left x xa, ?_⟩
  · have h := (e.map_rel r ![q₀,x]).2 qx
    have eq : e ∘ (![q₀,x] : Fin 2 → M) = ![e q₀,e x] := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    simpa only [Rel, eq, heq] using h
  · exact (e.map_boundedFormula p v (fun _ => x)).2 px

/-- Finite fragments of one unary type move jointly. Negated formulas
can be included in the fragment, as can positive diagram clauses. -/
theorem finite_type_cofinal (e : M ↪ₑ[L] N)
    (r : L.Relations 2) (ps : List (L.BoundedFormula α 1)) (v : α → M) (a : M) (b : N)
    (jump : Rel r b (e a))
    (left : ∀ x : M, Rel r x a → Rel r (e x) b)
    (onto : ∀ q : N, Rel r q b → ∃ q₀ : M, e q₀ = q)
    (pin : ∀ p ∈ ps, Holds p (e ∘ v) b) :
    ∀ q : N, Rel r q b →
      ∃ x : M, Rel r q (e x) ∧ Rel r (e x) b ∧ ∀ p ∈ ps, Holds p (e ∘ v) (e x) := by
  have join (z : N) :
      Holds (ps.foldr (· ⊓ ·) ⊤) (e ∘ v) z ↔ ∀ p ∈ ps, Holds p (e ∘ v) z :=
    BoundedFormula.realize_foldr_inf ps (e ∘ v) (fun _ => z)
  intro q hq
  obtain ⟨x, lo, hi, px⟩ :=
    cofinal_below_pin e r _ v a b jump left onto ((join b).2 pin) q hq
  exact ⟨x, lo, hi, (join (e x)).1 px⟩

/-- Only points strictly below the marked point are tested. -/
def cofinalBelow (r : L.Relations 2) (p : L.BoundedFormula α 1) : L.BoundedFormula α 1 :=
  let test : L.BoundedFormula α 3 :=
    r.boundedFormula₂ (.var (.inr 1)) (.var (.inr 2)) ⊓
    r.boundedFormula₂ (.var (.inr 2)) (.var (.inr 0)) ⊓
    p.relabel (n := 2) Sum.inl
  let lower : L.BoundedFormula α 2 :=
    r.boundedFormula₂ (.var (.inr 1)) (.var (.inr 0))
  (lower.imp test.ex).all

theorem holds_cofinalBelow {X : Type*} [L.Structure X]
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → X) (x : X) :
    Holds (cofinalBelow r p) v x ↔
      ∀ q, Rel r q x → ∃ y, Rel r q y ∧ Rel r y x ∧ Holds p v y := by
  unfold Holds cofinalBelow Rel
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, BoundedFormula.realize_relabel,
    Function.comp_def, Sum.elim_inl, and_assoc]
  apply forall_congr'
  intro q
  apply imp_congr
  · rfl
  · apply exists_congr
    intro y
    let tail : Fin 3 → X := Fin.snoc (Fin.snoc (fun _ : Fin 1 => x) q) y
    have eq : (fun i : Fin 1 => tail (Fin.natAdd 2 i)) = (fun _ : Fin 1 => y) := by
      funext i
      have z : i = 0 := Fin.eq_zero i
      subst i
      rfl
    dsimp only [tail] at eq
    rw [eq]
    rfl

/-- The derived unary formula also tests the original property at the
marked point itself. -/
def thick (r : L.Relations 2) (p : L.BoundedFormula α 1) : L.BoundedFormula α 1 :=
  p ⊓ cofinalBelow r p

theorem holds_thick {X : Type*} [L.Structure X]
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → X) (x : X) :
    Holds (thick r p) v x ↔
      Holds p v x ∧ ∀ q, Rel r q x → ∃ y, Rel r q y ∧ Rel r y x ∧ Holds p v y := by
  have eq : Holds (thick r p) v x ↔ Holds p v x ∧ Holds (cofinalBelow r p) v x :=
    BoundedFormula.realize_inf
  exact eq.trans (and_congr_right (fun _ => holds_cofinalBelow r p v x))

/-- The original pinned point satisfies each finite derivative, not merely
the first cofinality condition. The base test can express internal regularity. -/
theorem all_derivatives (e : M ↪ₑ[L] N)
    (r : L.Relations 2) (p : L.BoundedFormula α 1) (v : α → M) (a : M) (b : N)
    (jump : Rel r b (e a))
    (left : ∀ x : M, Rel r x a → Rel r (e x) b)
    (onto : ∀ q : N, Rel r q b → ∃ q₀ : M, e q₀ = q)
    (pin : Holds p (e ∘ v) b) :
    ∀ n, Holds ((thick r)^[n] p) (e ∘ v) b := by
  intro n
  induction n with
  | zero => exact pin
  | succ n ih =>
    rw [Function.iterate_succ_apply', holds_thick]
    refine ⟨ih, ?_⟩
    intro q hq
    obtain ⟨x, hx⟩ := cofinal_below_pin e r _ v a b jump left onto ih q hq
    exact ⟨e x, hx⟩

end LogicUnity.CrossRepo.ReflectionPinnedType

#print axioms LogicUnity.CrossRepo.ReflectionPinnedType.cofinal_below_pin
#print axioms LogicUnity.CrossRepo.ReflectionPinnedType.finite_type_cofinal
#print axioms LogicUnity.CrossRepo.ReflectionPinnedType.all_derivatives
