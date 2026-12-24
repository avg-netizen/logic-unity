import LogicUnity.CrossRepo.RoadWeakBaseSynDef

/-!
# WEAK BASE: a readable layer over the language, and its translation

To write long statements as formulas one wants terms for the parts of a pair and for the entries of a sequence. `XTm` has these: in addition to 0, 1, +, · the functions `fst`, `snd` and the remainder.
A formula over `XTm` is an abbreviation only: `tr` replaces each new term by its definition in the pure language, and

* **`sat_tr`**: in every model of RCA₀ a formula and its translation say the same.

`Tm`-formulas are the language; every sentence of the modules `RoadWeakBaseSyn*` that is called a sentence is of the form `tr φ`, a formula of the pure language.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase

set_option autoImplicit false

/-- Terms with the parts of a pair and the remainder of s modulo t + 1. -/
inductive XTm (n : ℕ) : Type
  | var (i : Fin n) | zero | one | add (s t : XTm n) | mul (s t : XTm n) | fst (s : XTm n) | snd (s : XTm n) | rem (s t : XTm n)

namespace XTm
def ren {n m : ℕ} (σ : Fin n → Fin m) : XTm n → XTm m
  | var i => var (σ i) | zero => zero | one => one | add s t => add (s.ren σ) (t.ren σ) | mul s t => mul (s.ren σ) (t.ren σ)
  | fst s => fst (s.ren σ) | snd s => snd (s.ren σ) | rem s t => rem (s.ren σ) (t.ren σ)
variable {𝔐 : Model.{u}} [RCA0 𝔐]
noncomputable def val {n : ℕ} (v : Fin n → 𝔐.N) : XTm n → 𝔐.N
  | var i => v i | zero => 0 | one => 1 | add s t => s.val v + t.val v | mul s t => s.val v * t.val v
  | fst s => WeakBase.fst (s.val v) | snd s => WeakBase.snd (s.val v) | rem s t => WeakBase.rem (s.val v) (t.val v)
theorem val_ren {n m : ℕ} (σ : Fin n → Fin m) (v : Fin m → 𝔐.N) (t : XTm n) : (t.ren σ).val v = t.val fun i => v (σ i) := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add _ _ a b => simp only [ren, val, a, b]
  | mul _ _ a b => simp only [ren, val, a, b]
  | fst _ a => simp only [ren, val, a]
  | snd _ a => simp only [ren, val, a]
  | rem _ _ a b => simp only [ren, val, a, b]
end XTm

instance : Trm XTm := ⟨.var, XTm.ren Fin.succ⟩
noncomputable instance (𝔐 : Model.{u}) [RCA0 𝔐] : Eval XTm 𝔐 := ⟨fun t v => t.val v, fun _ _ => rfl, fun t _ _ => t.val_ren _ _⟩

instance {n : ℕ} : Zero (XTm n) := ⟨.zero⟩
instance {n : ℕ} : One (XTm n) := ⟨.one⟩
instance {n : ℕ} : Add (XTm n) := ⟨.add⟩
instance {n : ℕ} : Mul (XTm n) := ⟨.mul⟩
/-- The pair, the length and the entries of a sequence. -/
def xpair {n : ℕ} (s t : XTm n) : XTm n := (s + t) * (s + t) + s
def xent {n : ℕ} (s i : XTm n) : XTm n := .rem (.fst (.snd s)) ((i + 1) * .snd (.snd s))

section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {n : ℕ} (v : Fin n → 𝔐.N) (s t : XTm n)
@[simp] theorem ev_zero : ev (0 : XTm n) v = 0 := rfl
@[simp] theorem ev_one : ev (1 : XTm n) v = 1 := rfl
@[simp] theorem ev_add : ev (s + t) v = ev s v + ev t v := rfl
@[simp] theorem ev_mul : ev (s * t) v = ev s v * ev t v := rfl
@[simp] theorem ev_fst : ev (XTm.fst s) v = fst (ev s v) := rfl
@[simp] theorem ev_snd : ev (XTm.snd s) v = snd (ev s v) := rfl
@[simp] theorem ev_pair : ev (xpair s t) v = RCA0.pair (ev s v) (ev t v) := rfl
@[simp] theorem ev_ent : ev (xent s t) v = ent (ev s v) (ev t v) := rfl
end

/-! ### The translation -/

/-- The pair in the pure language. -/
def tpair {n : ℕ} (s t : Tm n) : Tm n := .add (.mul (.add s t) (.add s t)) s

/-- "y is the value of t", in the pure language; ρ gives the terms for the variables of t. -/
def gr {k : ℕ} : {m : ℕ} → XTm m → {n : ℕ} → (Fin m → Tm n) → Tm n → Fml Tm n k
  | _, .var i, _, ρ, y => y ≐ ρ i
  | _, .zero, _, _, y => y ≐ .zero
  | _, .one, _, _, y => y ≐ .one
  | _, .add s t, _, ρ, y => .ex (.ex (gr s (fun i => up (up (ρ i))) v1 ⋏ gr t (fun i => up (up (ρ i))) v0 ⋏ up (up y) ≐ .add v1 v0))
  | _, .mul s t, _, ρ, y => .ex (.ex (gr s (fun i => up (up (ρ i))) v1 ⋏ gr t (fun i => up (up (ρ i))) v0 ⋏ up (up y) ≐ .mul v1 v0))
  | _, .fst s, _, ρ, y => .ex (gr s (fun i => up (ρ i)) v0 ⋏ (.ex (v1 ≐ tpair (up (up y)) v0) ⋎ (∼(.ex (.ex (v2 ≐ tpair v1 v0))) ⋏ up y ≐ .zero)))
  | _, .snd s, _, ρ, y => .ex (gr s (fun i => up (ρ i)) v0 ⋏ (.ex (v1 ≐ tpair v0 (up (up y))) ⋎ (∼(.ex (.ex (v2 ≐ tpair v1 v0))) ⋏ up y ≐ .zero)))
  | _, .rem s t, _, ρ, y => .ex (.ex (gr s (fun i => up (up (ρ i))) v1 ⋏ gr t (fun i => up (up (ρ i))) v0 ⋏ up (up y) ≺ .add v0 .one ⋏ .ex (v2 ≐ .add (.mul v0 (.add v1 .one)) (up (up (up y))))))

/-- **The translation into the pure language.** -/
def tr : {n k : ℕ} → Fml XTm n k → Fml Tm n k
  | _, _, .eq s t => .ex (gr s (fun i => up (.var i)) v0 ⋏ gr t (fun i => up (.var i)) v0)
  | _, _, .lt s t => .ex (.ex (gr s (fun i => up (up (.var i))) v1 ⋏ gr t (fun i => up (up (.var i))) v0 ⋏ v1 ≺ v0))
  | _, _, .mem t X => .ex (gr t (fun i => up (.var i)) v0 ⋏ v0 ε X)
  | _, _, .not φ => .not (tr φ)
  | _, _, .and φ ψ => .and (tr φ) (tr ψ)
  | _, _, .all φ => .all (tr φ)
  | _, _, .allS φ => .allS (tr φ)

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]

omit [RCA0 𝔐] in
@[simp] theorem tev_add {n : ℕ} (v : Fin n → 𝔐.N) (s t : Tm n) : ev (Tm.add s t) v = ev s v + ev t v := rfl
omit [RCA0 𝔐] in
@[simp] theorem tev_mul {n : ℕ} (v : Fin n → 𝔐.N) (s t : Tm n) : ev (Tm.mul s t) v = ev s v * ev t v := rfl
omit [RCA0 𝔐] in
@[simp] theorem tev_zero {n : ℕ} (v : Fin n → 𝔐.N) : ev (Tm.zero : Tm n) v = 0 := rfl
omit [RCA0 𝔐] in
@[simp] theorem tev_one {n : ℕ} (v : Fin n → 𝔐.N) : ev (Tm.one : Tm n) v = 1 := rfl
omit [RCA0 𝔐] in
@[simp] theorem tev_pair {n : ℕ} (v : Fin n → 𝔐.N) (s t : Tm n) : ev (tpair s t) v = RCA0.pair (ev s v) (ev t v) := rfl

theorem fst_eq {a y : 𝔐.N} : y = fst a ↔ (∃ z, a = RCA0.pair y z) ∨ (¬ (∃ x z, a = RCA0.pair x z) ∧ y = 0) := by
  by_cases h : ∃ x z, a = RCA0.pair x z
  · obtain ⟨x, z, rfl⟩ := h
    rw [fst_pair]
    refine ⟨fun e => .inl ⟨z, e ▸ rfl⟩, fun e => e.elim (fun ⟨_, e⟩ => (RCA0.pair_inj e).1.symm) fun e => absurd ⟨_, _, rfl⟩ e.1⟩
  · rw [fst_none h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun e => e.elim (fun ⟨z, e⟩ => absurd ⟨_, z, e⟩ h) And.right⟩
theorem snd_eq {a y : 𝔐.N} : y = snd a ↔ (∃ x, a = RCA0.pair x y) ∨ (¬ (∃ x z, a = RCA0.pair x z) ∧ y = 0) := by
  by_cases h : ∃ x z, a = RCA0.pair x z
  · obtain ⟨x, z, rfl⟩ := h
    rw [snd_pair]
    refine ⟨fun e => .inl ⟨x, e ▸ rfl⟩, fun e => e.elim (fun ⟨_, e⟩ => (RCA0.pair_inj e).2.symm) fun e => absurd ⟨_, _, rfl⟩ e.1⟩
  · rw [snd_none h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun e => e.elim (fun ⟨z, e⟩ => absurd ⟨z, _, e⟩ h) And.right⟩
theorem rem_eq_iff {a b y : 𝔐.N} : y = rem a b ↔ y < b + 1 ∧ ∃ q, a = q * (b + 1) + y := by
  constructor
  · rintro rfl; obtain ⟨q, -, e⟩ := rem_spec a b; exact ⟨rem_lt a b, q, e⟩
  · rintro ⟨h, q, e⟩; exact (rem_eq h e).symm

theorem sat_gr {k m : ℕ} (t : XTm m) : ∀ {n : ℕ} (ρ : Fin m → Tm n) (y : Tm n) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), Sat (gr t ρ y) v V ↔ ev y v = t.val fun i => ev (ρ i) v := by
  induction t with
  | var i => intros; simp only [gr, XTm.val, sat_eq]
  | zero => intros; simp only [gr, XTm.val, sat_eq, tev_zero]
  | one => intros; simp only [gr, XTm.val, sat_eq, tev_one]
  | add s t a b => intro n ρ y v V; simp [gr, a, b, XTm.val]
  | mul s t a b => intro n ρ y v V; simp [gr, a, b, XTm.val]
  | fst s a => intro n ρ y v V; simp only [gr, sat_ex, sat_and, a, ev_v0, ev_up, exists_eq_left, sat_or, sat_not, sat_eq, v1_eq, v2_eq, tev_pair, tev_zero, XTm.val, fst_eq]
  | snd s a => intro n ρ y v V; simp only [gr, sat_ex, sat_and, a, ev_v0, ev_up, exists_eq_left, sat_or, sat_not, sat_eq, v1_eq, v2_eq, tev_pair, tev_zero, XTm.val, snd_eq]
  | rem s t a b =>
    intro n ρ y v V
    simp only [gr, sat_ex, sat_and, a, b, ev_v0, ev_up, exists_and_left, exists_eq_left, sat_eq, sat_lt, v1_eq, v2_eq, tev_add, tev_mul, tev_one, XTm.val, rem_eq_iff]

/-- **A formula of the readable layer and its translation say the same**, in every model of RCA₀. -/
theorem sat_tr {n k : ℕ} (φ : Fml XTm n k) : ∀ (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), Sat (tr φ) v V ↔ Sat φ v V := by
  have q {n : ℕ} (t : XTm n) (v : Fin n → 𝔐.N) : (t.val fun i => ev (Tm.var i) v) = ev t v := rfl
  induction φ with
  | eq s t => intro v V; simp only [tr, sat_ex, sat_and, sat_gr, ev_v0, ev_up, exists_eq_left, sat_eq, q]
  | lt s t => intro v V; simp only [tr, sat_ex, sat_and, sat_gr, ev_v0, ev_up, v1_eq, exists_and_left, exists_eq_left, sat_lt, q]
  | mem t X => intro v V; simp only [tr, sat_ex, sat_and, sat_gr, ev_v0, ev_up, exists_eq_left, sat_mem, q]
  | not _ a => exact fun v V => not_congr (a v V)
  | and _ _ a b => exact fun v V => and_congr (a v V) (b v V)
  | all _ a => exact fun v V => forall_congr' fun x => a _ V
  | allS _ a => exact fun v V => forall_congr' fun x => a v _

theorem tru_tr (φ : Fml XTm 0 0) : Tru 𝔐 (tr φ) ↔ Sat φ (nil (α := 𝔐.N)) nil := sat_tr φ _ _
end
#print axioms sat_tr
end LogicUnity.CrossRepo.WeakBase.Syn
