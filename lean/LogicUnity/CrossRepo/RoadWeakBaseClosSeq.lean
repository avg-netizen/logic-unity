import LogicUnity.CrossRepo.RoadWeakBaseInduct

/-!
# WEAK BASE: finite sequences in every model of RCA₀

* `Fn0`: functions with a bounded graph and a bound given by a term. They may be put into bounded formulas (`Sig0.substF`), and into each other (`Fn0.comp`). The tactic `bdd` proves
  that a formula written with such functions is bounded.
* `fst`, `snd`, `rem`: the parts of a pair, the remainder. `ent s i`: the entry number i of the sequence s, by Gödel's β; `len s`: its length.
* `crt`: **the Chinese remainder theorem in a model**, for the moduli (i+1)b + 1. `exists_seq`: **if each i < n has a y with R i y, R bounded, then one number codes such y for all i < n.** Here n may be nonstandard.
* `IsSeq`: the least code of a sequence; `seq_ext`: two such codes with the same length and the same entries are equal.
* `set0`, `relSet`, `fun0`: sets, relations and functions of the model from bounded formulas.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Functions with a bounded graph -/

theorem TermFn.mono {t : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 t) {v w : Fin n → 𝔐.N} (l : ∀ i, v i ≤ w i) : t v ≤ t w := by
  induction h with
  | var i => exact l i
  | const a => exact le_rfl
  | add _ _ a b => exact add_le_add a b
  | mul _ _ a b => exact mul_le _ _ _ _ a b

/-- A function with a bounded graph and a term as a bound. -/
def Fn0 (F : (Fin n → 𝔐.N) → 𝔐.N) : Prop :=
  ∃ t, TermFn 𝔐 t ∧ (∀ v, F v ≤ t v) ∧ Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => w 0 = F fun i => w i.succ

omit [RCA0 𝔐] in
theorem Sig0.up {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => P fun i => w i.succ := h.subst (σ := fun i w => w i.succ) fun _ => .var _
omit [RCA0 𝔐] in
theorem TermFn.up {t : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 t) : TermFn 𝔐 fun w : Fin (n+1) → 𝔐.N => t fun i => w i.succ := h.subst (σ := fun i w => w i.succ) fun _ => .var _

omit [RCA0 𝔐] in
theorem Sig0.consTwo {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) :
    Sig0 𝔐 fun w : Fin (n+2) → 𝔐.N => R (fun i => w i.succ.succ) (w 0) :=
  (h.subst (σ := fun i w => (Fin.cons (w 0) (fun j => w j.succ.succ) : Fin (n+1) → 𝔐.N) i) (by intro i; refine Fin.cases (.var 0) (fun j => .var j.succ.succ) i)).of_iff fun _ => Iff.rfl

/-- Replace a value of a function by a bounded quantifier. -/
theorem Fn0.elim {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => R v (F v) := by
  obtain ⟨t, a, b, c⟩ := h
  refine (Sig0.ex (t := fun v => t v + 1) (R := fun v x => x = F v ∧ R v x) (a.add (.const 1)) (c.and k)).of_iff fun v => ?_
  exact ⟨fun h => ⟨_, (lt_succ_le _ _).mpr (b v), rfl, h⟩, by rintro ⟨x, -, rfl, h⟩; exact h⟩

namespace Fn0
theorem var (i : Fin n) : Fn0 (𝔐 := 𝔐) fun v => v i := ⟨_, .var i, fun _ => le_rfl, .eq (.var _) (.var _)⟩
theorem const (a : 𝔐.N) : Fn0 (𝔐 := 𝔐) fun _ : Fin n → 𝔐.N => a := ⟨_, .const a, fun _ => le_rfl, .eq (.var _) (.const _)⟩

theorem up_pre {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) : Fn0 fun w : Fin (n+1) → 𝔐.N => F fun i => w i.succ := by
  obtain ⟨t, a, b, c⟩ := h
  exact ⟨_, a.up, fun _ => b _, c.consTwo (R := fun v x => x = F v)⟩

theorem add {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Fn0 fun v => F v + G v := by
  refine ⟨_, h.choose_spec.1.add k.choose_spec.1, fun v => add_le_add (h.choose_spec.2.1 v) (k.choose_spec.2.1 v), ?_⟩
  refine h.up_pre.elim (R := fun w y => w 0 = y + G fun i => w i.succ) ?_
  refine k.up_pre.up_pre.elim (R := fun w y => w 1 = w 0 + y) ?_
  exact .eq (.var 2) (.add (.var 1) (.var 0))

theorem mul {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Fn0 fun v => F v * G v := by
  refine ⟨_, h.choose_spec.1.mul k.choose_spec.1, fun v => mul_le _ _ _ _ (h.choose_spec.2.1 v) (k.choose_spec.2.1 v), ?_⟩
  refine h.up_pre.elim (R := fun w y => w 0 = y * G fun i => w i.succ) ?_
  refine k.up_pre.up_pre.elim (R := fun w y => w 1 = w 0 * y) ?_
  exact .eq (.var 2) (.mul (.var 1) (.var 0))

theorem term {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn0 (σ i)) {t : (Fin n → 𝔐.N) → 𝔐.N} (k : TermFn 𝔐 t) : Fn0 fun v => t fun i => σ i v := by
  induction k with
  | var i => exact h i
  | const a => exact .const a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem eqF {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Sig0 𝔐 fun v => F v = G v :=
  h.elim (R := fun v y => y = G v) (k.up_pre.elim (R := fun w y => w 0 = y) (.eq (.var 1) (.var 0)))
theorem ltF {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Sig0 𝔐 fun v => F v < G v :=
  h.elim (R := fun v y => y < G v) (k.up_pre.elim (R := fun w y => w 0 < y) (.lt (.var 1) (.var 0)))
theorem leF {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Sig0 𝔐 fun v => F v ≤ G v := (ltF k h).not.of_iff fun _ => not_lt.symm
theorem memF {F : (Fin n → 𝔐.N) → 𝔐.N} {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (h : Fn0 F) : Sig0 𝔐 fun v => F v ∈ X := h.elim (R := fun _ y => y ∈ X) (.mem hX (.var 0))
theorem allF {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∀ x, x < F v → R v x :=
  h.elim (R := fun v y => ∀ x, x < y → R v x) (.all (R := fun w x => R (fun i => w i.succ) x) (.var 0) k.consTwo)
theorem exF {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∃ x, x < F v ∧ R v x :=
  h.elim (R := fun v y => ∃ x, x < y ∧ R v x) (.ex (R := fun w x => R (fun i => w i.succ) x) (.var 0) k.consTwo)
end Fn0

/-- **Functions with a bounded graph may be put into bounded formulas.** -/
theorem Sig0.substF {P : (Fin n → 𝔐.N) → Prop} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn0 (σ i)) (k : Sig0 𝔐 P) : Sig0 𝔐 fun v => P fun i => σ i v := by
  induction k generalizing m with
  | eq a b => exact (Fn0.term h a).eqF (Fn0.term h b)
  | lt a b => exact (Fn0.term h a).ltF (Fn0.term h b)
  | mem X a => exact Fn0.memF X (Fn0.term h a)
  | not _ a => exact .not (a h)
  | and _ _ a b => exact .and (a h) (b h)
  | @ball n t P a _ b =>
    have := b (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
      (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h j).up_pre])
    exact (Fn0.allF (R := fun v x => P (Fin.cons x fun i => σ i v)) (Fn0.term h a) (this.of_iff fun _ => Iff.rfl)).of_iff fun _ => Iff.rfl

theorem Fn0.comp {F : (Fin n → 𝔐.N) → 𝔐.N} (k : Fn0 F) {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn0 (σ i)) : Fn0 fun v => F fun i => σ i v := by
  obtain ⟨t, a, b, c⟩ := k
  choose s hs1 hs2 hs3 using h
  refine ⟨_, a.subst hs1, fun v => (b _).trans (a.mono fun i => hs2 i v), ?_⟩
  have h' (i) : Fn0 (σ i) := ⟨s i, hs1 i, hs2 i, hs3 i⟩
  exact (c.substF (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h' j).up_pre])).of_iff fun _ => Iff.rfl

theorem Fn0.app1 {F : 𝔐.N → 𝔐.N} (k : Fn0 fun v : Fin 1 → 𝔐.N => F (v 0)) {a : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Fn0 fun v => F (a v) := k.comp (σ := fun _ => a) fun _ => ha
theorem Fn0.app2 {F : 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn0 fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Fn0 fun v => F (a v) (b v) :=
  k.comp (σ := ![a, b]) (by intro i; fin_cases i; exacts [ha, hb])
theorem Sig0.app1 {P : 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Sig0 𝔐 fun v => P (a v) := k.substF (σ := fun _ => a) fun _ => ha
theorem Sig0.app2 {P : 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => P (a v) (b v) :=
  k.substF (σ := ![a, b]) (by intro i; fin_cases i; exacts [ha, hb])
theorem Sig0.app3 {P : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P (v 0) (v 1) (v 2)) {a b c : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) := k.substF (σ := ![a, b, c]) (by intro i; fin_cases i; exacts [ha, hb, hc])
theorem Sig0.app4 {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3)) {a b c d : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) (hd : Fn0 d) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) := k.substF (σ := ![a, b, c, d]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd])

omit [RCA0 𝔐] in
theorem Sig0.iff {P Q : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) (k : Sig0 𝔐 Q) : Sig0 𝔐 fun v => (P v ↔ Q v) := ((h.imp k).and (k.imp h)).of_iff fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Fn0.pair {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) (k : Fn0 G) : Fn0 fun v => RCA0.pair (F v) (G v) := ((h.add k).mul (h.add k)).add h

/-- The definition by cases. -/
theorem Fn0.ite {P : (Fin n → 𝔐.N) → Prop} [∀ v, Decidable (P v)] {F G : (Fin n → 𝔐.N) → 𝔐.N} (p : Sig0 𝔐 P) (h : Fn0 F) (k : Fn0 G) : Fn0 fun v => if P v then F v else G v := by
  refine ⟨_, h.choose_spec.1.add k.choose_spec.1, fun v => ?_, ?_⟩
  · beta_reduce; split_ifs
    · exact (h.choose_spec.2.1 v).trans le_self_add
    · exact (k.choose_spec.2.1 v).trans le_add_self
  · refine ((p.up.imp (h.choose_spec.2.2)).and (p.up.not.imp k.choose_spec.2.2)).of_iff fun w => ?_
    beta_reduce; split_ifs with c <;> simp [c]

/-- Proves that a formula is bounded, with functions that have a bounded graph. Facts about new functions and relations are given as arguments. -/
syntax "bdd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| bdd) => `(tactic| bdd [])
  | `(tactic| bdd [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| apply $t)
    `(tactic| repeat' first
      | assumption
      | exact Fn0.var _
      | exact Fn0.const _
      $[| $alts:tactic]*
      | apply Fn0.pair
      | apply Fn0.add
      | apply Fn0.mul
      | apply Fn0.eqF
      | apply Fn0.ltF
      | apply Fn0.leF
      | apply Sig0.and
      | apply Sig0.or
      | apply Sig0.iff
      | apply Fn0.allF
      | apply Fn0.exF
      | apply Sig0.not
      | apply Sig0.imp
      | apply Fn0.memF)

/-- Induction for a bounded formula with functions. -/
theorem RCA0.indF {P : 𝔐.N → Prop} (h : Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0))) (z : P 0) (s : ∀ x, P x → P (x + 1)) (x : 𝔐.N) : P x := induction P h.sig1 z s x

/-- Strong induction for a bounded formula. -/
theorem RCA0.strongF {P : 𝔐.N → Prop} (h : Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0))) (s : ∀ x, (∀ y, y < x → P y) → P x) (x : 𝔐.N) : P x := pi_strong h.pi1 s x

/-! ### Sets of the model from bounded formulas -/

theorem set0 {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : {x | P x} ∈ 𝔐.sets := comprehension P h.sig1 h.pi1

/-- The set of pairs of a relation. -/
def relSet (R : 𝔐.N → 𝔐.N → Prop) : Set 𝔐.N := {p | ∃ x y, p = pair x y ∧ R x y}

theorem mem_relSet {R : 𝔐.N → 𝔐.N → Prop} {x y : 𝔐.N} : pair x y ∈ relSet R ↔ R x y := by
  constructor
  · rintro ⟨x', y', e, h⟩; obtain ⟨rfl, rfl⟩ := pair_inj e; exact h
  · exact fun h => ⟨x, y, rfl, h⟩

theorem relSet_mem {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) : relSet R ∈ 𝔐.sets := by
  have : relSet R = {p : 𝔐.N | ∃ x, x < p + 1 ∧ ∃ y, y < p + 1 ∧ (p = pair x y ∧ R x y)} := by
    ext p; constructor
    · rintro ⟨x, y, e, h⟩; exact ⟨x, (lt_succ_le _ _).mpr (e ▸ fst_le_pair x y), y, (lt_succ_le _ _).mpr (e ▸ snd_le_pair x y), e, h⟩
    · rintro ⟨x, -, y, -, e, h⟩; exact ⟨x, y, e, h⟩
  rw [this]
  exact set0 (by bdd [h.app2])

theorem fun0 {F : 𝔐.N → 𝔐.N} (h : Fn0 fun v : Fin 1 → 𝔐.N => F (v 0)) : ∃ f : IsFun (relSet fun x y => y = F x), ∀ x, f.val x = F x := by
  have f : IsFun (relSet fun x y => y = F x) := ⟨relSet_mem (by bdd [h.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  exact ⟨f, fun x => mem_relSet (R := fun x y => y = F x).mp (f.pair_val x)⟩

/-- A function of the model in a bounded formula: by its graph. -/
theorem IsFun.graph {F : Set 𝔐.N} (f : IsFun F) {a b : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) : Sig0 𝔐 fun v => f.val (a v) = b v :=
  (Fn0.memF f.mem (ha.pair hb)).of_iff fun _ => f.val_eq

/-! ### Pairs and remainders -/

open Classical in
/-- The first part of a pair, 0 for other numbers. -/
noncomputable def fst (s : 𝔐.N) : 𝔐.N := if h : ∃ p : 𝔐.N × 𝔐.N, s = pair p.1 p.2 then h.choose.1 else 0
open Classical in
/-- The second part of a pair, 0 for other numbers. -/
noncomputable def snd (s : 𝔐.N) : 𝔐.N := if h : ∃ p : 𝔐.N × 𝔐.N, s = pair p.1 p.2 then h.choose.2 else 0

@[simp] theorem fst_pair (x y : 𝔐.N) : fst (pair x y) = x := by
  have h : ∃ p : 𝔐.N × 𝔐.N, pair x y = pair p.1 p.2 := ⟨(x, y), rfl⟩
  rw [fst, dif_pos h]; exact (pair_inj h.choose_spec).1.symm
@[simp] theorem snd_pair (x y : 𝔐.N) : snd (pair x y) = y := by
  have h : ∃ p : 𝔐.N × 𝔐.N, pair x y = pair p.1 p.2 := ⟨(x, y), rfl⟩
  rw [snd, dif_pos h]; exact (pair_inj h.choose_spec).2.symm
theorem fst_none {s : 𝔐.N} (h : ¬ ∃ x y, s = pair x y) : fst s = 0 := dif_neg fun ⟨_, e⟩ => h ⟨_, _, e⟩
theorem snd_none {s : 𝔐.N} (h : ¬ ∃ x y, s = pair x y) : snd s = 0 := dif_neg fun ⟨_, e⟩ => h ⟨_, _, e⟩
theorem fst_le (s : 𝔐.N) : fst s ≤ s := by
  by_cases h : ∃ x y, s = pair x y
  · obtain ⟨x, y, rfl⟩ := h; rw [fst_pair]; exact fst_le_pair _ _
  · rw [fst_none h]; exact zero_le
theorem snd_le (s : 𝔐.N) : snd s ≤ s := by
  by_cases h : ∃ x y, s = pair x y
  · obtain ⟨x, y, rfl⟩ := h; rw [snd_pair]; exact snd_le_pair _ _
  · rw [snd_none h]; exact zero_le

theorem isPair_iff (s : 𝔐.N) : (∃ x, x < s + 1 ∧ ∃ y, y < s + 1 ∧ s = pair x y) ↔ ∃ x y, s = pair x y :=
  ⟨fun ⟨x, _, y, _, e⟩ => ⟨x, y, e⟩, fun ⟨x, y, e⟩ => ⟨x, (lt_succ_le _ _).mpr (e ▸ fst_le_pair x y), y, (lt_succ_le _ _).mpr (e ▸ snd_le_pair x y), e⟩⟩

theorem Fn0.fst {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => fst (a v) := by
  refine Fn0.app1 (F := WeakBase.fst) ⟨_, .var 0, fun v => fst_le _, ?_⟩ h
  have : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => (∃ y, y < w 1 + 1 ∧ w 1 = RCA0.pair (w 0) y) ∨ (w 0 = 0 ∧ ¬ ∃ x, x < w 1 + 1 ∧ ∃ y, y < w 1 + 1 ∧ w 1 = RCA0.pair x y) := by bdd
  refine this.of_iff fun w => ?_
  change w 0 = WeakBase.fst (w 1) ↔ _
  rw [isPair_iff]
  by_cases c : ∃ x y, w 1 = RCA0.pair x y
  · obtain ⟨x, y, e⟩ := c
    rw [e, fst_pair]
    constructor
    · intro h; exact .inl ⟨y, (lt_succ_le _ _).mpr (snd_le_pair _ _), by rw [h]⟩
    · rintro (⟨y', -, h⟩ | ⟨-, h⟩)
      exacts [(pair_inj h).1.symm, absurd ⟨x, y, rfl⟩ h]
  · rw [fst_none c]
    constructor
    · exact fun h => .inr ⟨h, c⟩
    · rintro (⟨y', -, h⟩ | ⟨h, -⟩)
      exacts [absurd ⟨_, _, h⟩ c, h]

theorem Fn0.snd {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => snd (a v) := by
  refine Fn0.app1 (F := WeakBase.snd) ⟨_, .var 0, fun v => snd_le _, ?_⟩ h
  have : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => (∃ y, y < w 1 + 1 ∧ w 1 = RCA0.pair y (w 0)) ∨ (w 0 = 0 ∧ ¬ ∃ x, x < w 1 + 1 ∧ ∃ y, y < w 1 + 1 ∧ w 1 = RCA0.pair x y) := by bdd
  refine this.of_iff fun w => ?_
  change w 0 = WeakBase.snd (w 1) ↔ _
  rw [isPair_iff]
  by_cases c : ∃ x y, w 1 = RCA0.pair x y
  · obtain ⟨x, y, e⟩ := c
    rw [e, snd_pair]
    constructor
    · intro h; exact .inl ⟨x, (lt_succ_le _ _).mpr (fst_le_pair _ _), by rw [h]⟩
    · rintro (⟨y', -, h⟩ | ⟨-, h⟩)
      exacts [(pair_inj h).2.symm, absurd ⟨x, y, rfl⟩ h]
  · rw [snd_none c]
    constructor
    · exact fun h => .inr ⟨h, c⟩
    · rintro (⟨y', -, h⟩ | ⟨h, -⟩)
      exacts [absurd ⟨_, _, h⟩ c, h]

/-- Division by b + 1. -/
theorem div_ex (a b : 𝔐.N) : ∃ q, q < a + 1 ∧ ∃ r, r < b + 1 ∧ a = q * (b + 1) + r := by
  refine indF (P := fun a => ∃ q, q < a + 1 ∧ ∃ r, r < b + 1 ∧ a = q * (b + 1) + r) (by bdd) ⟨0, (lt_succ_le _ _).mpr le_rfl, 0, (lt_succ_le _ _).mpr zero_le, by ring⟩ ?_ a
  rintro a ⟨q, hq, r, hr, e⟩
  rcases eq_or_lt_of_le ((lt_succ_le _ _).mp hr) with rfl | l
  · exact ⟨q + 1, add_lt_add_left hq 1, 0, (lt_succ_le _ _).mpr zero_le, by rw [e]; ring⟩
  · exact ⟨q, hq.trans ((lt_succ_le _ _).mpr le_rfl), r + 1, add_lt_add_left l 1, by rw [e]; ring⟩

theorem div_unique {b q r q' r' : 𝔐.N} (hr : r < b + 1) (hr' : r' < b + 1) (e : q * (b + 1) + r = q' * (b + 1) + r') : r = r' := by
  have key {q r q' r' : 𝔐.N} (hr' : r' < b + 1) (e : q * (b + 1) + r = q' * (b + 1) + r') : ¬ q' < q := by
    intro l
    obtain ⟨d, rfl⟩ := (lt_iff _ _).mp l
    have : q' * (b + 1) + ((d * (b + 1) + r) + (b + 1)) = q' * (b + 1) + r' := by rw [← e]; ring
    have := RCA0.cancel _ _ _ this
    exact not_lt.mpr (le_of_le_of_eq le_add_self this) hr'
  rcases lt_trichotomy q q' with l | rfl | l
  · exact absurd l (key hr e.symm)
  · exact RCA0.cancel _ _ _ e
  · exact absurd l (key hr' e)

/-- The remainder of a modulo b + 1. -/
noncomputable def rem (a b : 𝔐.N) : 𝔐.N := (div_ex a b).choose_spec.2.choose

theorem rem_lt (a b : 𝔐.N) : rem a b < b + 1 := (div_ex a b).choose_spec.2.choose_spec.1
theorem rem_spec (a b : 𝔐.N) : ∃ q, q < a + 1 ∧ a = q * (b + 1) + rem a b := ⟨_, (div_ex a b).choose_spec.1, (div_ex a b).choose_spec.2.choose_spec.2⟩
theorem rem_eq {a b q r : 𝔐.N} (h : r < b + 1) (e : a = q * (b + 1) + r) : rem a b = r := by
  obtain ⟨q', -, e'⟩ := rem_spec a b
  exact div_unique (rem_lt a b) h (e'.symm.trans e)
theorem rem_le (a b : 𝔐.N) : rem a b ≤ a := by
  obtain ⟨q, -, e⟩ := rem_spec a b
  exact le_of_le_of_eq le_add_self e.symm

theorem Fn0.rem {a b : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) (k : Fn0 b) : Fn0 fun v => rem (a v) (b v) := by
  refine Fn0.app2 (F := WeakBase.rem) ⟨_, .var 0, fun v => rem_le _ _, ?_⟩ h k
  have : Sig0 𝔐 fun w : Fin 3 → 𝔐.N => w 0 < w 2 + 1 ∧ ∃ q, q < w 1 + 1 ∧ w 1 = q * (w 2 + 1) + w 0 := by bdd
  refine this.of_iff fun w => ?_
  change w 0 = WeakBase.rem (w 1) (w 2) ↔ _
  constructor
  · intro e; rw [e]; exact ⟨rem_lt _ _, rem_spec _ _⟩
  · rintro ⟨l, q, -, e⟩; exact (rem_eq l e).symm

/-! ### Congruence modulo c + 1 -/

/-- a and b have the same remainder modulo c + 1. -/
def Cong (c a b : 𝔐.N) : Prop := ∃ x y, a + x * (c + 1) = b + y * (c + 1)

theorem Cong.symm {c x y : 𝔐.N} (h : Cong c x y) : Cong c y x := by obtain ⟨a, b, e⟩ := h; exact ⟨b, a, e.symm⟩
theorem Cong.trans {c x y z : 𝔐.N} (h : Cong c x y) (k : Cong c y z) : Cong c x z := by
  obtain ⟨a, b, e⟩ := h; obtain ⟨a', b', e'⟩ := k
  exact ⟨a + a', b + b', by calc x + (a + a') * (c+1) = (x + a * (c+1)) + a' * (c+1) := by ring
    _ = (y + a' * (c+1)) + b * (c+1) := by rw [e]; ring
    _ = z + (b + b') * (c+1) := by rw [e']; ring⟩
theorem Cong.mul {c x y : 𝔐.N} (h : Cong c x y) (z : 𝔐.N) : Cong c (z * x) (z * y) := by
  obtain ⟨a, b, e⟩ := h
  exact ⟨z * a, z * b, by calc z * x + z * a * (c+1) = z * (x + a * (c+1)) := by ring
    _ = z * y + z * b * (c+1) := by rw [e]; ring⟩
theorem Cong.rem (c x : 𝔐.N) : Cong c x (rem x c) := by
  obtain ⟨q, -, e⟩ := rem_spec x c
  exact ⟨0, q, by nth_rewrite 1 [e]; ring⟩
theorem Cong.of_mul (c x z : 𝔐.N) : Cong c (x + z * (c + 1)) x := ⟨0, z, by ring⟩

theorem cong_iff {c x y : 𝔐.N} : Cong c x y ↔ WeakBase.rem x c = WeakBase.rem y c := by
  constructor
  · intro h
    obtain ⟨a, b, e⟩ := ((Cong.rem c x).symm.trans h).trans (Cong.rem c y)
    exact div_unique (b := c) (rem_lt _ _) (rem_lt _ _) (by rw [add_comm, e, add_comm])
  · intro e; exact (Cong.rem c x).trans (e ▸ (Cong.rem c y).symm)

theorem rem_eq_of_cong {c x r : 𝔐.N} (h : r < c + 1) (k : Cong c x r) : WeakBase.rem x c = r := (cong_iff.mp k).trans (rem_eq (q := 0) h (by ring))

/-- P is invertible modulo c + 1. -/
def Inv (P c : 𝔐.N) : Prop := ∃ u, u < c + 1 ∧ rem (u * P) c = rem 1 c

theorem inv_of {P c u : 𝔐.N} (h : Cong c (u * P) 1) : Inv P c := by
  refine ⟨rem u c, rem_lt _ _, cong_iff.mp (Cong.trans ?_ h)⟩
  rw [mul_comm, mul_comm u]; exact (Cong.rem c u).symm.mul P

theorem Inv.mul {P Q c : 𝔐.N} (h : Inv P c) (k : Inv Q c) : Inv (P * Q) c := by
  obtain ⟨u, -, hu⟩ := h; obtain ⟨v, -, hv⟩ := k
  refine inv_of (u := u * v) ?_
  have a := (cong_iff.mpr hu).mul (v * Q)
  have : u * v * (P * Q) = v * Q * (u * P) := by ring
  rw [this]
  refine a.trans ?_
  rw [mul_one]; exact cong_iff.mpr hv

theorem Fn0.inv {P c : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 P) (k : Fn0 c) : Sig0 𝔐 fun v => Inv (P v) (c v) := by
  refine Sig0.app2 (P := Inv) ?_ h k
  unfold Inv; bdd [Fn0.rem]

/-- The moduli are prime to each other. -/
theorem inv_moduli {b e k d : 𝔐.N} (h : b = e * (d + 1)) : Inv ((k + 1) * b + 1) ((k + d + 1 + 1) * b) := by
  set j := k + d + 1
  set c := (j + 1) * b
  have one : Cong c ((j + 1) * ((k + 1) * b + 1)) (d + 1) := ⟨0, k + 1, by simp only [c, j]; ring⟩
  have two : Cong c (e * (j + 1) * ((j + 1) * ((k + 1) * b + 1))) c := by
    have := one.mul (e * (j + 1))
    have q : e * (j + 1) * (d + 1) = c := by simp only [c]; rw [h]; ring
    rwa [q] at this
  have sq : Cong c (c * c) 1 := ⟨2, c + 1, by ring⟩
  refine inv_of (u := c * (e * (j + 1) * (j + 1))) (Cong.trans ?_ sq)
  have := two.mul c
  have q : c * (e * (j + 1) * ((j + 1) * ((k + 1) * b + 1))) = c * (e * (j + 1) * (j + 1)) * ((k + 1) * b + 1) := by ring
  rwa [q] at this

/-- A number that all numbers 1, …, n divide. -/
theorem common_multiple (n : 𝔐.N) : ∃ b, b ≠ 0 ∧ ∀ i, i < n → ∃ q, q < b + 1 ∧ b = q * (i + 1) := by
  refine induction (fun n => ∃ b, b ≠ 0 ∧ ∀ i, i < n → ∃ q, q < b + 1 ∧ b = q * (i + 1))
    (Sig1.mk (R := fun v b => b ≠ 0 ∧ ∀ i, i < v 0 → ∃ q, q < b + 1 ∧ b = q * (i + 1)) (by bdd)) ⟨1, by simpa using succ_ne_zero (𝔐 := 𝔐) 0, fun i h => absurd h (not_lt_zero i)⟩ ?_ n
  rintro n ⟨b, b0, hb⟩
  have big {q i c : 𝔐.N} (e : c = q * (i + 1)) : q < c + 1 := (lt_succ_le _ _).mpr (by rw [e]; exact (le_iff _ _).mpr ⟨q * i, by ring⟩)
  refine ⟨b * (n + 1), fun e => ?_, fun i hi => ?_⟩
  · rcases zero_or_succ b with h | ⟨c, rfl⟩
    · exact b0 h
    · exact succ_ne_zero (c * (n + 1) + n) (by rw [← e]; ring)
  · rcases (lt_succ _ _).mp hi with h | rfl
    · obtain ⟨q, -, e⟩ := hb i h
      have e : b * (n + 1) = q * (n + 1) * (i + 1) := by rw [e]; ring
      exact ⟨_, big e, e⟩
    · exact ⟨b, big rfl, rfl⟩

/-- **The Chinese remainder theorem in a model of RCA₀.** -/
theorem crt {g : 𝔐.N → 𝔐.N} (hg : Fn0 fun v : Fin 1 → 𝔐.N => g (v 0)) (n B : 𝔐.N) (le : ∀ i, i < n → g i ≤ B) : ∃ a b, ∀ i, i < n → rem a ((i + 1) * b) = g i := by
  obtain ⟨c, c0, hc⟩ := common_multiple n
  let b := c * (B + 1)
  have Bb : B ≤ b := by
    rcases zero_or_succ c with h | ⟨d, h⟩
    · exact absurd h c0
    · exact (le_iff _ _).mpr ⟨d * (B + 1) + 1, by simp only [b]; rw [h]; ring⟩
  have small (i) (hi : i < n) : g i < (i + 1) * b + 1 := (lt_succ_le _ _).mpr ((le i hi).trans (Bb.trans ((le_iff _ _).mpr ⟨i * b, by ring⟩)))
  have cop (k j) (h : k < j) (hj : j < n) : Inv ((k + 1) * b + 1) ((j + 1) * b) := by
    obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h
    obtain ⟨q, -, e⟩ := hc d (lt_of_le_of_lt ((le_iff _ _).mpr ⟨k + 1, by ring⟩) hj)
    exact inv_moduli (e := q * (B + 1)) (by simp only [b]; rw [e]; ring)
  have key : ∀ k, ∃ p, k ≤ n → (∀ i, i < k → rem (fst p) ((i + 1) * b) = g i ∧ ∃ q, q < snd p + 1 ∧ snd p = q * ((i + 1) * b + 1)) ∧ ∀ j, j < n → k ≤ j → Inv (snd p) ((j + 1) * b) := by
    refine induction _ (Sig1.mk (R := fun v p => v 0 ≤ n → (∀ i, i < v 0 → rem (fst p) ((i + 1) * b) = g i ∧ ∃ q, q < snd p + 1 ∧ snd p = q * ((i + 1) * b + 1)) ∧ ∀ j, j < n → v 0 ≤ j → Inv (snd p) ((j + 1) * b))
      (by bdd [Fn0.rem, Fn0.fst, Fn0.snd, Fn0.inv, hg.app1])) ⟨pair 0 1, fun _ => ⟨fun i h => absurd h (not_lt_zero i), fun j _ _ => ?_⟩⟩ ?_
    · rw [snd_pair]; exact inv_of (u := 1) ⟨0, 0, by ring⟩
    · rintro k ⟨p, hp⟩
      by_cases l : k + 1 ≤ n
      swap; · exact ⟨0, fun h => absurd h l⟩
      have kn : k < n := (succ_le _ _).mp l
      obtain ⟨h1, h2⟩ := hp kn.le
      obtain ⟨u, -, hu⟩ := h2 k kn le_rfl
      set m := (k + 1) * b
      refine ⟨pair (fst p + snd p * (u * (g k + fst p * m))) (snd p * (m + 1)), fun _ => ⟨fun i hi => ?_, fun j hj kj => ?_⟩⟩
      · rw [fst_pair, snd_pair]
        rcases (lt_succ _ _).mp hi with h | rfl
        · obtain ⟨e, q, hq, eq⟩ := h1 i h
          refine ⟨?_, q * (m + 1), ?_, by rw [eq]; ring⟩
          · rw [← e]; refine cong_iff.mp ?_
            have : fst p + snd p * (u * (g k + fst p * m)) = fst p + (q * (u * (g k + fst p * m))) * ((i + 1) * b + 1) := by rw [show snd p * (u * (g k + fst p * m)) = q * ((i + 1) * b + 1) * (u * (g k + fst p * m)) from by rw [← eq]]; ring
            rw [this]; exact Cong.of_mul _ _ _
          · refine (lt_succ_le _ _).mpr ?_
            exact mul_le _ _ _ _ ((lt_succ_le _ _).mp hq) le_rfl
        · refine ⟨?_, snd p, ?_, rfl⟩
          · obtain ⟨x, y, e⟩ := cong_iff.mpr hu
            refine rem_eq_of_cong (small i kn) ?_
            refine ⟨x * (g i + fst p * m), y * (g i + fst p * m) + fst p, ?_⟩
            calc fst p + snd p * (u * (g i + fst p * m)) + x * (g i + fst p * m) * (m + 1) = fst p + (u * snd p + x * (m + 1)) * (g i + fst p * m) := by ring
              _ = g i + (y * (g i + fst p * m) + fst p) * (m + 1) := by rw [e]; ring
          · exact (lt_succ_le _ _).mpr ((le_iff _ _).mpr ⟨snd p * m, by ring⟩)
      · rw [snd_pair]
        have kj : k < j := (succ_le _ _).mp kj
        exact (h2 j hj kj.le).mul (cop k j kj hj)
  obtain ⟨p, hp⟩ := key n
  exact ⟨fst p, b, fun i hi => ((hp le_rfl).1 i hi).1⟩

/-! ### Sequences -/

/-- The length. -/
noncomputable def len (s : 𝔐.N) : 𝔐.N := fst s
/-- The entry number i. -/
noncomputable def ent (s i : 𝔐.N) : 𝔐.N := rem (fst (snd s)) ((i + 1) * snd (snd s))

theorem Fn0.len {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => len (a v) := h.fst
theorem Fn0.ent {a b : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) (k : Fn0 b) : Fn0 fun v => ent (a v) (b v) := h.snd.fst.rem ((k.add (.const 1)).mul h.snd.snd)
theorem len_le (s : 𝔐.N) : len s ≤ s := fst_le s
theorem ent_le (s i : 𝔐.N) : ent s i ≤ s := (rem_le _ _).trans ((fst_le _).trans (snd_le _))

/-- Sequences with bounded entries, given by a function with a bounded graph. -/
theorem seq_of_fn {g : 𝔐.N → 𝔐.N} (hg : Fn0 fun v : Fin 1 → 𝔐.N => g (v 0)) (n B : 𝔐.N) (le : ∀ i, i < n → g i ≤ B) : ∃ s, len s = n ∧ ∀ i, i < n → ent s i = g i := by
  obtain ⟨a, b, h⟩ := crt hg n B le
  exact ⟨pair n (pair a b), fst_pair _ _, fun i hi => by rw [ent, snd_pair, fst_pair, snd_pair]; exact h i hi⟩

open Classical in
/-- One more entry. -/
theorem snoc (s n y : 𝔐.N) : ∃ s', len s' = n + 1 ∧ ent s' n = y ∧ ∀ i, i < n → ent s' i = ent s i := by
  obtain ⟨s', h1, h2⟩ := seq_of_fn (g := fun i => if i < n then ent s i else y) (.ite (by bdd) (.ent (.const _) (.var _)) (.const _)) (n + 1) (s + y) (fun i _ => by
    split_ifs
    exacts [(ent_le _ _).trans le_self_add, le_add_self])
  exact ⟨s', h1, by rw [h2 n ((lt_succ_le _ _).mpr le_rfl), if_neg (irrefl n)], fun i hi => by rw [h2 i (hi.trans ((lt_succ_le _ _).mpr le_rfl)), if_pos hi]⟩

/-- s is the least code of its sequence. -/
def IsSeq (s : 𝔐.N) : Prop := ∀ t, t < s → ¬ (len t = len s ∧ ∀ i, i < len s → ent t i = ent s i)

theorem Fn0.isSeq {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Sig0 𝔐 fun v => IsSeq (a v) := by
  refine Sig0.app1 (P := IsSeq) ?_ h
  unfold IsSeq; bdd [Fn0.ent, Fn0.len]

theorem seq_ext {s t : 𝔐.N} (hs : IsSeq s) (ht : IsSeq t) (l : len s = len t) (e : ∀ i, i < len s → ent s i = ent t i) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd ⟨l, fun i hi => e i (l ▸ hi)⟩ (ht s h)
  · exact h
  · exact absurd ⟨l.symm, fun i hi => (e i hi).symm⟩ (hs t h)

/-- Every sequence has a least code. -/
theorem seq_code (s : 𝔐.N) : ∃ t, IsSeq t ∧ len t = len s ∧ ∀ i, i < len s → ent t i = ent s i := by
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := sig_least (P := fun t => len t = len s ∧ ∀ i, i < len s → ent t i = ent s i) (Sig0.sig1 (by bdd [Fn0.ent, Fn0.len])) (a := s) ⟨rfl, fun _ _ => rfl⟩
  exact ⟨t, fun t' h k => h3 t' h ⟨k.1.trans h1, fun i hi => (k.2 i (h1 ▸ hi)).trans (h2 i hi)⟩, h1, h2⟩

/-- **Choice for finitely many numbers**, as one code. The number n of choices may be nonstandard. -/
theorem exists_seq {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (n : 𝔐.N) (t : ∀ i, i < n → ∃ y, R i y) : ∃ s, IsSeq s ∧ len s = n ∧ ∀ i, i < n → R i (ent s i) := by
  have key : ∀ k, ∃ s, k ≤ n → len s = k ∧ ∀ i, i < k → R i (ent s i) := by
    refine induction _ (Sig1.mk (R := fun v s => v 0 ≤ n → len s = v 0 ∧ ∀ i, i < v 0 → R i (ent s i)) (by bdd [h.app2, Fn0.ent, Fn0.len])) ?_ ?_
    · exact ⟨pair 0 0, fun _ => ⟨fst_pair _ _, fun i h => absurd h (not_lt_zero i)⟩⟩
    · rintro k ⟨s, hs⟩
      by_cases l : k + 1 ≤ n
      swap; · exact ⟨0, fun h => absurd h l⟩
      have kn : k < n := (succ_le _ _).mp l
      obtain ⟨y, hy⟩ := t k kn
      obtain ⟨s', h1, h2, h3⟩ := snoc s k y
      refine ⟨s', fun _ => ⟨h1, fun i hi => ?_⟩⟩
      rcases (lt_succ _ _).mp hi with h | rfl
      · rw [h3 i h]; exact (hs kn.le).2 i h
      · rw [h2]; exact hy
  obtain ⟨s, hs⟩ := key n
  obtain ⟨h1, h2⟩ := hs le_rfl
  obtain ⟨t, h3, h4, h5⟩ := seq_code s
  exact ⟨t, h3, h4.trans h1, fun i hi => by rw [h5 i (h1 ▸ hi)]; exact h2 i hi⟩

/-- The sequence of the values of a function. -/
theorem seq_fn {g : 𝔐.N → 𝔐.N} (hg : Fn0 fun v : Fin 1 → 𝔐.N => g (v 0)) (n : 𝔐.N) : ∃ s, IsSeq s ∧ len s = n ∧ ∀ i, i < n → ent s i = g i :=
  exists_seq (R := fun i y => y = g i) (by bdd [hg.app1]) n fun i _ => ⟨g i, rfl⟩

end LogicUnity.CrossRepo.WeakBase
