import LogicUnity.CrossRepo.RoadWeakBaseClosRec

/-!
# WEAK BASE, finite objects: recursion on codes in every model of RCA₀

* `Sig0.of_delta`: a formula that is Σ⁰₁ and Π⁰₁ is a bounded formula with one more set as parameter. So the bounded formulas with set parameters are the Δ⁰₁ formulas.
* `Fn F`: the graph of F is such a formula. These are the functions of the model, with any number of arguments. They may be put into formulas (`Sig0.fn`) and into each other (`Fn.comp`). The tactic `rdd` proves
  the side conditions.
* `mkS B g`: the code of the sequence g 0, …, g (B-1), as a function of the model (`Fn.mkS`).
* **`rec_size`: recursion on codes.** F x = h x (the values F y for y < b x with μ y < μ x), for any functions μ, b, h of the model. `rec_cov`: the case of all smaller codes. `rec_unique`.
  This is Lemma R′ of the paper proof (`finite-proof-second/PROOF.md`), with sets S x = {y < b x : μ y < μ x}.
* `strong2`, `strong3`: strong induction for "for all z, (for all w,) R x z w".
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem Sig1.substF {P : (Fin n → 𝔐.N) → Prop} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn0 (σ i)) (k : Sig1 𝔐 P) : Sig1 𝔐 fun v => P fun i => σ i v := by
  obtain ⟨θ, b, e⟩ := k
  exact ⟨_, b.substF (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h j).up_pre]), fun v => (e _).trans Iff.rfl⟩
theorem Sig1.not {P : (Fin n → 𝔐.N) → Prop} (k : Sig1 𝔐 P) : Pi1 𝔐 fun v => ¬ P v := by
  obtain ⟨θ, b, e⟩ := k
  exact ⟨_, b.not, fun v => (not_congr (e v)).trans not_exists⟩
theorem Pi1.not {P : (Fin n → 𝔐.N) → Prop} (k : Pi1 𝔐 P) : Sig1 𝔐 fun v => ¬ P v := by
  obtain ⟨θ, b, e⟩ := k
  exact ⟨_, b.not, fun v => (not_congr (e v)).trans not_forall⟩
theorem Pi1.substF {P : (Fin n → 𝔐.N) → Prop} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn0 (σ i)) (k : Pi1 𝔐 P) : Pi1 𝔐 fun v => P fun i => σ i v :=
  (k.not.substF h).not.of_iff fun _ => not_not.symm

/-- **A formula that is Σ⁰₁ and Π⁰₁ is a bounded formula with one more set as a parameter**, by Δ⁰₁ comprehension. -/
theorem Sig0.of_delta {P : (Fin n → 𝔐.N) → Prop} (h : Sig1 𝔐 P) (k : Pi1 𝔐 P) : Sig0 𝔐 P := by
  have S : {c : 𝔐.N | P (tdec n c)} ∈ 𝔐.sets := comprehension (fun c => P (tdec n c))
    (h.substF (σ := fun i (w : Fin 1 → 𝔐.N) => tdec n (w 0) i) fun i => fn0_tdec (.var 0) i) (k.substF (σ := fun i (w : Fin 1 → 𝔐.N) => tdec n (w 0) i) fun i => fn0_tdec (.var 0) i)
  refine (Fn0.memF S (fn0_tcode (fun i v => v i) fun i => .var i)).of_iff fun v => ?_
  change _ ↔ P (tdec n (tcode n v))
  rw [tdec_tcode]

omit [RCA0 𝔐] in
theorem Sig0.fin : ∀ {k : ℕ} {Q : Fin k → (Fin n → 𝔐.N) → Prop}, (∀ i, Sig0 𝔐 (Q i)) → Sig0 𝔐 fun v => ∀ i, Q i v
  | 0, _, _ => (Sig0.eq (.const 0) (.const 0)).of_iff fun _ => iff_of_true (fun i => i.elim0) rfl
  | k+1, _, h => ((h 0).and (Sig0.fin fun i : Fin k => h i.succ)).of_iff fun _ => Fin.forall_fin_succ

/-! ### Functions of the model -/

/-- F is a function of the model: its graph is a bounded formula with set parameters. -/
structure Fn (F : (Fin n → 𝔐.N) → 𝔐.N) : Prop where
  graph : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => w 0 = F fun i => w i.succ

theorem Fn0.fn {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 F) : Fn F := ⟨h.choose_spec.2.2⟩

/-- **Functions of the model may be put into formulas.** -/
theorem Sig0.fn {P : (Fin n → 𝔐.N) → Prop} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn (σ i)) (k : Sig0 𝔐 P) : Sig0 𝔐 fun v => P fun i => σ i v := by
  have a : Sig0 𝔐 fun w : Fin (m+1) → 𝔐.N => ∀ i, tdec n (w 0) i = σ i fun l => w l.succ := Sig0.fin fun i =>
    ((h i).graph.substF (σ := fun j (w : Fin (m+1) → 𝔐.N) => (Fin.cons (tdec n (w 0) i) (fun l => w l.succ) : Fin (m+1) → 𝔐.N) j)
      fun j => by refine Fin.cases ?_ (fun l => ?_) j; exacts [fn0_tdec (.var 0) i, .var l.succ]).of_iff fun _ => Iff.rfl
  have b : Sig0 𝔐 fun w : Fin (m+1) → 𝔐.N => P (tdec n (w 0)) := k.substF (σ := fun i w => tdec n (w 0) i) fun i => fn0_tdec (.var 0) i
  refine Sig0.of_delta ((Sig1.mk (R := fun v c => (∀ i, tdec n c i = σ i v) ∧ P (tdec n c)) (a.and b)).of_iff fun v => ?_)
    ((Pi1.mk (R := fun v c => (∀ i, tdec n c i = σ i v) → P (tdec n c)) (a.imp b)).of_iff fun v => ?_)
  · constructor
    · exact fun h => ⟨tcode n fun i => σ i v, by rw [tdec_tcode]; exact ⟨fun _ => rfl, h⟩⟩
    · rintro ⟨c, e, h⟩; rwa [show tdec n c = fun i => σ i v from funext e] at h
  · constructor
    · intro h c e; rwa [show tdec n c = fun i => σ i v from funext e]
    · intro h; have := h (tcode n fun i => σ i v); rw [tdec_tcode] at this; exact this fun _ => rfl

theorem Fn.var (i : Fin n) : Fn (𝔐 := 𝔐) fun v => v i := (Fn0.var i).fn
theorem Fn.const (a : 𝔐.N) : Fn (n := n) fun _ => a := (Fn0.const a).fn
theorem Fn.up {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) : Fn fun w : Fin (n+1) → 𝔐.N => F fun i => w i.succ := ⟨Sig0.consTwo (R := fun v x => x = F v) h.graph⟩

theorem Fn.comp {F : (Fin n → 𝔐.N) → 𝔐.N} (k : Fn F) {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn (σ i)) : Fn fun v => F fun i => σ i v :=
  ⟨(Sig0.fn (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h j).up]) k.graph).of_iff fun _ => Iff.rfl⟩

/-- A value of a function in place of a variable. -/
theorem Fn.elim {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => R v (F v) :=
  (Sig0.fn (σ := fun i (v : Fin n → 𝔐.N) => (Fin.cons (F v) v : Fin (n+1) → 𝔐.N) i) (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [h, .var j]) k).of_iff fun _ => Iff.rfl

theorem Fn.app1 {F : 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) {a : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) : Fn fun v => F (a v) := k.comp (σ := fun _ => a) fun _ => ha
theorem Fn.app2 {F : 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) : Fn fun v => F (a v) (b v) :=
  k.comp (σ := ![a, b]) (by intro i; fin_cases i; exacts [ha, hb])
theorem Fn.app3 {F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) {a b c : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) : Fn fun v => F (a v) (b v) (c v) :=
  k.comp (σ := ![a, b, c]) (by intro i; fin_cases i; exacts [ha, hb, hc])
theorem Fn.app4 {F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (k : Fn fun v : Fin 4 → 𝔐.N => F (v 0) (v 1) (v 2) (v 3)) {a b c d : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) :
    Fn fun v => F (a v) (b v) (c v) (d v) := k.comp (σ := ![a, b, c, d]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd])
theorem Sig0.ap1 {P : 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) {a : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) : Sig0 𝔐 fun v => P (a v) := k.fn (σ := fun _ => a) fun _ => ha
theorem Sig0.ap2 {P : 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) {a b : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) : Sig0 𝔐 fun v => P (a v) (b v) :=
  k.fn (σ := ![a, b]) (by intro i; fin_cases i; exacts [ha, hb])
theorem Sig0.ap3 {P : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P (v 0) (v 1) (v 2)) {a b c : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) := k.fn (σ := ![a, b, c]) (by intro i; fin_cases i; exacts [ha, hb, hc])

namespace Fn
variable {F G : (Fin n → 𝔐.N) → 𝔐.N}
theorem add (h : Fn F) (k : Fn G) : Fn fun v => F v + G v := Fn.app2 (F := fun x y => x + y) (Fn0.add (.var 0) (.var 1)).fn h k
theorem mul (h : Fn F) (k : Fn G) : Fn fun v => F v * G v := Fn.app2 (F := fun x y => x * y) (Fn0.mul (.var 0) (.var 1)).fn h k
theorem pair (h : Fn F) (k : Fn G) : Fn fun v => RCA0.pair (F v) (G v) := Fn.app2 (F := RCA0.pair) (Fn0.pair (.var 0) (.var 1)).fn h k
theorem fst (h : Fn F) : Fn fun v => fst (F v) := Fn.app1 (F := WeakBase.fst) (Fn0.fst (.var 0)).fn h
theorem snd (h : Fn F) : Fn fun v => snd (F v) := Fn.app1 (F := WeakBase.snd) (Fn0.snd (.var 0)).fn h
theorem len (h : Fn F) : Fn fun v => len (F v) := h.fst
theorem ent (h : Fn F) (k : Fn G) : Fn fun v => ent (F v) (G v) := Fn.app2 (F := WeakBase.ent) (Fn0.ent (.var 0) (.var 1)).fn h k
theorem isSeq (h : Fn F) : Sig0 𝔐 fun v => IsSeq (F v) := Sig0.ap1 (P := IsSeq) (Fn0.isSeq (.var 0)) h
theorem eqF (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => F v = G v := Sig0.ap2 (P := fun x y => x = y) (.eq (.var 0) (.var 1)) h k
theorem ltF (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => F v < G v := Sig0.ap2 (P := fun x y => x < y) (.lt (.var 0) (.var 1)) h k
theorem leF (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => F v ≤ G v := Sig0.ap2 (P := fun x y => x ≤ y) (.le (.var 0) (.var 1)) h k
theorem memF {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (h : Fn F) : Sig0 𝔐 fun v => F v ∈ X := Sig0.ap1 (P := fun x => x ∈ X) (.mem hX (.var 0)) h
theorem allF (h : Fn F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∀ x, x < F v → R v x :=
  h.elim (R := fun v y => ∀ x, x < y → R v x) (.all (R := fun w x => R (fun i => w i.succ) x) (.var 0) k.consTwo)
theorem exF (h : Fn F) {R : (Fin n → 𝔐.N) → 𝔐.N → Prop} (k : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun v => ∃ x, x < F v ∧ R v x :=
  h.elim (R := fun v y => ∃ x, x < y ∧ R v x) (.ex (R := fun w x => R (fun i => w i.succ) x) (.var 0) k.consTwo)

/-- The definition by cases. -/
theorem ite {P : (Fin n → 𝔐.N) → Prop} [∀ v, Decidable (P v)] (p : Sig0 𝔐 P) (h : Fn F) (k : Fn G) : Fn fun v => if P v then F v else G v := by
  refine ⟨((p.up.imp h.graph).and (p.up.not.imp k.graph)).of_iff fun w => ?_⟩
  split_ifs with c <;> simp [c]

/-- A function with a Σ⁰₁ graph. -/
theorem of_sig1 (h : Sig1 𝔐 fun w : Fin (n+1) → 𝔐.N => w 0 = F fun i => w i.succ) : Fn F := by
  refine ⟨Sig0.of_delta h ?_⟩
  obtain ⟨θ, b, e⟩ := h
  refine (Pi1.mk (R := fun (w : Fin (n+1) → 𝔐.N) p => θ (Fin.cons (WeakBase.fst p) (Fin.cons (WeakBase.snd p) fun i => w i.succ)) → WeakBase.snd p = w 0) (.imp ?_ ?_)).of_iff fun w => ?_
  · refine (b.substF (σ := fun i (w : Fin (n+2) → 𝔐.N) => (Fin.cons (WeakBase.fst (w 0)) (Fin.cons (WeakBase.snd (w 0)) fun i => w i.succ.succ) : Fin (n+2) → 𝔐.N) i) fun i => ?_).of_iff fun _ => Iff.rfl
    exact Fin.cases (.fst (.var 0)) (fun i => Fin.cases (.snd (.var 0)) (fun j => .var j.succ.succ) i) i
  · exact Fn0.eqF (.snd (.var 0)) (.var 1)
  · constructor
    · intro h p t
      have := (e (Fin.cons (WeakBase.snd p) fun i => w i.succ)).mpr ⟨_, t⟩
      exact this.trans h.symm
    · intro h
      obtain ⟨c, hc⟩ := (e (Fin.cons (F fun i => w i.succ) fun i => w i.succ)).mp rfl
      have := h (RCA0.pair c (F fun i => w i.succ))
      rw [fst_pair, snd_pair] at this
      exact (this hc).symm
end Fn

/-- Proves that a formula is bounded, or a function a function of the model. Facts about new functions and relations are given as arguments. -/
syntax "rdd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| rdd) => `(tactic| rdd [])
  | `(tactic| rdd [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| apply $t)
    `(tactic| repeat' first
      | assumption
      | exact Fn.var _
      | exact Fn.const _
      $[| $alts:tactic]*
      | apply Fn.pair
      | apply Fn.add
      | apply Fn.mul
      | apply Fn.ite
      | apply Fn.eqF
      | apply Fn.ltF
      | apply Fn.leF
      | apply Sig0.and
      | apply Sig0.or
      | apply Sig0.iff
      | apply Fn.allF
      | apply Fn.exF
      | apply Sig0.not
      | apply Sig0.imp
      | apply Fn.memF
      | apply Fn.fst
      | apply Fn.snd
      | apply Fn.isSeq
      | apply Fn.len
      | apply Fn.ent)

/-! ### The number before -/

open Classical in
/-- The number before x; 0 for 0. -/
noncomputable def pd (x : 𝔐.N) : 𝔐.N := if h : ∃ y, x = y + 1 then h.choose else 0
@[simp] theorem pd_succ (y : 𝔐.N) : pd (y + 1) = y := by
  have h : ∃ z, y + 1 = z + 1 := ⟨y, rfl⟩
  simp only [pd, dif_pos h]; exact (succ_inj _ _ h.choose_spec).symm
@[simp] theorem pd_zero : pd (0 : 𝔐.N) = 0 := dif_neg fun ⟨y, h⟩ => succ_ne_zero y h.symm
theorem pd_add {x : 𝔐.N} (h : x ≠ 0) : pd x + 1 = x := by obtain ⟨y, rfl⟩ := (zero_or_succ x).resolve_left h; rw [pd_succ]
theorem pd_lt {x : 𝔐.N} (h : x ≠ 0) : pd x < x := (lt_succ_self _).trans_eq (pd_add h)
theorem fn_pd : Fn fun v : Fin 1 → 𝔐.N => pd (v 0) := by
  have : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => w 1 = w 0 + 1 ∨ w 1 = 0 ∧ w 0 = 0 := by rdd
  refine ⟨this.of_iff fun w => ?_⟩
  change w 0 = pd (w 1) ↔ _
  rcases zero_or_succ (w 1) with e | ⟨y, e⟩
  · rw [e, pd_zero]; exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h.symm (succ_ne_zero _)) fun h => h.2⟩
  · rw [e, pd_succ]; exact ⟨fun h => .inl (by rw [h]), fun h => h.elim (fun h => (succ_inj _ _ h).symm) fun h => absurd h.1 (succ_ne_zero _)⟩

/-! ### Sequences of values -/

theorem exists_mkS {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (B : 𝔐.N) : ∃ s, IsSeq s ∧ len s = B ∧ ∀ i, i < B → ent s i = g i :=
  exists_seq (R := fun i y => y = g i) (by rdd [hg.app1]) B fun i _ => ⟨g i, rfl⟩

open Classical in
/-- Some number with P, 0 if there is none. -/
noncomputable def theOne (P : 𝔐.N → Prop) : 𝔐.N := if h : ∃ s, P s then h.choose else 0
/-- The code of the sequence g 0, …, g (B-1). -/
noncomputable def mkS (B : 𝔐.N) (g : 𝔐.N → 𝔐.N) : 𝔐.N := theOne fun s => IsSeq s ∧ len s = B ∧ ∀ i, i < B → ent s i = g i

theorem mkS_spec {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (B : 𝔐.N) : IsSeq (mkS B g) ∧ len (mkS B g) = B ∧ ∀ i, i < B → ent (mkS B g) i = g i := by
  have h := exists_mkS hg B
  rw [mkS, theOne, dif_pos h]; exact h.choose_spec
theorem mkS_iff {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) {B s : 𝔐.N} : s = mkS B g ↔ IsSeq s ∧ len s = B ∧ ∀ i, i < B → ent s i = g i := by
  obtain ⟨h1, h2, h3⟩ := mkS_spec hg B
  constructor
  · rintro rfl; exact ⟨h1, h2, h3⟩
  · rintro ⟨k1, k2, k3⟩; exact seq_ext k1 h1 (k2.trans h2.symm) fun i hi => (k3 i (k2 ▸ hi)).trans (h3 i (k2 ▸ hi)).symm
theorem mkS_congr {B : 𝔐.N} {g g' : 𝔐.N → 𝔐.N} (h : ∀ i, i < B → g i = g' i) : mkS B g = mkS B g' := by
  refine congrArg theOne (funext fun s => propext (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i hi => ?_))
  rw [h i hi]

/-- **The sequence of values is a function of the bound and the parameters.** -/
theorem Fn.mkS {B : (Fin n → 𝔐.N) → 𝔐.N} (hB : Fn B) {g : (Fin n → 𝔐.N) → 𝔐.N → 𝔐.N} (hg : Fn fun w : Fin (n+1) → 𝔐.N => g (fun i => w i.succ) (w 0)) : Fn fun v => mkS (B v) (g v) := by
  have one (v : Fin n → 𝔐.N) : Fn fun w : Fin 1 → 𝔐.N => g v (w 0) :=
    (hg.comp (σ := fun i (w : Fin 1 → 𝔐.N) => (Fin.cons (w 0) v : Fin (n+1) → 𝔐.N) i) fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, .const _])
  have hg' : Fn fun w : Fin (n+2) → 𝔐.N => g (fun i => w i.succ.succ) (w 0) :=
    (hg.comp (σ := fun i (w : Fin (n+2) → 𝔐.N) => (Fin.cons (w 0) (fun j => w j.succ.succ) : Fin (n+1) → 𝔐.N) i) fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, .var _])
  have : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => IsSeq (w 0) ∧ WeakBase.len (w 0) = B (fun i => w i.succ) ∧ ∀ i, i < B (fun i => w i.succ) → WeakBase.ent (w 0) i = g (fun i => w i.succ) i := by
    refine .and (Fn.isSeq (.var 0)) (.and (Fn.eqF (.len (.var 0)) hB.up) (Fn.allF hB.up (Fn.eqF (.ent (.var 1) (.var 0)) hg')))
  exact ⟨this.of_iff fun w => mkS_iff (one _)⟩

/-! ### Induction with parameters -/

theorem strong1 {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (s : ∀ x, (∀ y, y < x → R y) → R x) (x : 𝔐.N) : R x := pi_strong h.pi1 s x
theorem strong2 {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (s : ∀ x, (∀ y, y < x → ∀ z, R y z) → ∀ z, R x z) : ∀ x z, R x z :=
  pi_strong (Pi1.mk (R := fun v z => R (v 0) z) (by rdd [h.ap2])) s
theorem strong3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (s : ∀ x, (∀ y, y < x → ∀ z w, R y z w) → ∀ z w, R x z w) : ∀ x z w, R x z w :=
  pi_strong ((Pi1.mk (R := fun v p => R (v 0) (fst p) (snd p)) (by rdd [h.ap3])).of_iff fun _ => ⟨fun h _ => h _ _, fun h z w => by have := h (pair z w); rwa [fst_pair, snd_pair] at this⟩) s

/-! ### Recursion on codes -/

section
variable {μ b : 𝔐.N → 𝔐.N} {h : 𝔐.N → 𝔐.N → 𝔐.N}

open Classical in
/-- The values used at x. -/
noncomputable def low (μ b F : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := mkS (b x) fun y => if μ y < μ x then F y else 0

theorem low_congr {F F' : 𝔐.N → 𝔐.N} {x : 𝔐.N} (e : ∀ y, y < b x → μ y < μ x → F y = F' y) : low μ b F x = low μ b F' x :=
  mkS_congr fun y hy => by split_ifs with c; exacts [e y hy c, rfl]

theorem ent_low {F : 𝔐.N → 𝔐.N} (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) {x y : 𝔐.N} (l : y < b x) (k : μ y < μ x) : ent (low μ b F x) y = F y := by
  rw [low, (mkS_spec (by rdd [hμ.app1, hF.app1]) _).2.2 y l, if_pos k]

theorem rec_unique {F F' : 𝔐.N → 𝔐.N} (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (hF' : Fn fun v : Fin 1 → 𝔐.N => F' (v 0))
    (e : ∀ x, F x = h x (low μ b F x)) (e' : ∀ x, F' x = h x (low μ b F' x)) (x : 𝔐.N) : F x = F' x := by
  refine strong2 (R := fun k x => μ x = k → F x = F' x) (by rdd [hμ.app1, hF.app1, hF'.app1]) ?_ (μ x) x rfl
  rintro k ih x rfl
  rw [e, e', low_congr fun y _ l => ih _ l y rfl]

open Classical in
/-- **Recursion on codes in a model of RCA₀.** -/
theorem rec_size (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hb : Fn fun v : Fin 1 → 𝔐.N => b (v 0)) (hh : Fn fun v : Fin 2 → 𝔐.N => h (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = h x (low μ b F x) := by
  -- a table: the entry 0 says "no value", the entry v+1 says "the value is v"
  let g (c x : 𝔐.N) : 𝔐.N := low μ b (fun y => pd (ent c y)) x
  have hg : Fn fun v : Fin 2 → 𝔐.N => g (v 0) (v 1) := Fn.mkS (g := fun v y => if μ y < μ (v 1) then pd (ent (v 0) y) else 0) (by rdd [hb.app1]) (by rdd [hμ.app1, fn_pd.app1])
  let Good (c : 𝔐.N) : Prop := ∀ y, y < len c → ent c y ≠ 0 → (∀ z, z < b y → μ z < μ y → z < len c ∧ ent c z ≠ 0) ∧ ent c y = h y (g c y) + 1
  have hG : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Good (v 0) := by simp only [Good, ne_eq]; rdd [hμ.app1, hb.app1, hh.app2, hg.app2]
  have agree {c c' : 𝔐.N} (hc : Good c) (hc' : Good c') : ∀ k x, μ x = k → x < len c → x < len c' → ent c x ≠ 0 → ent c' x ≠ 0 → ent c x = ent c' x := by
    refine strong2 (R := fun k x => μ x = k → x < len c → x < len c' → ent c x ≠ 0 → ent c' x ≠ 0 → ent c x = ent c' x) (by simp only [ne_eq]; rdd [hμ.app1]) ?_
    rintro k ih x rfl l l' n n'
    obtain ⟨d, e⟩ := hc x l n
    obtain ⟨d', e'⟩ := hc' x l' n'
    rw [e, e']
    congr 2
    exact low_congr fun y hy hm => by rw [ih _ hm y rfl (d y hy hm).1 (d' y hy hm).1 (d y hy hm).2 (d' y hy hm).2]
  have total (x : 𝔐.N) : ∃ c, Good c ∧ x < len c ∧ ent c x ≠ 0 := by
    -- bounds for all arguments that are reached
    obtain ⟨_, β, b0, bs⟩ := rec_ex (R := fun _ B B' => B ≤ B' ∧ ∀ y, y < B → b y ≤ B') (by rdd [hb.app1]) (P := fun _ => (0 : 𝔐.N) = 0) (by rdd) (a := x + 1) rfl fun _ B _ => by
      obtain ⟨C, hC⟩ := bounding (R := fun y z => z = b y) (Sig0.sig1 (by rdd [hb.app1])) B fun y _ => ⟨_, rfl⟩
      exact ⟨B + C, rfl, le_self_add, fun y hy => by obtain ⟨z, l, rfl⟩ := hC y hy; exact l.le.trans le_add_self⟩
    let N := μ x + 1
    have mono (i : 𝔐.N) : ∀ d, β.val i ≤ β.val (i + d) := by
      refine pi_induction ((Pi1.mk (R := fun v p => pair i (fst p) ∈ _ → pair (i + v 0) (snd p) ∈ _ → fst p ≤ snd p) (by have := β.mem; rdd)).of_iff fun v => ?_) (by rw [RCA0.add_zero]) fun d h => ?_
      · exact ⟨fun h p k k' => by rwa [β.val_eq.mpr k, β.val_eq.mpr k'] at h, fun h => by have := h (pair (β.val i) (β.val (i + v 0))); rw [fst_pair, snd_pair] at this; exact this (β.pair_val _) (β.pair_val _)⟩
      · rw [← add_assoc]; exact h.trans (bs _).2.1
    have key : ∀ k, ∃ c, k ≤ N → Good c ∧ len c = β.val N ∧ ∀ y, y < len c → ∀ d, d < N + 1 → d + k = N → y < β.val d → μ y < k → ent c y ≠ 0 := by
      have hβ : Fn fun v : Fin 1 → 𝔐.N => β.val (v 0) := ⟨(IsFun.graph β (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
      refine induction _ (Sig1.mk (R := fun v c => v 0 ≤ N → Good c ∧ len c = β.val N ∧ ∀ y, y < len c → ∀ d, d < N + 1 → d + v 0 = N → y < β.val d → μ y < v 0 → ent c y ≠ 0) ?_) ?_ ?_
      · simp only [ne_eq]; rdd [hG.ap1, hβ.app1, hμ.app1]
      · obtain ⟨c, -, h2, h3⟩ := exists_mkS (𝔐 := 𝔐) (g := fun _ => 0) (.const 0) (β.val N)
        exact ⟨c, fun _ => ⟨fun y hy n => absurd (h3 y (h2 ▸ hy)) n, h2, fun y _ d _ _ _ l => absurd l (not_lt_zero _)⟩⟩
      · rintro k ⟨c, hc⟩
        by_cases kN : k + 1 ≤ N
        swap; · exact ⟨0, fun h => absurd h kN⟩
        obtain ⟨gc, lc, fc⟩ := hc (le_self_add.trans kN)
        obtain ⟨m, hm⟩ := (le_iff _ _).mp kN
        have hm : m + (k + 1) = N := by rw [hm, add_comm]
        have mN : m + 1 ≤ N := by rw [← hm]; exact add_le_add_right le_add_self _
        obtain ⟨c', -, l', e'⟩ := exists_mkS (g := fun y => if y < β.val m ∧ μ y < k + 1 then h y (g c y) + 1 else ent c y) (by rdd [hμ.app1, hh.app2, hg.app2]) (β.val N)
        have lm : β.val (m + 1) ≤ β.val N := by obtain ⟨d, hd⟩ := (le_iff _ _).mp mN; rw [hd]; exact mono _ d
        -- the new table keeps the old values
        have old (y) (hy : y < β.val N) (n : ent c y ≠ 0) : ent c' y = ent c y := by
          rw [e' y hy]
          split_ifs
          · exact (gc y (lc ▸ hy) n).2.symm
          · rfl
        have deps (y) (hy : y < β.val m) (hk : μ y < k + 1) (z) (hz : z < b y) (l : μ z < μ y) : z < len c ∧ ent c z ≠ 0 := by
          have z1 : z < β.val (m + 1) := hz.trans_le ((bs m).2.2 y hy)
          have z2 : z < len c := lc ▸ z1.trans_le lm
          exact ⟨z2, fc z z2 (m + 1) ((lt_succ_le _ _).mpr mN) (by rw [← hm]; ring) z1 (l.trans_le ((lt_succ_le _ _).mp hk))⟩
        refine ⟨c', fun _ => ⟨fun y hy n => ?_, l', fun y hy d _ hd yd hk => ?_⟩⟩
        · rw [l'] at hy
          have D : (∀ z, z < b y → μ z < μ y → z < len c ∧ ent c z ≠ 0) ∧ ent c' y = h y (g c y) + 1 := by
            by_cases q : y < β.val m ∧ μ y < k + 1
            · exact ⟨deps y q.1 q.2, by rw [e' y hy]; exact if_pos q⟩
            · have e : ent c' y = ent c y := by rw [e' y hy]; exact if_neg q
              rw [e] at n ⊢; exact gc y (lc ▸ hy) n
          refine ⟨fun z hz l => ?_, ?_⟩
          · obtain ⟨z1, z2⟩ := D.1 z hz l
            rw [lc] at z1
            exact ⟨l' ▸ z1, by rw [old z z1 z2]; exact z2⟩
          · rw [D.2]; congr 2
            exact low_congr fun z hz l => by obtain ⟨z1, z2⟩ := D.1 z hz l; rw [old z (lc ▸ z1) z2]
        · obtain rfl : d = m := RCA0.cancel (k + 1) _ _ (by rw [add_comm, hd, add_comm, hm])
          rw [e' y (l' ▸ hy)]; rw [if_pos ⟨yd, hk⟩]; exact succ_ne_zero _
    obtain ⟨c, hc⟩ := key N
    obtain ⟨h1, h2, h3⟩ := hc le_rfl
    have x0 : x < β.val 0 := by rw [b0]; exact lt_succ_self x
    have xl : x < len c := by rw [h2]; have := mono 0 N; rw [zero_add] at this; exact x0.trans_le this
    exact ⟨c, h1, xl, h3 x xl 0 ((lt_succ_le _ _).mpr zero_le) (zero_add _) x0 (lt_succ_self _)⟩
  choose T t1 t2 t3 using total
  let F (x : 𝔐.N) : 𝔐.N := pd (ent (T x) x)
  have val {c x : 𝔐.N} (hc : Good c) (l : x < len c) (n : ent c x ≠ 0) : ent c x = F x + 1 := by
    rw [agree hc (t1 x) _ x rfl l (t2 x) n (t3 x)]
    obtain ⟨y, hy⟩ := (zero_or_succ (ent (T x) x)).resolve_left (t3 x)
    simp only [F]; rw [hy, pd_succ]
  have hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0) := by
    refine Fn.of_sig1 ((Sig1.mk (R := fun w c => Good c ∧ w 1 < len c ∧ ent c (w 1) = w 0 + 1) (by rdd [hG.ap1])).of_iff fun w => ?_)
    change w 0 = F (w 1) ↔ _
    constructor
    · intro e; exact ⟨T (w 1), t1 _, t2 _, by rw [e]; exact val (t1 _) (t2 _) (t3 _)⟩
    · rintro ⟨c, h1, h2, h3⟩
      exact succ_inj _ _ (h3.symm.trans (val h1 h2 (h3 ▸ succ_ne_zero _)))
  refine ⟨F, hF, fun x => succ_inj _ _ ?_⟩
  obtain ⟨d, e⟩ := t1 x x (t2 x) (t3 x)
  rw [← val (t1 x) (t2 x) (t3 x), e]
  congr 2
  exact low_congr fun y hy l => by rw [val (t1 x) (d y hy l).1 (d y hy l).2, pd_succ]

/-- **Recursion on all smaller codes.** -/
theorem rec_cov (hh : Fn fun v : Fin 2 → 𝔐.N => h (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = h x (mkS x F) := by
  obtain ⟨F, hF, e⟩ := rec_size (μ := fun x => x) (b := fun x => x) (by rdd) (by rdd) hh
  exact ⟨F, hF, fun x => by rw [e x]; exact congrArg _ (mkS_congr fun y hy => by beta_reduce; rw [if_pos hy])⟩
/-- **Recursion on two arguments**, with all values at arguments with a smaller sum. -/
theorem rec_sum {H : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 3 → 𝔐.N => H (v 0) (v 1) (v 2)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ x y, ∃ s, F x y = H x y s ∧ ∀ x' y', x' + y' < x + y → ent s (pair x' y') = F x' y' := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun p s => H (fst p) (snd p) s) (by rdd [hH.app3])
  refine ⟨fun x y => F (pair x y), by rdd [hF.app1], fun x y => ⟨mkS (pair x y) F, ?_, fun x' y' l => (mkS_spec hF _).2.2 _ (pair_lt l)⟩⟩
  beta_reduce; rw [e, fst_pair, snd_pair]
end

end LogicUnity.CrossRepo.WeakBase

#print axioms LogicUnity.CrossRepo.WeakBase.rec_size
