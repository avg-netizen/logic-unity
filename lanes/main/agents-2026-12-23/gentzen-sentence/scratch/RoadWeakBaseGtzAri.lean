import LogicUnity.CrossRepo.RoadWeakBaseGtzSen

/-!
# WEAK BASE: "PAT has no derivation of the empty sequent" as an arithmetical sentence

`patSent` of `RoadWeakBaseGtzSen` has quantifiers over sets, since it defines functions given by recursion by "there is a set that satisfies the clauses". Here the same statement is written without any set variable: a table for the values that are needed is coded by one number.

* `Ar φ`: the formula φ has no quantifier over sets and no "t ∈ X". `recA`, `relA`: a function and a relation given by their clauses, as formulas without set variables.
* **`patArSent`**, **`ar_pat`**: the sentence, and that it has no set variable; **`tru_patArSent`**: what it says in every model of RCA₀, the same as `patSent`.
* **`pat_ar_prv`**: RCA₀ derives that the two sentences are equivalent. **`eps_patAr_prv`, `nd_patAr_prv`**: RCA₀ derives `epsSent ⟹ patArSent` and `ndSent ⟹ patArSent`.

Not proved: a bound on the quantifiers of `patArSent`. It is arithmetical; that it is of the form Π⁰₁ is not claimed.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Uni RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

/-- **The formula has no set variable**: no quantifier over sets and no "t ∈ X". -/
def Ar {T : ℕ → Type} : {n k : ℕ} → Fml T n k → Bool
  | _, _, .eq _ _ => true
  | _, _, .lt _ _ => true
  | _, _, .mem _ _ => false
  | _, _, .not φ => Ar φ
  | _, _, .and φ ψ => Ar φ && Ar ψ
  | _, _, .all φ => Ar φ
  | _, _, .allS _ => false

noncomputable section

/-! ### Formulas without set variables: the rules -/

theorem ar_sub : ∀ {n k m l : ℕ} (φ : Fml Syn.Tm n k) (σ : Fin n → Syn.Tm m) (τ : Fin k → Fin l), Ar (φ.sub σ τ) = Ar φ
  | _, _, _, _, .eq _ _, _, _ => rfl
  | _, _, _, _, .lt _ _, _, _ => rfl
  | _, _, _, _, .mem _ _, _, _ => rfl
  | _, _, _, _, .not φ, _, _ => ar_sub φ _ _
  | _, _, _, _, .and φ ψ, _, _ => congrArg₂ _ (ar_sub φ _ _) (ar_sub ψ _ _)
  | _, _, _, _, .all φ, _, _ => ar_sub φ _ _
  | _, _, _, _, .allS _, _, _ => rfl

section
variable {n k m l : ℕ} {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
/-- The formula of h has no set variable. -/
def A1 (h : Df P) : Prop := Ar h.φ = true
def A2 (h : DfF F) : Prop := Ar h.d.φ = true
theorem A1.cast {h : Df P} (a : A1 h) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : A1 (h.cast e) := a
theorem A1.not {h : Df P} (a : A1 h) : A1 h.not := a
theorem A1.and {h : Df P} {k : Df Q} (a : A1 h) (b : A1 k) : A1 (h.and k) := Bool.and_eq_true_iff.mpr ⟨a, b⟩
theorem A1.or {h : Df P} {k : Df Q} (a : A1 h) (b : A1 k) : A1 (h.or k) := Bool.and_eq_true_iff.mpr ⟨a, b⟩
theorem A1.imp {h : Df P} {k : Df Q} (a : A1 h) (b : A1 k) : A1 (h.imp k) := Bool.and_eq_true_iff.mpr ⟨a, b⟩
theorem A1.ren {h : Df P} (a : A1 h) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : A1 (h.ren σ τ) := (ar_sub _ _ _).trans a
theorem A1.all {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} {h : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V} (a : A1 h) : A1 (Df.all (R := R) h) := a
theorem A1.ex {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} {h : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V} (a : A1 h) : A1 (Df.ex (R := R) h) := a
theorem A2.up {h : DfF F} (a : A2 h) : A2 h.up := (ar_sub _ _ _).trans a
theorem A2.elim {h : DfF F} (a : A2 h) {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} {r : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V} (b : A1 r) : A1 (h.elim (R := R) r) :=
  Bool.and_eq_true_iff.mpr ⟨a, b⟩
theorem A1.ap1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} {h : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)} (a : A1 h) {ha : DfF F} (b : A2 ha) : A1 (Df.ap1 h ha) := b.elim (a.ren _ _)
theorem A1.ap2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} {h : Df (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1)} (a : A1 h) {ha : DfF F} {hb : DfF G} (b : A2 ha) (c : A2 hb) : A1 (Df.ap2 h ha hb) :=
  b.elim (c.up.elim (a.ren _ _))
theorem A1.ap3 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} {h : Df (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2)} (a : A1 h) {ha : DfF F} {hb : DfF G} {hc : DfF H} (b : A2 ha) (c : A2 hb) (d : A2 hc) :
    A1 (Df.ap3 h ha hb hc) := b.elim (c.up.elim (d.up.up.elim (a.ren _ _)))
theorem A1.ap4 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} {h : Df (n := 4) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3)} (a : A1 h) {ha : DfF F} {hb : DfF G} {hc : DfF H} {hd : DfF K}
    (b : A2 ha) (c : A2 hb) (d : A2 hc) (e : A2 hd) : A1 (Df.ap4 h ha hb hc hd) := b.elim (c.up.elim (d.up.up.elim (e.up.up.up.elim (a.ren _ _))))
theorem A2.var (i : Fin n) : A2 (DfF.var (k := k) i) := by simp [A2, DfF.var, Df.ofX, tr, gr, Ar, Fml.ex]
theorem A2.zero : A2 (DfF.zero (n := n) (k := k)) := by with_unfolding_all rfl
theorem A2.one : A2 (DfF.one (n := n) (k := k)) := by with_unfolding_all rfl
theorem A2.cast {h : DfF F} (a : A2 h) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, F 𝔐 v V = G 𝔐 v V) : A2 (h.cast e) := a
theorem A2.app1 {f : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} {h : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => f 𝔐 (v 0)} (a : A2 h) {ha : DfF F} (b : A2 ha) : A2 (DfF.app1 h ha) := A1.ap2 (P := fun 𝔐 _ y x => y = f 𝔐 x) (h := h.d) a (.var 0) b.up
theorem A2.app2 {f : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} {h : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => f 𝔐 (v 0) (v 1)} (a : A2 h) {ha : DfF F} {hb : DfF G} (b : A2 ha) (c : A2 hb) : A2 (DfF.app2 h ha hb) :=
  A1.ap3 (P := fun 𝔐 _ y x x' => y = f 𝔐 x x') (h := h.d) a (.var 0) b.up c.up
theorem A2.app3 {f : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {h : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => f 𝔐 (v 0) (v 1) (v 2)} (a : A2 h) {ha : DfF F} {hb : DfF G} {hc : DfF H} (b : A2 ha) (c : A2 hb) (d : A2 hc) :
    A2 (DfF.app3 h ha hb hc) := A1.ap4 (P := fun 𝔐 _ y x x' x'' => y = f 𝔐 x x' x'') (h := h.d) a (.var 0) b.up c.up d.up
theorem A2.add {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A2 (h.add l) := .app2 (by unfold A2; decide +kernel) a b
theorem A2.pair {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A2 (h.pair l) := .app2 (by unfold A2; decide +kernel) a b
theorem A2.ent {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A2 (h.ent l) := .app2 (by unfold A2; decide +kernel) a b
theorem A2.fst {h : DfF F} (a : A2 h) : A2 h.fst := .app1 (by unfold A2; decide +kernel) a
theorem A2.snd {h : DfF F} (a : A2 h) : A2 h.snd := .app1 (by unfold A2; decide +kernel) a
theorem A2.pd {h : DfF F} (a : A2 h) : A2 h.pd := .app1 (by unfold A2; decide +kernel) a
theorem A2.cons {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A2 (h.cons l) := (a.pair b).add .one
theorem A2.hd {h : DfF F} (a : A2 h) : A2 h.hd := a.pd.fst
theorem A2.tl {h : DfF F} (a : A2 h) : A2 h.tl := a.pd.snd
theorem A1.eqF {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A1 (Df.eqF h l) := .ap2 (by unfold A1; decide +kernel) a b
theorem A1.ltF {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A1 (Df.ltF h l) := .ap2 (by unfold A1; decide +kernel) a b
theorem A1.leF {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A1 (Df.leF h l) := (A1.ltF b a).not
theorem A1.neF {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A1 (Df.neF h l) := (A1.eqF a b).not
theorem A1.id' {h : Df P} (a : A1 h) : A1 (id h) := a
theorem A2.id' {h : DfF F} (a : A2 h) : A2 (id h) := a
theorem A2.ite {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} {p : Df P} {h : DfF F} {l : DfF G} (c : A1 p) (a : A2 h) (b : A2 l) : A2 (DfF.ite (i := i) p h l) :=
  A1.or (A1.and (c.ren _ _) a) (A1.and (c.ren _ _).not b)
theorem ar_L : ∀ j : ℕ, A2 (dfL (n := n) (k := k) j)
  | 0 => A2.zero
  | j+1 => (ar_L j).add .one
theorem ar_nd (j : ℕ) {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l) : A2 (dfnd j h l) := .cons (ar_L j) (.cons a b)
end

/-- **A function given by its clauses, without a set variable.** T computes F q k x from values F q k' x' with x' < x and k' + x' ≤ k + x. The formula says: some number s codes a table that satisfies the clauses for all k' + x' ≤ k + x, and y is its entry at (k, x). -/
def recA {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x)) (v 0) (v 1) (v 2))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => F 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] q k x, F 𝔐 q k x = T 𝔐 (F 𝔐 q) q k x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' q k x, (∀ k' y, y < x → k' + y ≤ k + x → G k' y = G' k' y) → T 𝔐 G q k x = T 𝔐 G' q k x) :
    DfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) :=
  ⟨(Df.ex (n := 4) (k := 0) (R := fun 𝔐 _ v s _ => (∀ k x, k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3)))
    (.and (.all (R := fun 𝔐 _ v k _ => ∀ x, k + x ≤ v 3 + v 4 → ent (v 0) (pair k x) = T 𝔐 (fun k x => ent (v 0) (pair k x)) (v 2) k x)
      (.all (R := fun 𝔐 _ v x _ => v 0 + x ≤ v 4 + v 5 → ent (v 1) (pair (v 0) x) = T 𝔐 (fun k x => ent (v 1) (pair k x)) (v 3) (v 0) x)
        (.imp (.leF (.add (.var 1) (.var 0)) (.add (.var 5) (.var 6))) (.eqF (.ent (.var 2) (.pair (.var 1) (.var 0))) ⟨h.d.ren (m := 8) (l := 0) ![0, 5, 2, 1, 3] id⟩))))
      (.eqF (.var 1) (.ent (.var 0) (.pair (.var 3) (.var 4)))))).cast fun 𝔐 _ v _ => by
    change (∃ s : 𝔐.N, (∀ k x, k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3))) ↔ v 0 = F 𝔐 (v 1) (v 2) (v 3)
    have f := fn 𝔐
    constructor
    · rintro ⟨s, a, b⟩
      have key : ∀ x k, k + x ≤ v 2 + v 3 → ent s (pair k x) = F 𝔐 (v 1) k x := by
        refine strong2 (R := fun x k => k + x ≤ v 2 + v 3 → ent s (pair k x) = F 𝔐 (v 1) k x) (by rdd [f.app3]) fun x ih k l => ?_
        rw [a k x l, cl]; exact loc 𝔐 _ _ _ _ _ fun k' y hy l' => ih y hy k' (l'.trans l)
      exact b.trans (key _ _ le_rfl)
    · intro e
      have g : Fn fun w : Fin 1 → 𝔐.N => F 𝔐 (v 1) (fst (w 0)) (snd (w 0)) := by rdd [f.app3]
      have E (k x : 𝔐.N) (l : k + x ≤ v 2 + v 3) : ent (mkS (pair 0 (v 2 + v 3 + 1)) fun c => F 𝔐 (v 1) (fst c) (snd c)) (pair k x) = F 𝔐 (v 1) k x := by
        rw [(mkS_spec g _).2.2 _ (pair_lt (by rw [_root_.zero_add]; exact (lt_succ_le _ _).mpr l)), fst_pair, snd_pair]
      refine ⟨mkS (pair 0 (v 2 + v 3 + 1)) fun c => F 𝔐 (v 1) (fst c) (snd c), fun k x l => ?_, by rw [E _ _ le_rfl]; exact e⟩
      rw [E k x l, cl]; exact loc 𝔐 _ _ _ _ _ fun k' y _ l' => (E k' y (l'.trans l)).symm⟩

open Classical in
/-- The same for a relation. -/
def relA {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → 𝔐.N → Prop)
    (h : Df (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x) = 1) (v 0) (v 1) (v 2))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 3 → 𝔐.N => P 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] q k x, P 𝔐 q k x ↔ T 𝔐 (P 𝔐 q) q k x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' q k x, (∀ k' y, y < x → k' + y ≤ k + x → (R k' y ↔ R' k' y)) → (T 𝔐 R q k x ↔ T 𝔐 R' q k x)) :
    Df (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) :=
  (Df.eqF (recA (F := fun 𝔐 _ q k x => if P 𝔐 q k x then 1 else 0) (fun 𝔐 _ G q k x => if T 𝔐 (fun k x => G k x = 1) q k x then 1 else 0) (.ite h .one .zero) (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ q k x => by
      have e (k x : 𝔐.N) : ((if P 𝔐 q k x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 q k x := by by_cases c : P 𝔐 q k x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' q k x l => by simp only [loc 𝔐 (fun k x => G k x = 1) (fun k x => G' k x = 1) q k x fun k' y a b => by rw [l k' y a b]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) (v 1) (v 2) <;> simp [c, one_ne.symm]

/-- The rules, applied to a formula that is put together from known ones; `arr [t, …]` adds rules. -/
syntax "arr" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| arr) => `(tactic| arr [])
  | `(tactic| arr [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact A2.var _
      | with_reducible exact A2.zero
      | with_reducible exact A2.one
      | with_reducible exact ar_L _
      $[| $alts:tactic]*
      | with_reducible apply A2.cons
      | with_reducible apply A2.hd
      | with_reducible apply A2.tl
      | with_reducible apply A2.pd
      | with_reducible apply A2.pair
      | with_reducible apply A2.ent
      | with_reducible apply A2.add
      | with_reducible apply ar_nd
      | with_reducible apply A1.eqF
      | with_reducible apply A1.neF
      | with_reducible apply A1.id'
      | with_reducible apply A2.id'
      | with_reducible apply A1.ltF
      | with_reducible apply A1.leF
      | with_reducible apply A1.and
      | with_reducible apply A1.or
      | with_reducible apply A1.imp
      | with_reducible apply A1.not
      | with_reducible apply A2.ite
      | with_reducible apply A1.ren
      | with_reducible apply A1.cast
      | exact A2.var _
      | apply A2.ite
      | apply A1.or
      | apply A1.and
      | apply A1.all
      | apply A1.ex)
section
variable {T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
theorem ar_recA {h : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x)) (v 0) (v 1) (v 2)} (a : A2 h) {fn cl loc} : A2 (recA (F := F) T h fn cl loc) := by
  have a' : A1 h.d := a
  delta recA A2; dsimp only; change A1 (Df.cast _ _)
  arr
  exact a'.ren _ _
theorem ar_relA {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} {T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    {h : Df (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun k x => ent (v 3) (pair k x) = 1) (v 0) (v 1) (v 2)} (a : A1 h) {sig cl loc} : A1 (relA (P := P) T h sig cl loc) := by
  delta relA; change A1 (Df.cast (Df.eqF _ _) _)
  arr [ar_recA]
end

/-! ### The functions and relations of PAT -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐] {k x y : 𝔐.N}
theorem le_k (h : y < x) : k + y ≤ k + x := add_le_add_right h.le k
theorem le_k1 (x0 : x ≠ 0) (h : y < x) : k + 1 + y ≤ k + x := by rw [add_assoc, add_comm 1 y]; exact add_le_add_right ((succ_le _ _).mpr h) k
end

section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afBin (h : DfF F) : Df fun 𝔐 _ v V => Bin (F 𝔐 v V) := by delta Bin; dfr [dfL]
def afQu (h : DfF F) : Df fun 𝔐 _ v V => Qu (F 𝔐 v V) := by delta Qu; dfr [dfL]
def afLf (h : DfF F) : Df fun 𝔐 _ v V => Lf (F 𝔐 v V) := by delta Lf; dfr [dfL]
def afinsG (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => insG (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := by delta insG; dfr [dfL, dfp1]
def afaxl (h : DfF F) (l : DfF G) (m : DfF H) (o : DfF K) (p : DfF M) : DfF fun 𝔐 _ v V => axl (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) (M 𝔐 v V) := by delta axl; dfr [dfL, dfnd]
variable {h : DfF F} {l : DfF G} {m : DfF H} {o : DfF K} {p : DfF M} (a : A2 h) (b : A2 l) (c : A2 m) (d : A2 o) (e : A2 p)
include a
theorem ar_p1 : A2 (dfp1 h) := a.tl.hd
theorem ar_p2 : A2 (dfp2 h) := a.tl.tl
theorem ar_Bin : A1 (afBin h) := by delta afBin; arr
theorem ar_Qu : A1 (afQu h) := by delta afQu; arr
theorem ar_Lf : A1 (afLf h) := by delta afLf; arr
include b c
theorem ar_ndN : A2 (dfndN h l m) := .cons a (.cons b c)
theorem ar_insG : A2 (afinsG h l m) := by delta afinsG; arr [ar_p1]
include d e
theorem ar_axl : A2 (afaxl h l m o p) := by delta afaxl; arr
end

open Classical in
def aapp : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => app (v 2) (v 0) :=
  recA (F := fun _ _ q _ x => app x q) (fun _ _ G q k x => if x = 0 then q else cons (hd x) (G k (tl x))) (by dfr) (fun _ _ => fn_app.app2 (.var 2) (.var 0)) (fun _ _ q k x => app_ex.choose_spec.2 x q) fun _ _ G G' q k x h => by
    by_cases e : x = 0
    · simp [e]
    · simp only [h _ _ (tl_lt e) (le_k (tl_lt e))]
open Classical in
def ains : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => Gtz.ins (v 0) (v 1) (v 2) :=
  recA (F := fun _ _ q k x => Gtz.ins q k x) (fun _ _ R q k x => if x = 0 then 0 else if Lf (hd x) then insG q k x else if Bin (hd x) then ndN (hd x) (R k (p1 x)) (R k (p2 x)) else if Qu (hd x) then ndN (hd x) (R (k + 1) (p1 x)) 0 else 0)
    (by dfr [afLf, afBin, afQu, afinsG, dfndN, dfp1, dfp2]) (fun _ _ => fn_ins) (fun _ _ q k x => (sub_ex fn_insG fn_ndN).choose_spec.2 q k x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e)), h _ _ (p1_lt e) (le_k1 e (p1_lt e))]
open Classical in
def ang : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => ng (v 2) :=
  recA (F := fun _ _ _ _ x => ng x) (fun _ _ R _ k x => if x = 0 then 0 else if hd x = L 6 then Ne' (p1 x) (p2 x) else if hd x = L 7 then Eq' (p1 x) (p2 x) else
    if hd x = L 8 then Or' (R k (p1 x)) (R k (p2 x)) else if hd x = L 9 then An (R k (p1 x)) (R k (p2 x)) else if hd x = L 10 then Ex' (R k (p1 x)) else if hd x = L 11 then Al (R k (p1 x)) else 0)
    (by dfr [dfL, dfnd, dfp1, dfp2]) (fun _ _ => fn_ng.app1 (.var 2)) (fun _ _ _ _ x => ng_def x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
open Classical in
def arem : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => rem (v 0) (v 2) :=
  recA (F := fun _ _ q _ x => rem q x) (fun _ _ R q k l => if l = 0 then 0 else if hd l = q then R k (tl l) else cons (hd l) (R k (tl l))) (by dfr) (fun _ _ => fn_rem.app2 (.var 0) (.var 2)) (fun _ _ X _ l => rem_def X l) fun _ _ G G' q k l h => by
    by_cases e : l = 0
    · simp [e]
    · simp only [h _ _ (tl_lt e) (le_k (tl_lt e))]
def aMem : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Mem (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Mem q x) (fun _ _ R q k l => l ≠ 0 ∧ (q = hd l ∨ R k (tl l))) (by dfr) (fun _ _ => sig_mem.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => mem_iff) fun _ _ R R' q k l h =>
    and_congr_right fun e => by rw [h _ _ (tl_lt e) (le_k (tl_lt e))]
def aOc : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Oc (v 0) (v 2) :=
  relA (P := fun _ _ q _ x => Oc q x) (fun _ _ R a k x => x ≠ 0 ∧ ((hd x = L 1 ∧ p1 x = a) ∨ (Bin (hd x) ∧ (R k (p1 x) ∨ R k (p2 x))) ∨ (Qu (hd x) ∧ R k (p1 x)))) (by dfr [dfL, afBin, afQu, dfp1, dfp2])
    (fun _ _ => sig_oc.ap2 (.var 0) (.var 2)) (fun _ _ _ _ _ => oc_iff) fun _ _ R R' a k x h => and_congr_right fun e => by rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
def aTm : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Tm (v 1) (v 2) :=
  relA (P := fun _ _ _ k x => Tm k x) (fun _ _ R _ k t => t = cst 0 ∨ t = fv (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ R k (p1 t)) ∨ ((t = Ad (p1 t) (p2 t) ∨ t = Mu (p1 t) (p2 t)) ∧ R k (p1 t) ∧ R k (p2 t))) (by dfr [dfnd, dfp1, dfp2])
    (fun _ _ => sig_tm.ap2 (.var 1) (.var 2)) (fun _ _ _ _ _ => tm_iff) fun _ _ R R' q k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e))]
section
variable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afapp (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => app (F 𝔐 v V) (G 𝔐 v V) := .app3 (F := fun _ _ q _ x => app x q) aapp l .zero h
def afins (h : DfF F) (l : DfF G) (m : DfF H) : DfF fun 𝔐 _ v V => Gtz.ins (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .app3 (F := fun _ _ t k x => Gtz.ins t k x) ains h l m
def afng (h : DfF F) : DfF fun 𝔐 _ v V => ng (F 𝔐 v V) := .app3 (F := fun _ _ _ _ x => ng x) ang .zero .zero h
def afrem (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => rem (F 𝔐 v V) (G 𝔐 v V) := .app3 (F := fun _ _ q _ x => rem q x) arem h .zero l
def afMem (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Mem (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Mem q x) aMem h .zero l
def afOc (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Oc (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ q _ x => Oc q x) aOc h .zero l
def afTm (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Tm (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ _ k x => Tm k x) aTm .zero h l
variable {h : DfF F} {l : DfF G} {m : DfF H} (a : A2 h) (b : A2 l) (c : A2 m)
include a
theorem ar_ng : A2 (afng h) := by
  refine A2.app3 ?_ .zero .zero a
  delta ang; arr [ar_recA, ar_p1, ar_p2]
include b
theorem ar_app : A2 (afapp h l) := by
  refine A2.app3 ?_ b .zero a
  delta aapp; arr [ar_recA]
theorem ar_rem : A2 (afrem h l) := by
  refine A2.app3 ?_ a .zero b
  delta arem; arr [ar_recA]
theorem ar_Mem : A1 (afMem h l) := by
  refine A1.ap3 ?_ a .zero b
  delta aMem; arr [ar_relA]
theorem ar_Oc : A1 (afOc h l) := by
  refine A1.ap3 ?_ a .zero b
  delta aOc; arr [ar_relA, ar_p1, ar_p2, ar_Bin, ar_Qu]
theorem ar_Tm : A1 (afTm h l) := by
  refine A1.ap3 ?_ .zero a b
  delta aTm; arr [ar_relA, ar_p1, ar_p2]
include c
theorem ar_ins : A2 (afins h l m) := by
  refine A2.app3 ?_ a b c
  delta ains; arr [ar_recA, ar_p1, ar_p2, ar_Bin, ar_Qu, ar_Lf, ar_insG, ar_ndN]
end
def aFm : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Fm (v 1) (v 2) :=
  relA (P := fun _ _ _ k x => Fm k x) (fun _ _ R _ k A => ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ Tm k (p1 A) ∧ Tm k (p2 A)) ∨ ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ R k (p1 A) ∧ R k (p2 A)) ∨
      ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ R (k + 1) (p1 A))) (by dfr [afTm, dfnd, dfp1, dfp2])
    (fun _ _ => sig_fm.ap2 (.var 1) (.var 2)) (fun _ _ _ _ _ => fm_iff) fun _ _ R R' q k t h => by
      by_cases e : t = 0
      · subst e; simp [eq_comm (a := (0 : Model.N _))]
      · rw [h _ _ (p1_lt e) (le_k (p1_lt e)), h _ _ (p2_lt e) (le_k (p2_lt e)), h _ _ (p1_lt e) (le_k1 e (p1_lt e))]
open Classical in
def anee : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => nee (v 2) :=
  recA (F := fun _ _ _ _ x => nee x) (fun _ _ R _ k x => if x = 0 then 0 else needT (R k) x) (by delta needT q1 q2 q3 q4 q5; dfr [dfL, dfnd, afaxl, afrem, afapp, afins, afng]) (fun _ _ => fn_nee.app1 (.var 2)) (fun _ _ _ _ x => nee_def x) fun _ _ G G' q k x h => by
      by_cases e : x = 0
      · simp [e]
      · simp only [needT, h _ _ (q4_lt e) (le_k (q4_lt e)), h _ _ (q5_lt e) (le_k (q5_lt e))]
section
variable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def afFm (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => Fm (F 𝔐 v V) (G 𝔐 v V) := .ap3 (P := fun _ _ _ k x => Fm k x) aFm .zero h l
def afnee (h : DfF F) : DfF fun 𝔐 _ v V => nee (F 𝔐 v V) := .app3 (F := fun _ _ _ _ x => nee x) anee .zero .zero h
variable {h : DfF F} {l : DfF G} (a : A2 h) (b : A2 l)
include a
theorem ar_nee : A2 (afnee h) := by
  refine A2.app3 ?_ .zero .zero a
  delta anee; arr [ar_recA, ar_axl, ar_rem, ar_app, ar_ins, ar_ng]
include b
theorem ar_Fm : A1 (afFm h l) := by
  refine A1.ap3 ?_ .zero a b
  delta aFm; arr [ar_relA, ar_p1, ar_p2, ar_Tm]
end
def aFresh : DfS fun _ _ => Fresh := by delta DfS Fresh; dfr [afOc, afMem]
/-- "d is a derivation of PAT", without a set variable. -/
def aDer : Df (n := 3) (k := 0) fun 𝔐 _ v _ => Der (v 2 : 𝔐.N) :=
  relA (P := fun _ _ _ _ x => Der x) (fun 𝔐 _ R _ k x => StepT Fresh nee (R k) x) (by delta StepT Ix dAx dOr dAnd dEx dAl dInd dCut dn q1 q2 q3 q4 q5; dfr [dfL, dfnd, afrem, afins, afng, afTm, afFm, afnee, Df.ap3 aFresh])
    (fun _ _ => sig_der.ap1 (.var 2)) (fun 𝔐 _ _ _ x => der_iff.trans (stepT_congr (S := Fresh) (N := need) (N' := nee) (D := Der) (fun y hy => der_nee hy) x)) fun _ _ R R' q k x h => stepT_loc fun y hy => h _ _ hy (le_k hy)
def aPat : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 :=
  (Df.ex (n := 0) (k := 0) (R := fun 𝔐 _ _ d _ => Der d ∧ nee d = 0) (.and (.ap3 (P := fun _ _ _ _ x => Der x) aDer .zero .zero (.var 0)) (.eqF (afnee (.var 0)) .zero))).not.cast fun 𝔐 _ _ _ =>
    not_congr (exists_congr fun d => and_congr_right fun h => by rw [der_nee h])

theorem ar_Fresh : A1 aFresh := by delta aFresh; arr [ar_Oc, ar_Mem]
theorem ar_Der : A1 aDer := by delta aDer; arr [ar_relA, ar_rem, ar_ins, ar_ng, ar_Tm, ar_Fm, ar_nee, A1.ap3 ar_Fresh]

/-! ### The sentence -/

/-- **No derivation of PAT has the empty end sequent**, as an arithmetical sentence. -/
def patArSent : Sentence := aPat.φ
/-- **`patArSent` has no set variable, free or bound**. -/
theorem ar_pat : Ar patArSent = true := by
  change A1 aPat
  delta aPat; arr [ar_nee, A1.ap3 ar_Der]
/-- Control: the test sees a quantifier over sets, here in the formula for `Mem` of `RoadWeakBaseGtzSen`. -/
theorem ar_dMem : Ar dMem.φ = false := by decide +kernel
/-- **What `patArSent` says in a model of RCA₀.** -/
theorem tru_patArSent (𝔐 : Model.{0}) [RCA0 𝔐] : Syn.Tru 𝔐 patArSent ↔ ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := aPat.tru_iff 𝔐
/-- **RCA₀ derives that the two sentences are equivalent.** -/
theorem pat_ar_prv : Prv RCA (patSent ⟺ patArSent) := (dPat.iff aPat).prv fun _ _ => Iff.rfl
/-- **RCA₀ derives: if no sequence of notations below ε₀ descends, then PAT has no derivation of the empty sequent**, with the arithmetical sentence. -/
theorem eps_patAr_prv : Prv RCA (epsSent ⟹ patArSent) := prv_imp dEps aPat fun _ _ => pat_of_eps
/-- The same from "no sequence of canonical codes descends". -/
theorem nd_patAr_prv : Prv RCA (ndSent ⟹ patArSent) := prv_imp dNd aPat fun _ _ w => pat_of_eps (eps_nd_cod w)
/-- True on ℕ. -/
theorem patArSent_nat : Syn.Tru standard patArSent := (tru_patArSent _).mpr ((tru_patSent _).mp patSent_nat)
end
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ar_pat
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ar_dMem
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.tru_patArSent
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.pat_ar_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.eps_patAr_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.nd_patAr_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.patArSent_nat
