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

end
end LogicUnity.CrossRepo.WeakBase.Gtz
