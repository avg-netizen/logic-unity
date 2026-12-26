import LogicUnity.CrossRepo.RoadFoothillStage
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List

/-!
# From the first stage to the stage with parameters: the number of steps

A foothill (lane E, 26 December 2026), on top of `RoadFoothillStage`; nothing on the systems E and I.

Start with the first stage `S₀`, and let `S_{n+1}` be the least point below which every finite tuple has a copy that fixes
its points below `Sₙ`. The supremum of the `Sₙ` is the stage with parameters.

* `Tower.main`: on a well-order (of type at most `ω³·ω`), with one colour and one binary relation, there are points
  `s 0 < s 1 < …` with `Sᵢ ≤ s i`, but no point is a stage with parameters. So no finite number of steps is enough.
* `steps_le`: for colours and `c` partial, weakly increasing functions `f` with `x ≤ f x`, given by `f x ≤ y`, the stage
  with parameters is reached after at most `c` steps from the first stage.
* `par_col`: a weakly increasing collapsing function that is not constant from some point below `σ` on excludes `Par σ`,
  whatever other relations there are.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage

/-- Every finite tuple has a copy below `σ` that fixes its points below `τ`. -/
def Step {M : Type*} [LinearOrder M] (L : Sys M) (τ σ : M) : Prop :=
  ∀ (A : Type) [Finite A] (z : A → M), ∃ w, Same L z w ∧ (∀ a, w a < σ) ∧ ∀ a, z a < τ → w a = z a

/-- **More relations do not help.** Let copies for `L` keep the colour `≥ Ω` and the graph of `ψ`. If `Par L σ`, `Ω < σ`, then
`ψ` is constant from some point below `σ` on. -/
theorem par_col {M : Type*} [LinearOrder M] {L : Sys M} {Ω : M} {ψ : M → M} (mono : ∀ x y, Ω ≤ x → x ≤ y → ψ x ≤ ψ y)
    (low : ∀ x, Ω ≤ x → ψ x < Ω) (keep : ∀ (A : Type) (z w : A → M), Same L z w → Same (col Ω ψ) z w) {σ : M} (hΩ : Ω < σ)
    (h : Par L σ) : ∃ b < σ, Ω ≤ b ∧ ∀ a, b ≤ a → ψ a = ψ b := by
  have key : ∀ a, σ ≤ a → ∃ a' < σ, Ω ≤ a' ∧ ψ a' = ψ a := fun a ha => by
    have oa := hΩ.le.trans ha
    obtain ⟨w, h1, h2, h3⟩ := h Bool (fun b => bif b then a else ψ a)
    have e := ((col_same.1 (keep _ _ _ h1)).2.2 false true).1 ⟨oa, rfl⟩
    exact ⟨w true, h2 _, e.1, e.2.symm.trans (h3 false ((low a oa).trans hΩ))⟩
  obtain ⟨b, bS, ob, e⟩ := key σ le_rfl
  refine ⟨b, bS, ob, fun a hab => le_antisymm ?_ (mono b a ob hab)⟩
  rcases lt_or_ge a σ with l | l
  · exact (mono a σ (ob.trans hab) l.le).trans e.ge
  · obtain ⟨a', h1, h2, h3⟩ := key a l
    exact h3 ▸ (mono a' σ h2 h1.le).trans e.ge

/-! ## A bound for the number of steps -/

section Bound

variable {M : Type*} [LinearOrder M] {L : Sys M} {A B : Type}

/-- `σ` is the next stage after `τ`. -/
def Next (L : Sys M) (τ σ : M) : Prop := Step L τ σ ∧ ∀ ρ, Step L τ ρ → σ ≤ ρ

theorem Step.anti {τ τ' σ : M} (h : Step L τ σ) (l : τ' ≤ τ) : Step L τ' σ := fun A _ z => by
  obtain ⟨w, h1, h2, h3⟩ := h A z; exact ⟨w, h1, h2, fun a ha => h3 a (ha.trans_le l)⟩

/-- Below the next stage there are tuples that force their copies, with parameters below `τ`, to go up. -/
theorem Next.reach {τ σ t : M} (h : Next L τ σ) (ht : t < σ) : ∃ (B : Type) (_ : Finite B) (p : B → M), (∀ b, p b < σ) ∧
    ∀ w, Same L p w → (∀ b, p b < τ → w b = p b) → ∃ b, t ≤ w b := by
  have : ¬ Step L τ t := fun k => absurd (h.2 t k) (not_le.2 ht)
  simp only [Step, not_forall, not_exists, not_and] at this
  obtain ⟨B, hB, z, hz⟩ := this
  obtain ⟨q, h1, h2, h3⟩ := h.1 B z
  refine ⟨B, hB, q, h2, fun w hw hf => ?_⟩
  by_contra c
  push Not at c
  obtain ⟨b, hb, n⟩ := hz w (h1.trans hw) c
  exact n ((hf b (by rw [h3 b hb]; exact hb)).trans (h3 b hb))

/-- Points `≥ σ` have copies below `σ` and above any given `t < σ`. -/
theorem Next.lift {τ σ t : M} (h : Next L τ σ) (ht : t < σ) [Finite A] (y : A → M) (hy : ∀ a, σ ≤ y a) :
    ∃ y', Same L y y' ∧ (∀ a, y' a < σ) ∧ ∀ a, t < y' a := by
  obtain ⟨B, _, p, pS, hp⟩ := h.reach ht
  obtain ⟨w, h1, h2, h3⟩ := h.1 (B ⊕ A) (Sum.elim p y)
  obtain ⟨b, hb⟩ := hp (w ∘ Sum.inl) (h1.comp Sum.inl) fun b hb => h3 (.inl b) hb
  exact ⟨w ∘ Sum.inr, h1.comp Sum.inr, fun a => h2 _, fun a => hb.trans_lt ((h1.1 (.inl b) (.inr a)).1 ((pS b).trans_le (hy a)))⟩

theorem Next.above {τ σ : M} (h : Next L τ σ) [Finite A] (x : A → M) (hx : ∀ a, x a < σ) : ∃ t < σ, ∀ a, x a < t := by
  by_cases hA : Nonempty A
  · obtain ⟨m, hm⟩ := Finite.exists_max x
    obtain ⟨y, -, h2, h3⟩ := h.lift (hx m) (fun _ : Unit => σ) fun _ => le_rfl
    exact ⟨y (), h2 _, fun a => (hm a).trans_lt (h3 ())⟩
  · obtain ⟨w, -, h2, -⟩ := h.1 Unit fun _ => σ
    exact ⟨w (), h2 _, fun a => (hA ⟨a⟩).elim⟩

/-- Colours `P j`, and partial functions `f k` with visible domains `D k`, given by `f k x ≤ y`. The value `⊤` means
that `x` is related to nothing. -/
def pthr {J K : Type} (P : J → M → Prop) (D : K → M → Prop) (f : K → M → WithTop M) : Sys M where
  I := (J ⊕ K) ⊕ K
  ar := Sum.elim (fun _ => 1) (fun _ => 2)
  rel i := match i with
    | .inl (.inl j) => fun v => P j (v (0 : Fin 1))
    | .inl (.inr k) => fun v => D k (v (0 : Fin 1))
    | .inr k => fun v => D k (v (0 : Fin 2)) ∧ f k (v (0 : Fin 2)) ≤ v (1 : Fin 2)

variable {J K : Type} {P : J → M → Prop} {D : K → M → Prop} {f : K → M → WithTop M}

theorem pthr_same {z w : A → M} : Same (pthr P D f) z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ j a, P j (z a) ↔ P j (w a)) ∧
    (∀ k a, D k (z a) ↔ D k (w a)) ∧ ∀ k a b, D k (z a) ∧ f k (z a) ≤ z b ↔ D k (w a) ∧ f k (w a) ≤ w b := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun j a => h (.inl (.inl j)) (fun _ => a), fun j a => h (.inl (.inr j)) (fun _ => a),
    fun k a b => ?_⟩, fun h i v => ?_⟩
  · have := h (.inr k) (fun x : Fin 2 => if x = 0 then a else b)
    simpa [pthr] using this
  · match i with
    | .inl (.inl j) => exact h.1 j (v (0 : Fin 1))
    | .inl (.inr k) => exact h.2.1 k (v (0 : Fin 1))
    | .inr k => exact h.2.2 k (v (0 : Fin 2)) (v (1 : Fin 2))

/-- If a stage is not yet the stage with parameters, some function leads from below it to a point above it. -/
theorem jump [Finite K] (infl : ∀ k x, D k x → (x : WithTop M) ≤ f k x) {τ σ : M} (h : Next (pthr P D f) τ σ)
    (hn : ¬ Par (pthr P D f) σ) : ∃ k q, D k q ∧ q < σ ∧ ∃ v : M, f k q = v ∧ σ ≤ v := by
  classical
  by_contra c
  push Not at c
  refine hn (par_of_split fun A B _ _ x y hx hy => ?_)
  -- a point `t` above `x` and all values of the functions on `x`
  let u : A ⊕ A × K → M := Sum.elim x fun p => if h : D p.2 (x p.1) ∧ ∃ v : M, f p.2 (x p.1) = v then h.2.choose else x p.1
  have hu : ∀ i, u i < σ := by
    rintro (a | ⟨a, k⟩)
    · exact hx a
    · simp only [u, Sum.elim_inr]
      split_ifs with h
      · exact c k _ h.1 (hx a) _ h.2.choose_spec
      · exact hx a
  obtain ⟨t, tS, ht⟩ := h.above u hu
  have xt : ∀ a, x a < t := fun a => ht (.inl a)
  have far : ∀ k a, D k (x a) → f k (x a) = ⊤ ∨ f k (x a) ≤ t := fun k a hD => by
    rcases e : f k (x a) with _ | v
    · exact .inl rfl
    · have hh : D k (x a) ∧ ∃ v : M, f k (x a) = v := ⟨hD, v, e⟩
      have := ht (.inr (a, k))
      simp only [u, Sum.elim_inr, dif_pos hh] at this
      refine .inr ?_
      have e' : hh.2.choose = v := WithTop.coe_injective (hh.2.choose_spec.symm.trans e)
      rw [e'] at this
      exact WithTop.coe_le_coe.2 this.le
  obtain ⟨y', h1, h2, h3⟩ := h.lift tS y hy
  obtain ⟨o, p, d, r⟩ := pthr_same.1 h1
  have ty : ∀ b, t < y b := fun b => tS.trans_le (hy b)
  refine ⟨y', h2, pthr_same.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (a | a) (b | b)
    · exact Iff.rfl
    · exact iff_of_true ((xt a).trans (ty b)) ((xt a).trans (h3 b))
    · exact iff_of_false (not_lt.2 ((xt b).trans (ty a)).le) (not_lt.2 ((xt b).trans (h3 a)).le)
    · exact o a b
  · rintro j (a | a)
    · exact Iff.rfl
    · exact p j a
  · rintro j (a | a)
    · exact Iff.rfl
    · exact d j a
  · rintro k (a | a) (b | b)
    · exact Iff.rfl
    · refine and_congr_right fun hD => ?_
      rcases far k a hD with e | e
      · simp only [Sum.elim_inl] at *; rw [e]; exact iff_of_false (by simp) (by simp)
      · exact iff_of_true (e.trans (WithTop.coe_le_coe.2 (ty b).le)) (e.trans (WithTop.coe_le_coe.2 (h3 b).le))
    · refine iff_of_false (fun h => ?_) (fun h => ?_)
      · exact absurd (WithTop.coe_le_coe.1 ((infl k _ h.1).trans h.2)) (not_le.2 ((xt b).trans (ty a)))
      · exact absurd (WithTop.coe_le_coe.1 ((infl k _ h.1).trans h.2)) (not_le.2 ((xt b).trans (h3 a)))
    · exact r k a b

/-- **The number of steps is at most the number of functions.** Colours without limit, and finitely many functions with
visible domains, weakly increasing on their domains, with `x ≤ f x`, given by `f x ≤ y`. Let `T 0` be the least point and
`T (n+1)` the next stage after `T n`, so that `T 1` is the first stage. With `c` functions, `T (c+1)` is the stage with
parameters. -/
theorem steps_le [Fintype K] (mono : ∀ k x y, D k x → D k y → x ≤ y → f k x ≤ f k y)
    (infl : ∀ k x, D k x → (x : WithTop M) ≤ f k x) (T : ℕ → M) (h0 : ∀ x, T 0 ≤ x)
    (hT : ∀ n, Next (pthr P D f) (T n) (T (n + 1))) : Par (pthr P D f) (T (Fintype.card K + 1)) := by
  have up1 : ∀ n, T n ≤ T (n + 1) := fun n => by
    induction n with
    | zero => exact h0 _
    | succ n ih => exact (hT n).2 _ ((hT (n + 1)).1.anti ih)
  have up : Monotone T := monotone_nat_of_le_succ up1
  have stay : ∀ n, Par (pthr P D f) (T (n + 1)) → Par (pthr P D f) (T (n + 2)) := fun n h => by
    have : T (n + 2) = T (n + 1) := le_antisymm ((hT (n + 1)).2 _ h) (up1 _)
    rw [this]; exact h
  by_contra hc
  have all : ∀ n ≤ Fintype.card K, ¬ Par (pthr P D f) (T (n + 1)) := fun n hn h => hc (by
    have : ∀ d, Par (pthr P D f) (T (n + d + 1)) := fun d => by
      induction d with
      | zero => exact h
      | succ d ih => exact stay _ ih
    have := this (Fintype.card K - n)
    rwa [Nat.add_sub_cancel' hn] at this)
  choose k q hD hq v hv hσ using fun n : Fin (Fintype.card K + 1) => jump infl (hT n) (all n (Nat.lt_succ_iff.1 n.2))
  have inj : ∀ n m, n < m → k n ≠ k m := fun n m nm e => by
    have nm' : (n : ℕ) + 2 ≤ m + 1 := by have := Fin.lt_def.1 nm; omega
    rcases lt_or_ge (q m) (T (n + 1)) with l | l
    · obtain ⟨w, h1, h2, h3⟩ := (hT (n + 1)).1 Bool (fun b => bif b then q m else v m)
      have r := (((pthr_same.1 h1).2.2.2 (k m) true false).1 ⟨hD m, (hv m).le⟩).2
      rw [h3 true l] at r
      simp only [cond_true, hv m, WithTop.coe_le_coe] at r
      exact absurd (r.trans_lt (h2 false)) (not_lt.2 ((up nm').trans (hσ m)))
    · obtain ⟨w, h1, h2, h3⟩ := (hT n).lift (hq n) (fun b : Bool => bif b then q m else v m) (fun b => by
        cases b
        · exact (up (by omega)).trans (hσ m)
        · exact l)
      obtain ⟨d, r⟩ := ((pthr_same.1 h1).2.2.2 (k m) true false).1 ⟨hD m, (hv m).le⟩
      have := (mono (k m) _ _ (e ▸ hD n) d (h3 true).le).trans r
      rw [← e, hv n, WithTop.coe_le_coe] at this
      exact absurd (this.trans_lt (h2 false)) (not_lt.2 (hσ n))
  have : Function.Injective k := fun n m e => by
    rcases lt_trichotomy n m with l | l | l
    · exact absurd e (inj n m l)
    · exact l
    · exact absurd e.symm (inj m n l)
  simpa using Fintype.card_le_of_injective k this

end Bound

namespace Tower

/-- Points: level, side (`false`: parameters, `true`: words), number of the word, place. -/
abbrev Pt := ℕ ×ₗ Bool ×ₗ WithTop ℕ ×ₗ ℕ

def mk (i : ℕ) (s : Bool) (a : WithTop ℕ) (b : ℕ) : Pt := toLex (i, toLex (s, toLex (a, b)))

theorem mk_surj (p : Pt) : ∃ i s a b, p = mk i s a b := ⟨_, _, _, _, rfl⟩

theorem mk_lt {i i' : ℕ} {s s' : Bool} {a a' : WithTop ℕ} {b b' : ℕ} : mk i s a b < mk i' s' a' b' ↔
    i < i' ∨ i = i' ∧ (s < s' ∨ s = s' ∧ (a < a' ∨ a = a' ∧ b < b')) := by
  simp only [mk, Prod.Lex.toLex_lt_toLex]

/-- Every finite list of entries is the word with number `m` for arbitrarily large `m`. An entry is empty, or a place. -/
def word (m : ℕ) : List (Option ℕ) := (Encodable.decode (α := List (Option ℕ)) m.unpair.2).getD []

theorem word_pair (K : ℕ) (l : List (Option ℕ)) : word (Nat.pair K (Encodable.encode l)) = l := by simp [word]

/-- The least point that `p` is related to, if `p` has the colour. -/
def g (p : Pt) : Option Pt :=
  let i := (ofLex p).1
  let q := ofLex (ofLex p).2
  let r := ofLex q.2
  match q.1, r.1 with
  | false, ⊤ => some (mk (i + 1) true 0 0)
  | false, (a : ℕ) => some (mk i true (a.unpair.1 : ℕ) a.unpair.2)
  | true, ⊤ => none
  | true, (m : ℕ) => ((word m).getD r.2 none).map fun j => mk i true (m : ℕ) j

theorem g_ptop (i b : ℕ) : g (mk i false ⊤ b) = some (mk (i + 1) true 0 0) := rfl
theorem g_pfin (i a b : ℕ) : g (mk i false (a : ℕ) b) = some (mk i true (a.unpair.1 : ℕ) a.unpair.2) := rfl
theorem g_wtop (i b : ℕ) : g (mk i true ⊤ b) = none := rfl
theorem g_wfin (i m b : ℕ) : g (mk i true (m : ℕ) b) = ((word m).getD b none).map fun j => mk i true (m : ℕ) j := rfl

/-- One colour, `g p ≠ none`, and one binary relation, `g p ≤ q`. -/
def sys : Sys Pt where
  I := Bool
  ar b := bif b then 1 else 2
  rel b := match b with
    | true => fun v => (g (v (0 : Fin 1))).isSome
    | false => fun v => ∃ t, g (v (0 : Fin 2)) = some t ∧ t ≤ v (1 : Fin 2)

theorem same_iff {A : Type} {z w : A → Pt} : Same sys z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧
    (∀ a, (g (z a)).isSome ↔ (g (w a)).isSome) ∧
    ∀ a b, (∃ t, g (z a) = some t ∧ t ≤ z b) ↔ ∃ t, g (w a) = some t ∧ t ≤ w b := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun a => h true (fun _ => a), fun a b => ?_⟩, fun h i v => ?_⟩
  · have := h false (fun x : Fin 2 => if x = 0 then a else b)
    simpa [sys] using this
  · match i with
    | true => exact h.1 (v (0 : Fin 1))
    | false => exact h.2 (v (0 : Fin 2)) (v (1 : Fin 2))

/-- The end of the words of level `i`. -/
def s (i : ℕ) : Pt := mk i true ⊤ 0

/-- The points below `s i`, except the points `(i, false, ⊤, b)`, that have small numbers. -/
inductive Low (i K : ℕ) : Pt → Prop
  | lev (j : ℕ) (e : Bool) (a : WithTop ℕ) (b : ℕ) (h : j < i) : Low i K (mk j e a b)
  | wrd (e : Bool) (a b : ℕ) (h : a < K) : Low i K (mk i e (a : ℕ) b)

theorem Low.lt {i K : ℕ} {p : Pt} (h : Low i K p) {m : ℕ} (hm : K ≤ m) (b : ℕ) : p < mk i true (m : ℕ) b := by
  cases h with
  | lev j e a b' h => exact mk_lt.2 (.inl h)
  | wrd e a b' h => exact mk_lt.2 (.inr ⟨rfl, by cases e <;> simp; omega⟩)

theorem Low.lt_s {i K : ℕ} {p : Pt} (h : Low i K p) : p < s i :=
  (h.lt le_rfl 0).trans (mk_lt.2 (by simp))

/-- Points `(i, false, ⊤, b)` and `(i, false, c, b)` look the same from low points. -/
theorem Low.top {i K : ℕ} {p : Pt} (h : Low i K p) {c : ℕ} (hc : K ≤ c) (b : ℕ) :
    (p < mk i false ⊤ b ↔ p < mk i false (c : ℕ) b) ∧ (mk i false ⊤ b < p ↔ mk i false (c : ℕ) b < p) := by
  cases h with
  | lev j e a b' h =>
    have := h.ne; have := h.le
    exact ⟨iff_of_true (mk_lt.2 (.inl h)) (mk_lt.2 (.inl h)),
      iff_of_false (not_lt.2 (mk_lt.2 (.inl h)).le) (not_lt.2 (mk_lt.2 (.inl h)).le)⟩
  | wrd e a b' h =>
    cases e
    · have h1 : a < c := by omega
      refine ⟨iff_of_true (mk_lt.2 (by simp)) (mk_lt.2 (by simp [h1])), iff_of_false ?_ ?_⟩
      · exact not_lt.2 (mk_lt.2 (by simp)).le
      · exact not_lt.2 (mk_lt.2 (by simp [h1])).le
    · exact ⟨iff_of_false (not_lt.2 (mk_lt.2 (by simp)).le) (not_lt.2 (mk_lt.2 (by simp)).le),
        iff_of_true (mk_lt.2 (by simp)) (mk_lt.2 (by simp))⟩

theorem Low.g {i K : ℕ} {p t : Pt} (hK : 0 < K) (h : Low i K p) (ht : g p = some t) :
    ∃ j a b, t = mk j true a b ∧ (j < i ∨ j = i ∧ ∃ n : ℕ, n < K ∧ a = n) := by
  cases h with
  | lev j e a b h =>
    induction a using WithTop.recTopCoe with
    | top =>
      cases e
      · rw [g_ptop, Option.some.injEq] at ht
        refine ⟨_, _, _, ht.symm, ?_⟩
        rcases Nat.lt_or_ge (j + 1) i with l | l
        · exact .inl l
        · exact .inr ⟨by omega, 0, hK, rfl⟩
      · rw [g_wtop] at ht; cases ht
    | coe a =>
      cases e
      · replace ht := (g_pfin _ _ _).symm.trans ht; rw [Option.some.injEq] at ht; exact ⟨_, _, _, ht.symm, .inl h⟩
      · replace ht := (g_wfin _ _ _).symm.trans ht; rw [Option.map_eq_some_iff] at ht; obtain ⟨n, -, ht⟩ := ht; exact ⟨_, _, _, ht.symm, .inl h⟩
  | wrd e a b h =>
    cases e
    · replace ht := (g_pfin _ _ _).symm.trans ht; rw [Option.some.injEq] at ht
      exact ⟨_, _, _, ht.symm, .inr ⟨rfl, _, (Nat.unpair_left_le a).trans_lt h, rfl⟩⟩
    · replace ht := (g_wfin _ _ _).symm.trans ht; rw [Option.map_eq_some_iff] at ht; obtain ⟨n, -, ht⟩ := ht
      exact ⟨_, _, _, ht.symm, .inr ⟨rfl, _, h, rfl⟩⟩

theorem high_g {i : ℕ} {p t : Pt} (h : s i ≤ p) (ht : g p = some t) : s i ≤ t := by
  obtain ⟨j, e, a, b, rfl⟩ := mk_surj p
  have ij : i ≤ j := by
    by_contra c; exact absurd (mk_lt.2 (.inl (not_le.1 c))) (not_lt.2 h)
  rcases ij.lt_or_eq with l | rfl
  · refine le_of_lt ?_
    induction a using WithTop.recTopCoe with
    | top =>
      cases e
      · rw [g_ptop, Option.some.injEq] at ht; subst ht; exact mk_lt.2 (.inl (by omega))
      · rw [g_wtop] at ht; cases ht
    | coe a =>
      cases e
      · replace ht := (g_pfin _ _ _).symm.trans ht; rw [Option.some.injEq] at ht; subst ht; exact mk_lt.2 (.inl l)
      · replace ht := (g_wfin _ _ _).symm.trans ht; rw [Option.map_eq_some_iff] at ht; obtain ⟨n, -, ht⟩ := ht; subst ht; exact mk_lt.2 (.inl l)
  · induction a using WithTop.recTopCoe with
    | top =>
      cases e
      · exact absurd (mk_lt.2 (by simp)) (not_lt.2 h)
      · rw [g_wtop] at ht; cases ht
    | coe a =>
      refine absurd (mk_lt.2 ?_) (not_lt.2 h)
      cases e <;> simp

/-- Seen from level `i`, a point is low, or one of the points `(i, false, ⊤, b)`, or `≥ s i`. -/
theorem kinds (i : ℕ) (p : Pt) : ∃ K, ∀ K' ≥ K, Low i K' p ∨ (∃ b, p = mk i false ⊤ b) ∨ s i ≤ p := by
  obtain ⟨j, e, a, b, rfl⟩ := mk_surj p
  rcases lt_trichotomy j i with h | rfl | h
  · exact ⟨0, fun K _ => .inl (.lev _ _ _ _ h)⟩
  · induction a using WithTop.recTopCoe with
    | top =>
      cases e
      · exact ⟨0, fun K _ => .inr (.inl ⟨b, rfl⟩)⟩
      · exact ⟨0, fun K _ => .inr (.inr (not_lt.1 fun l => by simp [s, mk_lt] at l))⟩
    | coe a => exact ⟨a + 1, fun K hK => .inl (.wrd _ _ _ (by omega))⟩
  · exact ⟨0, fun K _ => .inr (.inr (mk_lt.2 (.inl h)).le)⟩

/-- **One step**: every tuple has a copy below `s i` that fixes all of its points below `s i`, except the points
`(i, false, ⊤, b)`. -/
theorem step (i : ℕ) (A : Type) [Finite A] (z : A → Pt) :
    ∃ w, Same sys z w ∧ (∀ a, w a < s i) ∧ ∀ a, z a < s i → (∀ b, z a ≠ mk i false ⊤ b) → w a = z a := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨K, hK⟩ : ∃ K, ∀ a, Low i (K + 1) (z a) ∨ (∃ b, z a = mk i false ⊤ b) ∨ s i ≤ z a := by
    choose K hK using fun a => kinds i (z a)
    exact ⟨Finset.univ.sup K, fun a => hK a _ ((Finset.le_sup (Finset.mem_univ a)).trans (Nat.le_succ _))⟩
  -- the high points and their ranks
  let Y : Finset Pt := (Finset.univ.image z).filter (s i ≤ ·)
  let r : Pt → ℕ := fun p => (Y.filter (· < p)).card
  have rle : ∀ t, ∀ y ∈ Y, (t ≤ y ↔ r t ≤ r y) := fun t y hy => by
    constructor
    · intro h; exact Finset.card_le_card fun x hx => by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans_le h⟩
    · intro h; by_contra c
      refine absurd h (not_le.2 (Finset.card_lt_card ?_))
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans (not_le.1 c)⟩
      · have := hs (Finset.mem_filter.2 ⟨hy, not_le.1 c⟩)
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
  have rlt : ∀ y ∈ Y, ∀ y' ∈ Y, (y < y' ↔ r y < r y') := fun y hy y' _ => by rw [← not_le, ← not_le, rle y' y hy]
  have rY : ∀ y ∈ Y, r y < Y.card := fun y hy => Finset.card_lt_card
    ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.1 (h hy)).2⟩
  let e : ℕ → Option ℕ := fun k => if h : ∃ y ∈ Y, r y = k then (g h.choose).map r else none
  have he : ∀ y ∈ Y, e (r y) = (g y).map r := fun y hy => by
    have h : ∃ y' ∈ Y, r y' = r y := ⟨y, hy, rfl⟩
    have : h.choose = y := le_antisymm ((rle _ _ hy).2 h.choose_spec.2.le) ((rle _ _ h.choose_spec.1).2 h.choose_spec.2.ge)
    simp only [e, dif_pos h, this]
  let l := (List.range Y.card).map e
  let m := Nat.pair (K + 1) (Encodable.encode l)
  have Km : K + 1 ≤ m := Nat.left_le_pair _ _
  have hw : ∀ y ∈ Y, (word m).getD (r y) none = (g y).map r := fun y hy => by
    rw [word_pair, ← he y hy]; simp [l, List.getD_eq_getElem?_getD, rY y hy]
  let c := Nat.pair m (r (mk (i + 1) true 0 0))
  have mc : m ≤ c := Nat.left_le_pair _ _
  let φ : Pt → Pt := fun p => if s i ≤ p then mk i true (m : ℕ) (r p) else
    if p = mk i false ⊤ (ofLex (ofLex (ofLex p).2).2).2 then mk i false (c : ℕ) (ofLex (ofLex (ofLex p).2).2).2 else p
  have φh : ∀ p, s i ≤ p → φ p = mk i true (m : ℕ) (r p) := fun p h => if_pos h
  have φt : ∀ b, φ (mk i false ⊤ b) = mk i false (c : ℕ) b := fun b => by
    have : ¬ s i ≤ mk i false ⊤ b := not_le.2 (mk_lt.2 (by simp))
    simp only [φ, if_neg this]; exact if_pos rfl
  have φl : ∀ p, ¬ s i ≤ p → (∀ b, p ≠ mk i false ⊤ b) → φ p = p := fun p h h' => by
    simp only [φ, if_neg h]; exact if_neg (h' _)
  have Ym : ∀ a, s i ≤ z a → z a ∈ Y := fun a h => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩, h⟩
  have φw : ∀ p, Low i (K + 1) p → φ p = p := fun p h => φl p (not_le.2 h.lt_s) fun b e => by
    subst e
    exact absurd ((h.top le_rfl b).2.2 (mk_lt.2 (by simp))) (lt_irrefl _)
  have Tlt : ∀ (a : WithTop ℕ) b x, mk i false a b < mk i true (m : ℕ) x := fun a b x => mk_lt.2 (by simp)
  have Ts : ∀ b, mk i false ⊤ b < s i := fun b => mk_lt.2 (by simp)
  refine ⟨φ ∘ z, same_iff.2 ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩, fun a => ?_, fun a h1 h2 => φl _ (not_le.2 h1) h2⟩
  · simp only [Function.comp]
    rcases hK a with ha | ⟨x, ha⟩ | ha <;> rcases hK b with hb | ⟨y, hb⟩ | hb
    · rw [φw _ ha, φw _ hb]
    · rw [φw _ ha, hb, φt]; exact (ha.top (Km.trans mc) y).1
    · rw [φw _ ha, φh _ hb]; exact iff_of_true (ha.lt_s.trans_le hb) (ha.lt Km _)
    · rw [φw _ hb, ha, φt]; exact (hb.top (Km.trans mc) x).2
    · rw [ha, hb, φt, φt, mk_lt, mk_lt]; simp
    · rw [ha, φt, φh _ hb]; exact iff_of_true ((Ts _).trans_le hb) (Tlt _ _ _)
    · rw [φw _ hb, φh _ ha]; exact iff_of_false (not_lt.2 (hb.lt_s.le.trans ha)) (not_lt.2 (hb.lt Km _).le)
    · rw [hb, φt, φh _ ha]; exact iff_of_false (not_lt.2 ((Ts _).le.trans ha)) (not_lt.2 (Tlt _ _ _).le)
    · rw [φh _ ha, φh _ hb, rlt _ (Ym a ha) _ (Ym b hb), mk_lt]; simp
  · simp only [Function.comp]
    rcases hK a with ha | ⟨x, ha⟩ | ha
    · rw [φw _ ha]
    · rw [ha, φt, g_ptop, g_pfin]; simp
    · rw [φh _ ha, g_wfin, hw _ (Ym a ha)]; simp
  · simp only [Function.comp]
    -- the pictures of points that are not high are not above the new word
    have nh : ∀ x, ¬ s i ≤ z b → ¬ mk i true (m : ℕ) x ≤ φ (z b) := fun x h => by
      rcases hK b with hb | ⟨y, hb⟩ | hb
      · rw [φw _ hb]; exact not_le.2 (hb.lt Km _)
      · rw [hb, φt]; exact not_le.2 (Tlt _ _ _)
      · exact absurd hb h
    rcases hK a with ha | ⟨x, ha⟩ | ha
    · rw [φw _ ha]
      refine exists_congr fun t => and_congr_right fun ht => ?_
      obtain ⟨j, u, v, rfl, h⟩ := ha.g K.succ_pos ht
      rcases hK b with hb | ⟨y, hb⟩ | hb
      · rw [φw _ hb]
      · rw [hb, φt, ← not_lt, ← not_lt, mk_lt, mk_lt]
        rcases h with h | ⟨rfl, -⟩
        · have := h.ne'; have := h.le; simp [this, h.ne']
        · simp
      · rw [φh _ hb]
        have l : mk j true u v < mk i true (m : ℕ) (r (z b)) := mk_lt.2 <| by
          rcases h with h | ⟨rfl, n, hn, rfl⟩
          · exact .inl h
          · exact .inr ⟨rfl, .inr ⟨rfl, .inl (WithTop.coe_lt_coe.2 (hn.trans_le Km))⟩⟩
        refine iff_of_true (le_trans (le_of_lt (mk_lt.2 ?_)) hb) l.le
        rcases h with h | ⟨rfl, n, hn, rfl⟩
        · exact .inl h
        · simp
    · have e : g (φ (z a)) = some (mk i true (m : ℕ) (r (mk (i + 1) true 0 0))) := by
        rw [ha, φt, g_pfin]; simp [c]
      rw [e, ha, g_ptop]
      simp only [Option.some.injEq, exists_eq_left']
      by_cases hb : s i ≤ z b
      · rw [φh _ hb, rle _ _ (Ym b hb), ← not_lt, ← not_lt, mk_lt]; simp
      · refine iff_of_false (fun h => hb (le_trans (le_of_lt (mk_lt.2 ?_)) h)) (nh _ hb)
        simp
    · rw [φh _ ha, g_wfin, hw _ (Ym a ha)]
      rcases e : g (z a) with _ | t
      · simp
      · simp only [Option.map_some, Option.some.injEq, exists_eq_left']
        by_cases hb : s i ≤ z b
        · rw [φh _ hb, rle _ _ (Ym b hb), ← not_lt, ← not_lt, mk_lt]; simp
        · exact iff_of_false (fun h => hb ((high_g ha e).trans h)) (nh _ hb)
  · simp only [Function.comp]
    rcases hK a with ha | ⟨x, ha⟩ | ha
    · rw [φw _ ha]; exact ha.lt_s
    · rw [ha, φt]; exact mk_lt.2 (by simp)
    · rw [φh _ ha]; exact mk_lt.2 (by simp)

theorem s_lt {i j : ℕ} (h : i < j) : s i < s j := mk_lt.2 (.inl h)

/-- A stage with parameters lies above the parameters of each level. -/
theorem par_gt {σ : Pt} (h : Par sys σ) (i : ℕ) : mk i false ⊤ 0 < σ := by
  induction i with
  | zero =>
    obtain ⟨w, h1, h2⟩ := h.first Unit (fun _ => s 0)
    have e := (same_iff.1 h1).2.1 ()
    simp only [s, g_wtop, Option.isSome_none, Bool.false_eq_true, false_iff] at e
    refine lt_trans ?_ (h2 ())
    obtain ⟨j, u, a, b, hw⟩ := mk_surj (w ())
    rw [hw] at e ⊢
    cases u
    · refine absurd ?_ e
      induction a using WithTop.recTopCoe <;> simp [g_ptop, g_pfin]
    · rcases Nat.eq_zero_or_pos j with rfl | l
      · exact mk_lt.2 (by simp)
      · exact mk_lt.2 (.inl l)
  | succ i ih =>
    obtain ⟨w, h1, h2, h3⟩ := h Bool (fun b => bif b then mk i false ⊤ 0 else mk (i + 1) true 0 0)
    have e := ((same_iff.1 h1).2.2 true false).1 ⟨_, g_ptop _ _, le_rfl⟩
    rw [h3 true ih] at e
    obtain ⟨t, ht, l⟩ := e
    rw [cond_true, g_ptop, Option.some.injEq] at ht
    subst ht
    exact ((mk_lt.2 (by simp)).trans_le l).trans (h2 false)

/-- **No finite number of steps is enough.** Every tuple has a copy below `s 0`; every tuple has a copy below `s (i+1)` that
fixes its points below `s i`; so the `i`-th stage is at most `s i`. But no point is a stage with parameters. -/
theorem main : First sys (s 0) ∧ (∀ i, s i < s (i + 1)) ∧ (∀ i, Step sys (s i) (s (i + 1))) ∧ ∀ σ, ¬ Par sys σ := by
  refine ⟨fun A _ z => ?_, fun i => s_lt (Nat.lt_succ_self i), fun i A _ z => ?_, fun σ h => ?_⟩
  · obtain ⟨w, h1, h2, -⟩ := step 0 A z; exact ⟨w, h1, h2⟩
  · obtain ⟨w, h1, h2, h3⟩ := step (i + 1) A z
    refine ⟨w, h1, h2, fun a ha => h3 a (ha.trans (s_lt (Nat.lt_succ_self i))) fun b e => ?_⟩
    rw [e] at ha
    exact absurd (ha.trans (mk_lt.2 (.inl (Nat.lt_succ_self i)))) (lt_irrefl (mk (i + 1) false ⊤ b))
  · obtain ⟨j, e, a, b, rfl⟩ := mk_surj σ
    exact absurd ((par_gt h (j + 1)).trans (mk_lt.2 (.inl (Nat.lt_succ_self j)))) (lt_irrefl _)

end Tower

end LogicUnity.CrossRepo.RoadFoothillStage
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.par_col
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Tower.main
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.steps_le
