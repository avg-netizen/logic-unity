import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Sum.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# Term systems over a linear order: where to test well-foundedness

A `Sys`tem has a set T of constructors with finite arities. A term over a linear order X is a constructor t with a strictly increasing tuple of `ar t` elements of X. The terms over X are linearly
ordered, and the order is respected by all strictly increasing maps X → Y. (These are Girard's predilators, given by their traces.) When is the system well-founded over every well-order X?

* `wf_iff_up`: finitely many constructors. The system is well-founded over every well-order if and only if raising a block of neighbouring arguments (above all their old values) always raises the
  term. This is a finite test: one comparison for each constructor and each block of its argument places.
* `wf_of_test`: finitely many constructors, arities at most k ≥ 1. It is enough to test X = ω + (k - 1), that is `ℕ ⊕ₗ Fin (k - 1)`.
* `Pair`: this cannot be replaced by ω. One constructor with two arguments, `(x, y) < (x', y')` if y < y', or y = y' and x > x': well-founded over ω, not over ω + 1.
* `wf_of_test_bounded`: any number of constructors, arities at most k. It is enough to test X = ω·k, that is `Fin k ×ₗ ℕ`.

Without a bound on the arities no countable X is enough (known; Girard).
-/

namespace LogicUnity.FoothillSystems

/-- A term over X. -/
structure Tm {T : Type} (ar : T → ℕ) (X : Type) [LinearOrder X] where
  t : T
  v : Fin (ar t) → X
  sm : StrictMono v

section main
variable {T : Type} {ar : T → ℕ}

def Tm.map {X Y : Type} [LinearOrder X] [LinearOrder Y] (f : X → Y) (hf : StrictMono f) (p : Tm ar X) : Tm ar Y := ⟨p.t, f ∘ p.v, hf.comp p.sm⟩

/-- A system: a linear order on the terms over each X, respected by strictly increasing maps. -/
structure Sys {T : Type} (ar : T → ℕ) where
  lt : ∀ (X : Type) [LinearOrder X], Tm ar X → Tm ar X → Prop
  nat : ∀ (X Y : Type) [LinearOrder X] [LinearOrder Y] (f : X → Y) (hf : StrictMono f) (p q : Tm ar X), lt X p q ↔ lt Y (p.map f hf) (q.map f hf)
  tr : ∀ (X : Type) [LinearOrder X] (p q r : Tm ar X), lt X p q → lt X q r → lt X p r
  irr : ∀ (X : Type) [LinearOrder X] (p : Tm ar X), ¬ lt X p p
  tot : ∀ (X : Type) [LinearOrder X] (p q : Tm ar X), lt X p q ∨ p = q ∨ lt X q p

/-- The system over X is well-founded. -/
def Sys.Wf (D : Sys ar) (X : Type) [LinearOrder X] : Prop := WellFounded (D.lt X)

/-- An infinite descending sequence. -/
def Desc {α : Type*} (r : α → α → Prop) (f : ℕ → α) : Prop := ∀ m n, m < n → r (f n) (f m)
theorem not_wf_of {α : Type*} {r : α → α → Prop} {f : ℕ → α} (h : Desc r f) : ¬ WellFounded r := fun w => by
  obtain ⟨_, ⟨n, rfl⟩, m⟩ := w.has_min (Set.range f) ⟨_, 0, rfl⟩
  exact m _ ⟨n + 1, rfl⟩ (h n (n + 1) (Nat.lt_succ_self n))
theorem exists_desc {α : Type*} {r : α → α → Prop} (tr : ∀ a b c, r a b → r b c → r a c) (h : ¬ WellFounded r) : ∃ f, Desc r f := by
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at h
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun m n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hf m
  | succ n _ ih => exact tr _ _ _ (hf n) ih
theorem Desc.sub {α : Type*} {r : α → α → Prop} {f : ℕ → α} (h : Desc r f) (g : ℕ ↪o ℕ) : Desc r (f ∘ g) := fun m n hn => h _ _ (g.strictMono hn)

/-! ### 1. Bounded arities -/

/-- k increasing sequences together have type at most ω·k. -/
theorem pack {Y : Type} [LinearOrder Y] {k : ℕ} (v : Fin k → ℕ → WithBot Y) (hv : ∀ i, Monotone (v i)) (hs : ∀ y : Y, ∃ i n, v i n = y) : ∃ φ : Y → Fin k ×ₗ ℕ, StrictMono φ := by
  classical
  let B : Y → Finset (Fin k) := fun y => Finset.univ.filter fun i => ∀ n, v i n < y
  have mB : ∀ {i y}, i ∈ B y ↔ ∀ n, v i n < y := by simp [B]
  have Bm : ∀ {y z : Y}, y ≤ z → B y ⊆ B z := fun h i hi => mB.2 fun n => (mB.1 hi n).trans_le (WithBot.coe_le_coe.2 h)
  have c1 : ∀ y, (B y).card < k := fun y => by
    obtain ⟨i, n, e⟩ := hs y
    have : B y ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => by have := mB.1 (h ▸ Finset.mem_univ i : i ∈ B y) n; rw [e] at this; exact lt_irrefl _ this
    simpa using Finset.card_lt_card this
  let N : Y → Set Y := fun y => {z | z < y ∧ (B z).card = (B y).card}
  have fN : ∀ y, (N y).Finite := fun y => by
    have : ∀ i, {z : Y | z ∈ N y ∧ ∃ n, v i n = z}.Finite := fun i => by
      by_cases hi : i ∈ B y
      · refine Set.finite_empty.subset fun z ⟨⟨h1, h2⟩, n, e⟩ => ?_
        have : i ∈ B z := (Finset.eq_of_subset_of_card_le (Bm h1.le) h2.ge) ▸ hi
        have := mB.1 this n; rw [e] at this; exact lt_irrefl _ this
      · rw [mB] at hi; push Not at hi
        obtain ⟨m, hm⟩ := hi
        refine (((Set.finite_lt_nat m).image (v i)).preimage (f := ((↑) : Y → WithBot Y)) WithBot.coe_injective.injOn).subset fun z ⟨⟨h1, _⟩, n, e⟩ => ⟨n, ?_, e⟩
        by_contra c
        have := (hm.trans (hv i (not_lt.1 c))); rw [e] at this
        exact (WithBot.coe_le_coe.1 this).not_gt h1
    exact (Set.finite_iUnion this).subset fun z hz => by obtain ⟨i, n, e⟩ := hs z; exact Set.mem_iUnion.2 ⟨i, hz, n, e⟩
  refine ⟨fun y => toLex (⟨(B y).card, c1 y⟩, (N y).ncard), fun y z h => ?_⟩
  rw [Prod.Lex.toLex_lt_toLex]
  rcases (Finset.card_le_card (Bm h.le)).lt_or_eq with l | e
  · exact .inl l
  · refine .inr ⟨Fin.ext e, Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1.trans h, hx.2.trans e⟩, fun c => ?_⟩ (fN z)⟩
    exact lt_irrefl y (c ⟨h, e⟩).1

/-- **Bounded arities: test over ω·k.** -/
theorem wf_of_test_bounded (D : Sys ar) {k : ℕ} (hk : ∀ t, ar t ≤ k) (h : D.Wf (Fin k ×ₗ ℕ)) (X : Type) [LinearOrder X] [WellFoundedLT X] : D.Wf X := by
  classical
  by_contra c
  obtain ⟨f, hf⟩ := exists_desc (D.tr X) c
  let w : ℕ → Fin k → WithBot X := fun n i => if hi : i.1 < ar (f n).t then ((f n).v ⟨i, hi⟩ : WithBot X) else ⊥
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin k → WithBot X)).exists_monotone_subseq w
  let Y : Type := {x : X // ∃ n i, (f (g n)).v i = x}
  have wv : ∀ n (i : Fin (ar (f n).t)), w n ⟨i, i.2.trans_le (hk _)⟩ = ((f n).v i : WithBot X) := fun n i => by simp [w]
  let w' : Fin k → ℕ → WithBot Y := fun i n => if hi : i.1 < ar (f (g n)).t then ((⟨(f (g n)).v ⟨i, hi⟩, n, _, rfl⟩ : Y) : WithBot Y) else ⊥
  have ww : ∀ i n, (w' i n).map Subtype.val = w (g n) i := fun i n => by
    by_cases hi : i.1 < ar (f (g n)).t <;> simp [w', w, hi]
  have sv : StrictMono (Subtype.val : Y → X) := fun _ _ h => h
  obtain ⟨φ, hφ⟩ := pack w' (fun i m n hn => by
      have := hg m n hn i
      rw [← ww, ← ww] at this
      cases h1 : w' i m with
      | bot => exact bot_le
      | coe a =>
        cases h2 : w' i n with
        | bot => rw [h1, h2] at this; exact absurd this (by simp)
        | coe b => rw [h1, h2, WithBot.map_coe, WithBot.map_coe] at this; exact WithBot.coe_le_coe.2 (show a ≤ b from (WithBot.coe_le_coe.1 this : a.1 ≤ b.1))) fun ⟨x, n, i, e⟩ =>
    ⟨⟨i, i.2.trans_le (hk _)⟩, n, by simp [w', e]⟩
  let p : ℕ → Tm ar Y := fun n => ⟨(f (g n)).t, fun i => ⟨(f (g n)).v i, n, i, rfl⟩, fun i j hij => (f (g n)).sm hij⟩
  exact not_wf_of (f := fun n => (p n).map φ hφ) (fun m n hn => (D.nat _ _ φ hφ _ _).1 ((D.nat _ _ Subtype.val sv (p n) (p m)).2 (hf _ _ (g.strictMono hn)))) h

/-! ### 2. Finitely many constructors -/

/-- Only the relative position of the arguments counts. -/
theorem Sys.pattern (D : Sys ar) {X Y : Type} [LinearOrder X] [LinearOrder Y] {s t : T} {v : Fin (ar s) → X} {w : Fin (ar t) → X} {v' : Fin (ar s) → Y} {w' : Fin (ar t) → Y}
    (hv : StrictMono v) (hw : StrictMono w) (hv' : StrictMono v') (hw' : StrictMono w') (h1 : ∀ i j, v i < w j ↔ v' i < w' j) (h2 : ∀ i j, w j < v i ↔ w' j < v' i) :
    D.lt X ⟨s, v, hv⟩ ⟨t, w, hw⟩ ↔ D.lt Y ⟨s, v', hv'⟩ ⟨t, w', hw'⟩ := by
  classical
  let Z : Type := {x : X // (∃ i, v i = x) ∨ ∃ j, w j = x}
  let g : Z → Y := fun z => if h : ∃ i, v i = z.1 then v' h.choose else if h : ∃ j, w j = z.1 then w' h.choose else v' (absurd z.2 (by tauto) : False).elim
  have gv : ∀ i, ∀ h, g ⟨v i, h⟩ = v' i := fun i h => by
    have e : ∃ i', v i' = v i := ⟨i, rfl⟩
    show dite _ _ _ = _; rw [dif_pos e]; exact congrArg v' (hv.injective e.choose_spec)
  have gw : ∀ j, ∀ h, g ⟨w j, h⟩ = w' j := fun j h => by
    by_cases e : ∃ i', v i' = w j
    · obtain ⟨i, hi⟩ := e
      have : g ⟨w j, h⟩ = v' i := by
        have : (⟨w j, h⟩ : Z) = ⟨v i, .inl ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
        rw [this]; exact gv i _
      rw [this]
      exact le_antisymm (not_lt.1 fun c => ((h2 i j).2 c).ne hi.symm) (not_lt.1 fun c => ((h1 i j).2 c).ne hi)
    · have e' : ∃ j', w j' = w j := ⟨j, rfl⟩
      show dite _ _ _ = _; rw [dif_neg e, dif_pos e']; exact congrArg w' (hw.injective e'.choose_spec)
  have sg : StrictMono g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ l
    have l : x < y := l
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := id hx <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := id hy
    · rw [gv, gv]; exact hv' (hv.lt_iff_lt.1 l)
    · rw [gv, gw]; exact (h1 _ _).1 l
    · rw [gw, gv]; exact (h2 _ _).1 l
    · rw [gw, gw]; exact hw' (hw.lt_iff_lt.1 l)
  let a : Tm ar Z := ⟨s, fun i => ⟨v i, .inl ⟨i, rfl⟩⟩, fun _ _ h => hv h⟩
  let b : Tm ar Z := ⟨t, fun i => ⟨w i, .inr ⟨i, rfl⟩⟩, fun _ _ h => hw h⟩
  have ea : a.map g sg = ⟨s, v', hv'⟩ := by simp only [a, Tm.map]; congr 1; exact funext fun i => gv i _
  have eb : b.map g sg = ⟨t, w', hw'⟩ := by simp only [b, Tm.map]; congr 1; exact funext fun i => gw i _
  rw [← ea, ← eb, ← D.nat Z Y g sg a b, D.nat Z X Subtype.val (fun _ _ h => h) a b]
  exact Iff.rfl

section finite
variable (D : Sys ar) {X : Type} [LinearOrder X] {s : T}

/-- A descending sequence of terms with one constructor, whose arguments do not go down. -/
structure Run (v : ℕ → Fin (ar s) → X) : Prop where
  sm : ∀ n, StrictMono (v n)
  mono : ∀ i, Monotone fun n => v n i
  desc : ∀ m n, m < n → D.lt X ⟨s, v n, sm n⟩ ⟨s, v m, sm m⟩
variable {D}
open Classical in
/-- The arguments that move. -/
noncomputable def moves (v : ℕ → Fin (ar s) → X) : Finset (Fin (ar s)) := Finset.univ.filter fun i => ∃ m n, v m i ≠ v n i
theorem mem_moves {v : ℕ → Fin (ar s) → X} {i} : i ∈ moves v ↔ ∃ m n, v m i ≠ v n i := by simp [moves]
theorem not_moves {v : ℕ → Fin (ar s) → X} {i} : i ∉ moves v ↔ ∀ m n, v m i = v n i := by simp [mem_moves]
theorem Run.sub {v : ℕ → Fin (ar s) → X} (r : Run D v) (g : ℕ → ℕ) (hg : StrictMono g) : Run D (fun n => v (g n)) :=
  ⟨fun n => r.sm _, fun i m n h => r.mono i (hg.monotone h), fun m n h => r.desc _ _ (hg h)⟩
theorem moves_sub {v : ℕ → Fin (ar s) → X} (g : ℕ → ℕ) : moves (fun n => v (g n)) ⊆ moves v := fun i hi => by
  obtain ⟨m, n, h⟩ := mem_moves.1 hi; exact mem_moves.2 ⟨_, _, h⟩

/-- Lower part from a, upper part from c. -/
def mix (U : Fin (ar s) → Prop) [DecidablePred U] (a c : Fin (ar s) → X) (i : Fin (ar s)) : X := if U i then c i else a i

/-- **If arguments move on both sides of a cut, one of the two parts can be kept fixed.** -/
theorem split {v : ℕ → Fin (ar s) → X} (r : Run D v) (b : WithTop X) (U : Fin (ar s) → Prop) (hU : ∀ i n, U i → b ≤ v n i) (hL : ∀ i n, ¬ U i → (v n i : WithTop X) < b)
    {i j : Fin (ar s)} (hi : i ∈ moves v) (hj : j ∈ moves v) (ui : ¬ U i) (uj : U j) : ∃ w : ℕ → Fin (ar s) → X, Run D w ∧ (moves w).card < (moves v).card := by
  classical
  have cut : ∀ {i j} m n, ¬ U i → U j → v m i < v n j := fun m n h1 h2 => WithTop.coe_lt_coe.1 ((hL _ m h1).trans_le (hU _ n h2))
  have up : ∀ {i j}, U i → i < j → U j := fun {i j} h1 h => by
    by_contra c; exact (r.sm 0 h).not_gt (cut 0 0 c h1)
  have sm : ∀ m n, StrictMono (mix U (v m) (v n)) := fun m n i j h => by
    unfold mix
    by_cases h1 : U i
    · rw [if_pos h1, if_pos (up h1 h)]; exact r.sm n h
    · rw [if_neg h1]; split_ifs with h2
      · exact cut m n h1 h2
      · exact r.sm m h
  let e : ℕ → ℕ → Tm ar X := fun m n => ⟨s, mix U (v m) (v n), sm m n⟩
  have ee : ∀ n, e n n = ⟨s, v n, r.sm n⟩ := fun n => by simp only [e]; congr 1; funext i; simp [mix]
  have p1 : ∀ a a' c c', D.lt X (e a c) (e a' c) ↔ D.lt X (e a c') (e a' c') := fun a a' c c' => by
    refine D.pattern _ _ _ _ (fun i j => ?_) (fun i j => ?_) <;> unfold mix <;> by_cases h1 : U i <;> by_cases h2 : U j <;> simp only [h1, h2, if_true, if_false]
    · rw [(r.sm c).lt_iff_lt, (r.sm c').lt_iff_lt]
    · exact ⟨fun h => ((cut _ _ h2 h1).not_gt h).elim, fun h => ((cut _ _ h2 h1).not_gt h).elim⟩
    · exact ⟨fun _ => cut _ _ h1 h2, fun _ => cut _ _ h1 h2⟩
    · rw [(r.sm c).lt_iff_lt, (r.sm c').lt_iff_lt]
    · exact ⟨fun _ => cut _ _ h2 h1, fun _ => cut _ _ h2 h1⟩
    · exact ⟨fun h => ((cut _ _ h1 h2).not_gt h).elim, fun h => ((cut _ _ h1 h2).not_gt h).elim⟩
  have p2 : ∀ a a' c c', D.lt X (e a c) (e a c') ↔ D.lt X (e a' c) (e a' c') := fun a a' c c' => by
    refine D.pattern _ _ _ _ (fun i j => ?_) (fun i j => ?_) <;> unfold mix <;> by_cases h1 : U i <;> by_cases h2 : U j <;> simp only [h1, h2, if_true, if_false]
    · exact ⟨fun h => ((cut _ _ h2 h1).not_gt h).elim, fun h => ((cut _ _ h2 h1).not_gt h).elim⟩
    · exact ⟨fun _ => cut _ _ h1 h2, fun _ => cut _ _ h1 h2⟩
    · rw [(r.sm a).lt_iff_lt, (r.sm a').lt_iff_lt]
    · exact ⟨fun _ => cut _ _ h2 h1, fun _ => cut _ _ h2 h1⟩
    · exact ⟨fun h => ((cut _ _ h1 h2).not_gt h).elim, fun h => ((cut _ _ h1 h2).not_gt h).elim⟩
    · rw [(r.sm a).lt_iff_lt, (r.sm a').lt_iff_lt]
  let q : ℕ → ℕ → Prop := fun m n => D.lt X (e n 0) (e m 0)
  haveI : IsTrans ℕ q := ⟨fun a b c h g => D.tr X _ _ _ g h⟩
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq q id
  · refine ⟨fun n => mix U (v (g n)) (v 0), ⟨fun n => sm _ _, fun i m n h => ?_, fun m n h => hg m n h⟩, Finset.card_lt_card ⟨fun l hl => ?_, fun c => ?_⟩⟩
    · show mix _ _ _ _ ≤ mix _ _ _ _
      unfold mix; split_ifs
      · exact le_rfl
      · exact r.mono i (g.monotone h)
    · obtain ⟨m, n, h⟩ := mem_moves.1 hl
      unfold mix at h; split_ifs at h
      · exact (h rfl).elim
      · exact mem_moves.2 ⟨_, _, h⟩
    · obtain ⟨m, n, h⟩ := mem_moves.1 (c hj)
      exact h (by simp [mix, uj])
  · refine ⟨fun n => mix U (v 0) (v (g n)), ⟨fun n => sm _ _, fun i m n h => ?_, fun m n h => ?_⟩, Finset.card_lt_card ⟨fun l hl => ?_, fun c => ?_⟩⟩
    · show mix _ _ _ _ ≤ mix _ _ _ _
      unfold mix; split_ifs
      · exact r.mono i (g.monotone h)
      · exact le_rfl
    · have k : ¬ D.lt X (e (g n) 0) (e (g m) 0) := hg m n h
      have d : D.lt X (e (g n) (g n)) (e (g m) (g m)) := by rw [ee, ee]; exact r.desc _ _ (g.strictMono h)
      refine (p2 0 (g n) (g n) (g m)).2 ?_
      rcases D.tot X (e (g m) 0) (e (g n) 0) with a | a | a
      · exact D.tr X _ _ _ d ((p1 _ _ 0 (g m)).1 a)
      · have : e (g m) (g m) = e (g n) (g m) := by
          have a' : mix U (v (g m)) (v 0) = mix U (v (g n)) (v 0) := by simpa [e] using a
          simp only [e]; congr 1; funext l
          have := congrFun a' l
          unfold mix at this ⊢; split_ifs with u
          · rfl
          · simpa [u] using this
        rw [← this]; exact d
      · exact (k a).elim
    · obtain ⟨m, n, h⟩ := mem_moves.1 hl
      unfold mix at h; split_ifs at h
      · exact mem_moves.2 ⟨_, _, h⟩
      · exact (h rfl).elim
    · obtain ⟨m, n, h⟩ := mem_moves.1 (c hi)
      exact h (by simp [mix, ui])

/-- **A run over any well-order gives a run over ω + (k - 1).** -/
theorem run_test [WellFoundedLT X] {k : ℕ} (hk : ar s ≤ k) : ∀ (N : ℕ) (v : ℕ → Fin (ar s) → X), Run D v → (moves v).card = N → ¬ D.Wf (ℕ ⊕ₗ Fin (k - 1)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro v r rfl
    have ne : (moves v).Nonempty := by
      by_contra c
      rw [Finset.not_nonempty_iff_eq_empty] at c
      have : v 1 = v 0 := funext fun i => not_moves.1 (by rw [c]; simp) 1 0
      have d := r.desc 0 1 one_pos
      have e : (⟨s, v 1, r.sm 1⟩ : Tm ar X) = ⟨s, v 0, r.sm 0⟩ := by congr 1
      rw [e] at d; exact D.irr X _ d
    obtain ⟨i, hi, mi⟩ : ∃ i ∈ moves v, ∀ j ∈ moves v, i ≤ j := ⟨_, Finset.min'_mem _ ne, fun j hj => Finset.min'_le _ j hj⟩
    -- the least bound of the first argument that moves
    obtain ⟨b, hb, mb⟩ := (wellFounded_lt (α := WithTop X)).has_min {b | ∀ n, (v n i : WithTop X) < b} ⟨⊤, fun n => WithTop.coe_lt_top _⟩
    have hb : ∀ n, (v n i : WithTop X) < b := hb
    have below : ∀ x : X, (x : WithTop X) < b → ∃ n, x ≤ v n i := fun x hx => by
      by_contra c; push Not at c
      exact mb (x : WithTop X) (fun n => WithTop.coe_lt_coe.2 (c n)) hx
    -- pass to a tail
    let U : Fin (ar s) → Prop := fun j => ∃ n, b ≤ v n j
    obtain ⟨n₀, h₀⟩ : ∃ n₀, ∀ j, U j → b ≤ v n₀ j := by
      have : ∀ j, ∃ n, U j → b ≤ v n j := fun j => by by_cases h : U j; exacts [h.imp fun _ h _ => h, ⟨0, fun g => (h g).elim⟩]
      choose f hf using this
      exact ⟨Finset.univ.sup f, fun j hj => (hf j hj).trans (WithTop.coe_le_coe.2 (r.mono j (Finset.le_sup (Finset.mem_univ j))))⟩
    have sg : StrictMono fun n : ℕ => n₀ + n := fun _ _ h => Nat.add_lt_add_left h _
    let w : ℕ → Fin (ar s) → X := fun n => v (n₀ + n)
    have rw' : Run D w := r.sub _ sg
    have wU : ∀ j n, U j → b ≤ w n j := fun j n h => (h₀ j h).trans (WithTop.coe_le_coe.2 (r.mono j (Nat.le_add_right _ _)))
    have wL : ∀ j n, ¬ U j → (w n j : WithTop X) < b := fun j n h => by unfold U at h; push Not at h; exact h _
    have ui : ¬ U i := by unfold U; push Not; exact hb
    have le : moves w ⊆ moves v := moves_sub _
    by_cases hi' : i ∈ moves w
    swap
    · exact ih _ (Finset.card_lt_card ⟨le, fun c => hi' (c hi)⟩) w rw' rfl
    by_cases hj : ∃ j, U j ∧ j ∈ moves w
    · obtain ⟨j, uj, hj⟩ := hj
      obtain ⟨z, rz, hz⟩ := split rw' b U wU wL hi' hj ui uj
      exact ih _ (hz.trans_le (Finset.card_le_card le)) z rz rfl
    push Not at hj
    -- now the arguments from b on are fixed: embed
    have fx : ∀ j, U j → ∀ n, w n j = w 0 j := fun j h n => not_moves.1 (hj j h) n 0
    let Y : Type := {x : X // ∃ n l, w n l = x}
    have fin : ∀ y : Y, (y.1 : WithTop X) < b → {x : Y | x < y}.Finite := fun y hy => by
      obtain ⟨m, hm⟩ := below y.1 hy
      have : ∀ l, {x : Y | x < y ∧ ∃ n, w n l = x.1}.Finite := fun l => by
        refine (((Set.finite_le_nat m).image fun n => w n l).preimage (f := (Subtype.val : Y → X)) Subtype.val_injective.injOn).subset ?_
        rintro x ⟨h1, n, e⟩
        rcases le_or_gt i l with h | h
        · refine ⟨n, ?_, e⟩
          by_contra c
          have c : m ≤ n := (not_le.1 c).le
          have : y.1 ≤ w n l := hm.trans ((r.mono i (c.trans (Nat.le_add_left _ _))).trans ((r.sm _).monotone h))
          rw [e] at this; exact this.not_gt h1
        · refine ⟨0, Nat.zero_le _, ?_⟩
          show w 0 l = x.1
          rw [← e]; exact not_moves.1 (fun c => (mi l (le c)).not_gt h) 0 n
      exact (Set.finite_iUnion this).subset fun x hx => by obtain ⟨n, l, e⟩ := x.2; exact Set.mem_iUnion.2 ⟨l, hx, n, e⟩
    have big : ∀ y : Y, ¬ (y.1 : WithTop X) < b → ∃ l, U l ∧ w 0 l = y.1 := fun y hy => by
      obtain ⟨n, l, e⟩ := y.2
      have : U l := by by_contra c; exact hy (e ▸ wL l n c)
      exact ⟨l, this, (fx l this n).symm.trans e⟩
    let C : Y → Finset (Fin (ar s)) := fun y => Finset.univ.filter fun l => U l ∧ w 0 l < y.1
    have hC : ∀ y : Y, ¬ (y.1 : WithTop X) < b → (C y).card < k - 1 := fun y hy => by
      obtain ⟨l, ul, e⟩ := big y hy
      have h1 : i ≠ l := fun h => ui (h ▸ ul)
      have h2 : C y ⊆ (Finset.univ.erase i).erase l := fun a ha => by
        have ha : U a ∧ w 0 a < y.1 := by simpa [C] using ha
        exact Finset.mem_erase.2 ⟨fun h => by rw [h, e] at ha; exact lt_irrefl _ ha.2, Finset.mem_erase.2 ⟨fun h => ui (h ▸ ha.1), Finset.mem_univ _⟩⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h1.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
      have h4 : 2 ≤ ar s := by have a := i.2; have b := l.2; have := Fin.val_ne_of_ne h1; omega
      omega
    let φ : Y → ℕ ⊕ₗ Fin (k - 1) := fun y => if h : (y.1 : WithTop X) < b then toLex (.inl {x : Y | x < y}.ncard) else toLex (.inr ⟨(C y).card, hC y h⟩)
    have sφ : StrictMono φ := fun y z h => by
      have h' : (y.1 : WithTop X) < z.1 := WithTop.coe_lt_coe.2 h
      by_cases hz : (z.1 : WithTop X) < b
      · have hy := h'.trans hz
        simp only [φ, dif_pos hz, dif_pos hy]
        exact Sum.Lex.inl_lt_inl_iff.2 (Set.ncard_lt_ncard ⟨fun x hx => lt_trans hx h, fun c => lt_irrefl y (c h)⟩ (fin z hz))
      · by_cases hy : (y.1 : WithTop X) < b
        · simp only [φ, dif_pos hy, dif_neg hz]; exact Sum.Lex.inl_lt_inr _ _
        · simp only [φ, dif_neg hy, dif_neg hz]
          refine Sum.Lex.inr_lt_inr_iff.2 (show (C y).card < (C z).card from Finset.card_lt_card ⟨fun a ha => ?_, fun c => ?_⟩)
          · have ha : U a ∧ w 0 a < y.1 := by simpa [C] using ha
            simpa [C] using ⟨ha.1, ha.2.trans h⟩
          · obtain ⟨l, ul, e⟩ := big y hy
            have : l ∈ C y := c (by simpa [C, e] using ⟨ul, h⟩)
            have : U l ∧ w 0 l < y.1 := by simpa [C] using this
            rw [e] at this; exact lt_irrefl _ this.2
    let p : ℕ → Tm ar Y := fun n => ⟨s, fun l => ⟨w n l, n, l, rfl⟩, fun _ _ h => rw'.sm n h⟩
    exact not_wf_of (f := fun n => (p n).map φ sφ) fun m n hn => (D.nat _ _ φ sφ _ _).1 ((D.nat _ _ Subtype.val (fun _ _ h => h) (p n) (p m)).2 (rw'.desc m n hn))
/-- **Raising a block of arguments raises the term**: all arguments in I go above all their old values, the others stay. (Then I is an interval of argument places.) -/
def Up (D : Sys ar) (X : Type) [LinearOrder X] : Prop := ∀ (s : T) (v w : Fin (ar s) → X) (hv : StrictMono v) (hw : StrictMono w) (I : Finset (Fin (ar s))), I.Nonempty →
  (∀ l ∉ I, v l = w l) → (∀ i ∈ I, ∀ j ∈ I, v i < w j) → D.lt X ⟨s, v, hv⟩ ⟨s, w, hw⟩

theorem run_not_up [WellFoundedLT X] : ∀ (N : ℕ) (v : ℕ → Fin (ar s) → X), Run D v → (moves v).card = N → ¬ Up D X := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro v r rfl
    have ne : (moves v).Nonempty := by
      by_contra c
      rw [Finset.not_nonempty_iff_eq_empty] at c
      have : v 1 = v 0 := funext fun i => not_moves.1 (by rw [c]; simp) 1 0
      have d := r.desc 0 1 one_pos
      have e : (⟨s, v 1, r.sm 1⟩ : Tm ar X) = ⟨s, v 0, r.sm 0⟩ := by congr 1
      rw [e] at d; exact (D.irr X _ d).elim
    obtain ⟨i, hi, mi⟩ : ∃ i ∈ moves v, ∀ j ∈ moves v, i ≤ j := ⟨_, Finset.min'_mem _ ne, fun j hj => Finset.min'_le _ j hj⟩
    -- the first moving argument moves for ever
    by_cases inf : ∃ n₀, ∀ n, n₀ ≤ n → v n i = v n₀ i
    · obtain ⟨n₀, h₀⟩ := inf
      have sg : StrictMono fun n : ℕ => n₀ + n := fun _ _ h => Nat.add_lt_add_left h _
      exact ih _ (Finset.card_lt_card ⟨moves_sub fun n => n₀ + n, fun c => by
        obtain ⟨m, n, h⟩ := mem_moves.1 (c hi)
        exact h ((h₀ _ (Nat.le_add_right _ _)).trans (h₀ _ (Nat.le_add_right _ _)).symm)⟩) _ (r.sub _ sg) rfl
    push Not at inf
    have inc : ∀ n, ∃ m, n ≤ m ∧ v n i < v m i := fun n => by
      obtain ⟨m, h1, h2⟩ := inf n; exact ⟨m, h1, lt_of_le_of_ne (r.mono i h1) h2.symm⟩
    by_cases hj : ∃ j ∈ moves v, ∃ n₀, ∀ n, v n i < v n₀ j
    · -- two parts
      obtain ⟨j, hj, n₀, h₀⟩ := hj
      let b : WithTop X := v n₀ j
      let U : Fin (ar s) → Prop := fun l => ∃ n, b ≤ v n l
      obtain ⟨n₁, h₁⟩ : ∃ n₁, ∀ l, U l → b ≤ v n₁ l := by
        have : ∀ l, ∃ n, U l → b ≤ v n l := fun l => by by_cases h : U l; exacts [h.imp fun _ h _ => h, ⟨0, fun g => (h g).elim⟩]
        choose f hf using this
        exact ⟨Finset.univ.sup f, fun l hl => (hf l hl).trans (WithTop.coe_le_coe.2 (r.mono l (Finset.le_sup (Finset.mem_univ l))))⟩
      have sg : StrictMono fun n : ℕ => n₁ + n := fun _ _ h => Nat.add_lt_add_left h _
      let w : ℕ → Fin (ar s) → X := fun n => v (n₁ + n)
      have le : moves w ⊆ moves v := moves_sub _
      by_cases hj' : j ∈ moves w
      · have hi' : i ∈ moves w := by
          obtain ⟨m, h1, h2⟩ := inc n₁
          exact mem_moves.2 ⟨0, m - n₁, by show v (n₁ + 0) i ≠ v (n₁ + (m - n₁)) i; rw [Nat.add_sub_cancel' h1]; exact h2.ne⟩
        obtain ⟨z, rz, hz⟩ := split (r.sub _ sg) b U (fun l n h => (h₁ l h).trans (WithTop.coe_le_coe.2 (r.mono l (Nat.le_add_right _ _))))
          (fun l n h => by simp only [U] at h; push Not at h; exact h _) hi' hj' (by simp only [U]; push Not; exact fun n => WithTop.coe_lt_coe.2 (h₀ n)) ⟨n₀, le_rfl⟩
        exact ih _ (hz.trans_le (Finset.card_le_card le)) z rz rfl
      · exact ih _ (Finset.card_lt_card ⟨le, fun c => hj' (c hj)⟩) w (r.sub _ sg) rfl
    push Not at hj
    -- one block
    have ex : ∀ j, ∃ n, j ∈ moves v → v 0 j < v n i := fun j => by
      by_cases h : j ∈ moves v
      · obtain ⟨n, hn⟩ := hj j h 0; obtain ⟨m, -, hm⟩ := inc n; exact ⟨m, fun _ => hn.trans_lt hm⟩
      · exact ⟨0, fun g => (h g).elim⟩
    choose f hf using ex
    let n := Finset.univ.sup f + 1
    intro up
    refine D.irr X _ (D.tr X _ _ _ (r.desc 0 n (Nat.succ_pos _)) (up s (v 0) (v n) (r.sm 0) (r.sm n) (moves v) ne (fun l hl => not_moves.1 hl 0 n) fun a ha b hb => ?_))
    exact (hf a ha).trans_le ((r.mono i ((Finset.le_sup (Finset.mem_univ a)).trans (Nat.le_succ _))).trans ((r.sm n).monotone (mi b hb)))
end finite

theorem not_wf_run [Finite T] {D : Sys ar} {X : Type} [LinearOrder X] [WellFoundedLT X] (c : ¬ D.Wf X) : ∃ (s : T) (v : ℕ → Fin (ar s) → X), Run D v := by
  classical
  obtain ⟨f, hf⟩ := exists_desc (D.tr X) c
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber fun n => (f n).t
  have hs : Infinite {n | (f n).t = s} := hs
  let g := Nat.orderEmbeddingOfSet {n | (f n).t = s}
  have hg : ∀ n, (f (g n)).t = s := fun n => by
    have : g n ∈ Set.range g := ⟨n, rfl⟩
    rw [Nat.orderEmbeddingOfSet_range] at this; exact this
  have ex : ∀ n, ∃ v : Fin (ar s) → X, ∃ h : StrictMono v, f (g n) = ⟨s, v, h⟩ := fun n => by
    have := hg n
    rcases e : f (g n) with ⟨t, v, sm⟩
    rw [e] at this; obtain rfl : t = s := this
    exact ⟨v, sm, rfl⟩
  choose v sm hv using ex
  obtain ⟨g', hg'⟩ := (wellQuasiOrdered_le (α := Fin (ar s) → X)).exists_monotone_subseq v
  refine ⟨s, fun n => v (g' n), fun n => sm _, fun i m n hn => hg' m n hn i, fun m n hn => ?_⟩
  rw [← hv, ← hv]; exact hf _ _ (g.strictMono (g'.strictMono hn))

/-- **Finitely many constructors of arity at most k: test over ω + (k - 1).** -/
theorem wf_of_test [Finite T] (D : Sys ar) {k : ℕ} (hk : ∀ t, ar t ≤ k) (h : D.Wf (ℕ ⊕ₗ Fin (k - 1))) (X : Type) [LinearOrder X] [WellFoundedLT X] : D.Wf X := by
  by_contra c
  obtain ⟨s, v, r⟩ := not_wf_run c
  exact run_test (hk s) _ v r rfl h

/-- `Up` may be tested on natural numbers. -/
theorem up_of_nat {D : Sys ar} (h : Up D ℕ) (X : Type) [LinearOrder X] : Up D X := by
  classical
  intro s v w hv hw I ne h1 h2
  let Z : Finset X := Finset.univ.image v ∪ Finset.univ.image w
  let g : X → ℕ := fun x => (Z.filter (· < x)).card
  have gm : ∀ x ∈ Z, ∀ y, x < y ↔ g x < g y := fun x hx y => by
    have mo : ∀ a b : X, a ≤ b → g a ≤ g b := fun a b l => Finset.card_le_card fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le l⟩
    refine ⟨fun l => Finset.card_lt_card ⟨fun z hz => ?_, fun c => ?_⟩, fun l => not_le.1 fun c => (mo _ _ c).not_gt l⟩
    · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans l⟩
    · have := c (Finset.mem_filter.2 ⟨hx, l⟩); exact lt_irrefl _ (Finset.mem_filter.1 this).2
  have zv : ∀ i, v i ∈ Z := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have zw : ∀ i, w i ∈ Z := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hv' : StrictMono (g ∘ v) := fun i j l => (gm _ (zv i) _).1 (hv l)
  have hw' : StrictMono (g ∘ w) := fun i j l => (gm _ (zw i) _).1 (hw l)
  exact (D.pattern hv hw hv' hw' (fun i j => gm _ (zv i) _) fun i j => gm _ (zw j) _).2
    (h s _ _ hv' hw' I ne (fun l hl => congrArg g (h1 l hl)) fun i hi j hj => (gm _ (zv i) _).1 (h2 i hi j hj))

/-- If raising some block does not raise the term, repeat it. -/
theorem not_wf_of_not_up {D : Sys ar} (h : ¬ Up D ℕ) : ¬ D.Wf (ℕ ×ₗ (ℕ ×ₗ ℕ)) := by
  classical
  unfold Up at h; push Not at h
  obtain ⟨s, v, w, hv, hw, I, ne, h1, h2, h3⟩ := h
  have h3 : D.lt ℕ ⟨s, w, hw⟩ ⟨s, v, hv⟩ := by
    rcases D.tot ℕ ⟨s, v, hv⟩ ⟨s, w, hw⟩ with a | a | a
    · exact (h3 a).elim
    · obtain ⟨i, hi⟩ := ne
      have : v = w := by simpa using a
      have := h2 i hi i hi; simp_all
    · exact a
  obtain ⟨a, ha, ma⟩ : ∃ a ∈ I, ∀ j ∈ I, a ≤ j := ⟨_, Finset.min'_mem _ ne, fun j hj => Finset.min'_le _ j hj⟩
  -- I is an interval
  have int : ∀ l ∉ I, ∀ j ∈ I, l < j → l < a := fun l hl j hj lj => by
    by_contra c
    have : a < l := lt_of_le_of_ne (not_lt.1 c) fun e => hl (e ▸ ha)
    have x1 := h2 j hj a ha; have x2 := hw this; have x3 := h1 l hl; have x4 := hv lj; omega
  let u : ℕ → Fin (ar s) → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun n l => if l ∈ I then toLex (v a, toLex (n, l.1)) else toLex (v l, toLex (0, 0))
  have uI : ∀ n l, l ∈ I → u n l = toLex (v a, toLex (n, l.1)) := fun n l h => if_pos h
  have uO : ∀ n l, l ∉ I → u n l = toLex (v l, toLex (0, 0)) := fun n l h => if_neg h
  have oo : ∀ {l l'} m n, l ∉ I → l' ∉ I → (u m l < u n l' ↔ l < l') := fun {l l'} m n h h' => by
    rw [uO _ _ h, uO _ _ h', Prod.Lex.toLex_lt_toLex]
    simp only [lt_self_iff_false, and_false, or_false]; exact hv.lt_iff_lt
  have io : ∀ {l l'} m n, l ∈ I → l' ∉ I → (u m l < u n l' ↔ l < l') := fun {l l'} m n h h' => by
    rw [uI _ _ h, uO _ _ h', Prod.Lex.toLex_lt_toLex]
    have ne : v a ≠ v l' := fun e => h' (hv.injective e ▸ ha)
    simp only [ne, false_and, or_false]
    rw [hv.lt_iff_lt]
    refine ⟨fun g => ?_, fun g => (ma l h).trans_lt g⟩
    by_contra c
    exact (int l' h' l h (lt_of_le_of_ne (not_lt.1 c) fun e => h' (e ▸ h))).not_gt g
  have oi : ∀ {l l'} m n, l ∉ I → l' ∈ I → (u m l < u n l' ↔ l < l') := fun {l l'} m n h h' => by
    rw [uO _ _ h, uI _ _ h', Prod.Lex.toLex_lt_toLex]
    have ne : v l ≠ v a := fun e => h (hv.injective e ▸ ha)
    simp only [ne, false_and, or_false]
    rw [hv.lt_iff_lt]
    exact ⟨fun g => g.trans_le (ma l' h'), fun g => int l h l' h' g⟩
  have ii : ∀ {l l'} m n, l ∈ I → l' ∈ I → (u m l < u n l' ↔ m < n ∨ (m = n ∧ l < l')) := fun {l l'} m n h h' => by
    rw [uI _ _ h, uI _ _ h', Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    simp
  have su : ∀ n, StrictMono (u n) := fun n l l' g => by
    by_cases h : l ∈ I <;> by_cases h' : l' ∈ I
    · exact (ii _ _ h h').2 (.inr ⟨rfl, g⟩)
    · exact (io _ _ h h').2 g
    · exact (oi _ _ h h').2 g
    · exact (oo _ _ h h').2 g
  have lw : ∀ {l l'}, l ∉ I → (v l < w l' ↔ l < l') := fun {l l'} h => by rw [h1 l h]; exact hw.lt_iff_lt
  have wl : ∀ {l l'}, l ∉ I → (w l' < v l ↔ l' < l) := fun {l l'} h => by rw [h1 l h]; exact hw.lt_iff_lt
  have lw' : ∀ {l l'}, l' ∉ I → (v l < w l' ↔ l < l') := fun {l l'} h => by rw [← h1 l' h]; exact hv.lt_iff_lt
  have wl' : ∀ {l l'}, l' ∉ I → (w l' < v l ↔ l' < l) := fun {l l'} h => by rw [← h1 l' h]; exact hv.lt_iff_lt
  refine not_wf_of (f := fun n => (⟨s, u n, su n⟩ : Tm ar _)) fun m n hn => (D.pattern hw hv (su n) (su m) (fun i j => ?_) fun i j => ?_).1 h3
  · by_cases h : i ∈ I <;> by_cases h' : j ∈ I
    · rw [ii _ _ h h']; have := h2 j h' i h; constructor <;> intro g <;> omega
    · rw [io _ _ h h', wl h']
    · rw [oi _ _ h h', wl' h]
    · rw [oo _ _ h h', wl h']
  · by_cases h : i ∈ I <;> by_cases h' : j ∈ I
    · rw [ii _ _ h' h]; exact ⟨fun _ => .inl hn, fun _ => h2 j h' i h⟩
    · rw [oi _ _ h' h, lw h']
    · rw [io _ _ h' h, lw' h]
    · rw [oo _ _ h' h, lw h']

/-- **The criterion.** A system with finitely many constructors is well-founded over every well-order if and only if raising a block of arguments always raises the term. -/
theorem wf_iff_up [Finite T] (D : Sys ar) : (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], D.Wf X) ↔ Up D ℕ := by
  constructor
  · intro h
    by_contra c
    haveI : WellFoundedLT (ℕ ×ₗ (ℕ ×ₗ ℕ)) := inferInstance
    exact not_wf_of_not_up c (h _)
  · intro h X _ _
    by_contra c
    obtain ⟨s, v, r⟩ := not_wf_run c
    exact run_not_up _ v r rfl (up_of_nat h X)
end main

/-! ### 3. ω is not enough -/
namespace Pair

/-- One constructor with two arguments. -/
abbrev ar : Unit → ℕ := fun _ => 2
/-- The larger argument first; if it is the same, a larger smaller argument gives a smaller term. -/
def lt (X : Type) [LinearOrder X] (p q : Tm ar X) : Prop := p.v 1 < q.v 1 ∨ (p.v 1 = q.v 1 ∧ q.v 0 < p.v 0)
def D : Sys ar where
  lt X := lt X
  nat X Y _ _ f hf p q := by
    show _ ∨ _ ↔ (f _ < f _ ∨ (f _ = f _ ∧ f _ < f _))
    rw [hf.lt_iff_lt, hf.lt_iff_lt, hf.injective.eq_iff]
  tr X _ p q r h g := by
    rcases h with h | ⟨h, h'⟩ <;> rcases g with g | ⟨g, g'⟩
    · exact .inl (h.trans g)
    · exact .inl (g ▸ h)
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, g'.trans h'⟩
  irr X _ p h := by rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  tot X _ p q := by
    rcases lt_trichotomy (p.v 1) (q.v 1) with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy (p.v 0) (q.v 0) with g | g | g
      · exact .inr (.inr (.inr ⟨h.symm, g⟩))
      · refine .inr (.inl ?_)
        obtain ⟨⟨⟩, v, sv⟩ := p; obtain ⟨⟨⟩, w, sw⟩ := q
        have : v = w := funext fun i => by fin_cases i; exacts [g, h]
        subst this; rfl
      · exact .inl (.inr ⟨h, g⟩)
    · exact .inr (.inr (.inl h))

theorem wf_nat : D.Wf ℕ := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun p : Tm ar ℕ => (p.v 1, p.v 1 - p.v 0)) (fun {p q} h => ?_) (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  have hp : p.v 0 < p.v 1 := p.sm (show (0 : Fin 2) < 1 by decide)
  rcases h with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · show Prod.Lex _ _ (p.v 1, p.v 1 - p.v 0) (q.v 1, q.v 1 - q.v 0)
    rw [← h]; exact Prod.Lex.right _ (by omega)
/-- **Not well-founded over ω + 1.** -/
theorem not_wf : ¬ D.Wf (ℕ ⊕ₗ Fin 1) := by
  have sm : ∀ n : ℕ, StrictMono (![toLex (.inl n), toLex (.inr 0)] : Fin 2 → ℕ ⊕ₗ Fin 1) := fun n i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact Sum.Lex.inl_lt_inr _ _
  exact not_wf_of (f := fun n => (⟨(), _, sm n⟩ : Tm ar (ℕ ⊕ₗ Fin 1))) fun m n h => .inr ⟨rfl, show (toLex (.inl m) : ℕ ⊕ₗ Fin 1) < toLex (.inl n) from Sum.Lex.inl_lt_inl_iff.2 h⟩
end Pair

#print axioms wf_of_test
#print axioms wf_iff_up
#print axioms wf_of_test_bounded
#print axioms Pair.wf_nat
#print axioms Pair.not_wf
end LogicUnity.FoothillSystems
