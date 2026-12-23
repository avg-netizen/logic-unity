import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.List.Forall2
import Mathlib.SetTheory.Ordinal.Basic
/-!
# The gap theorem for finite ordered trees

A self-contained file over mathlib. **The theorem is known**: I. Kříž, *Well-quasiordering finite trees with gap-condition. Proof of Harvey Friedman's conjecture*, Annals of Mathematics
130 (1989). The proof follows the minimality principle of Kříž in the version of A. Freund (*Reverse mathematics of a uniform Kruskal-Friedman theorem*, arXiv 2112.08727, section 3),
with changes that are described in `lanes/main/agents-2026-12-23/gap-package/README.md`. No novelty is claimed, neither for the theorem nor for its formalization.

**Statement** (`gap_theorem`). Finite ordered trees carry a mark at each vertex. The marks are well-quasi-ordered by `r`, and each mark `a` has a label `ℓ a` in a linear well-order. Then in
every infinite sequence of trees there are an earlier tree `t` and a later tree `s` with a map `f` of the vertices of `t` to those of `s` such that
* the root goes to the root, and the mark of `p` is `r`-related to the mark of `f p`;
* different children of `p` go above different children of `f p`, in the same order;
* **gap condition**: if `q` is a child of `p`, all vertices after `f p` on the way to `f q`, and `f q` itself, have at least the label of `q`.

`WellQuasiOrdered r` is mathlib's notion: every infinite sequence has a good pair. It does not ask that `r` is transitive.

**Contents.**
1. Sequences: Ramsey's argument (`exists_good_subseq`), least choices one after the other (`exists_least_bad`).
2. **The minimality principle** (`minimality`), for any relation with labels and parts.
3. Higman's lemma (`higman`), from the principle.
4. Trees (`Tree`), vertices as addresses (`Tree.mark?`), embeddings (`Embedding`, `GapEmbedding`) and what they keep: ancestors in both directions, preorder, greatest common ancestors
   (`Embedding.prefix_iff`, `lt`, `meet`). They can be composed (`GapEmbedding.comp`).
5. The theorem: `fits_wqo` (strong gap condition, the root may go higher) and **`gap_theorem`** (root to root).
6. Special cases: `kruskal`, `higman_of_kruskal`, `gap_finite` (finitely many labels, which are kept), `gap_nat`, `gap_ordinal`; a linear order of labels has to be a well-order
   (`wellFounded_of_gap`); the conditions are not empty (`fork_not_into_path`, `gap_bites`).
-/
set_option autoImplicit false
universe u v
namespace TreeGap

/-! ## 1. Sequences -/
section Sequences
variable {X : Type u} {Y : Type v}

/-- A sequence without a good pair. So `r` is a well-quasi-order exactly if there is no bad sequence. -/
def Bad (r : X → X → Prop) (f : ℕ → X) : Prop := ∀ i j, i < j → ¬ r (f i) (f j)

theorem wqo_iff {r : X → X → Prop} : WellQuasiOrdered r ↔ ∀ f, ¬ Bad r f := by
  unfold WellQuasiOrdered Bad; push Not; rfl

/-- **Ramsey's argument.** For a well-quasi-order every sequence has a subsequence in which all pairs are good. (`WellQuasiOrdered.exists_monotone_subseq` of mathlib is
this for transitive relations.) -/
theorem exists_good_subseq {r : X → X → Prop} (h : WellQuasiOrdered r) (f : ℕ → X) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → r (f (g i)) (f (g j)) := by
  -- in each infinite set of places there is one that is good with infinitely many later ones
  have key : ∀ A : {A : Set ℕ // A.Infinite}, ∃ n ∈ A.1, {m ∈ A.1 | n < m ∧ r (f n) (f m)}.Infinite := by
    rintro ⟨A, hA⟩
    by_contra! H
    have next : ∀ n : A, ∃ m : A, n < m ∧ ∀ k ∈ A, m ≤ k → ¬ r (f n) (f k) := by
      rintro ⟨n, hn⟩
      obtain ⟨b, hb⟩ := (H n hn).bddAbove
      obtain ⟨m, hm, hl⟩ := hA.exists_gt (max n b)
      refine ⟨⟨m, hm⟩, show n < m by omega, fun k hk hmk hr => ?_⟩
      have hmk : m ≤ k := hmk
      have : k ≤ b := hb ⟨hk, show n < k by omega, hr⟩
      omega
    choose nx h1 h2 using next
    obtain ⟨n₀, h₀⟩ := hA.nonempty
    let σ : ℕ → A := fun k => nx^[k] ⟨n₀, h₀⟩
    have hs : ∀ k, σ (k+1) = nx (σ k) := fun k => Function.iterate_succ_apply' _ _ _
    have mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by rw [hs]; exact h1 _
    obtain ⟨i, j, hij, hr⟩ := h fun k => f (σ k)
    exact h2 (σ i) _ (σ j).2 (by rw [← hs]; exact mono.monotone hij) hr
  choose p hp hi using key
  let st : ℕ → {A : Set ℕ // A.Infinite} := fun k => (fun A => ⟨_, hi A⟩)^[k] ⟨Set.univ, Set.infinite_univ⟩
  have hs : ∀ k, st (k+1) = ⟨_, hi (st k)⟩ := fun k => Function.iterate_succ_apply' _ _ _
  have anti : Antitone fun k => (st k).1 := antitone_nat_of_succ_le fun k => by
    simp only [hs]; exact fun _ hx => hx.1
  have pair : ∀ i j, i < j → p (st i) < p (st j) ∧ r (f (p (st i))) (f (p (st j))) := fun i j hij => by
    have := anti (Nat.succ_le_of_lt hij) (hp (st j))
    simp only [Nat.succ_eq_add_one, hs] at this
    exact this.2
  exact ⟨fun k => p (st k), fun i j hij => (pair i j hij).1, fun i j hij => (pair i j hij).2⟩

/-- Two well-quasi-orders at the same time. -/
theorem wqo_and_comap {Z : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (hr : WellQuasiOrdered r)
    (hs : WellQuasiOrdered s) (a : Z → X) (b : Z → Y) : WellQuasiOrdered fun x y => r (a x) (a y) ∧ s (b x) (b y) := fun f => by
  obtain ⟨g, hg, h⟩ := exists_good_subseq hr fun n => a (f n)
  obtain ⟨i, j, hij, h'⟩ := hs fun n => b (f (g n))
  exact ⟨g i, g j, hg hij, h i j hij, h'⟩

/-- A sequence of numbers `≥` its first term has a subsequence that begins with the first term and does not decrease. -/
theorem exists_monotone_from_zero (s : ℕ → ℕ) (h : ∀ j, s 0 ≤ s j) : ∃ g : ℕ → ℕ, StrictMono g ∧ g 0 = 0 ∧ Monotone fun j => s (g j) := by
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq s
  refine ⟨fun j => if j = 0 then 0 else g j, strictMono_nat_of_lt_succ fun j => ?_, if_pos rfl, monotone_nat_of_le_succ fun j => ?_⟩
  · rcases j with _ | j
    · exact Nat.pos_of_ne_zero fun e => by have := g.strictMono.le_apply (x := 1); simp at e; omega
    · simp
  · rcases j with _ | j
    · simp [h]
    · simp [hg _ _ (Nat.le_succ (j+1))]

/-- `f` up to the place `k`, then `h`. -/
def splice (f : ℕ → X) (k : ℕ) (h : ℕ → X) (n : ℕ) : X := if n < k then f n else h (n - k)

theorem splice_lt {f h : ℕ → X} {k n : ℕ} (l : n < k) : splice f k h n = f n := if_pos l
theorem splice_add {f h : ℕ → X} {k : ℕ} (n : ℕ) : splice f k h (k+n) = h n := by simp [splice]
/-- Two cases for a place. -/
theorem splice_cases (k n : ℕ) : n < k ∨ ∃ m, n = k + m := (lt_or_ge n k).imp_right Nat.exists_eq_add_of_le

theorem Bad.splice {r : X → X → Prop} {f h : ℕ → X} {k : ℕ} (hf : Bad r f) (hh : Bad r h) (c : ∀ i j, i < k → ¬ r (f i) (h j)) :
    Bad r (splice f k h) := fun i j hij => by
  rcases splice_cases k i with hi | ⟨i, rfl⟩ <;> rcases splice_cases k j with hj | ⟨j, rfl⟩
  · rw [splice_lt hi, splice_lt hj]; exact hf i j hij
  · rw [splice_lt hi, splice_add]; exact c i j hi
  · omega
  · rw [splice_add, splice_add]; exact hh i j (by omega)

/-- Sequences `st 0, st 1, …` where from `st n` on the places before `n` do not change have a limit. -/
theorem exists_limit (st : ℕ → ℕ → X) (h : ∀ n i, i < n → st (n+1) i = st n i) : ∃ f : ℕ → X, ∀ n i, i < n → st n i = f i := by
  have agree : ∀ n d i, i < n → st (n+d) i = st n i := fun n d i l => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, h _ _ (by omega), ih]
  refine ⟨fun i => st (i+1) i, fun n i l => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt l)
  exact agree (i+1) d i (Nat.lt_succ_self i)

/-- **Least choices, one place after the other.** For a non-empty set `P` of sequences and a weight `w` in a well-order there is a sequence `f` such that each beginning of `f` is the
beginning of a sequence in `P`, and the weight at each place is the least one for the sequences in `P` with the same beginning. -/
theorem exists_least {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (w : X → Λ) (P : Set (ℕ → X)) (ne : P.Nonempty) :
    ∃ f : ℕ → X, (∀ n, ∃ g ∈ P, ∀ i < n, g i = f i) ∧ ∀ n, ∀ g ∈ P, (∀ i < n, g i = f i) → w (f n) ≤ w (g n) := by
  have step : ∀ (n : ℕ) (g : P), ∃ g' : P, (∀ i < n, g'.1 i = g.1 i) ∧ ∀ h ∈ P, (∀ i < n, h i = g.1 i) → w (g'.1 n) ≤ w (h n) := fun n g => by
    obtain ⟨g', m, least⟩ := (InvImage.wf (fun h : P => w (h.1 n)) wellFounded_lt).has_min {h : P | ∀ i < n, h.1 i = g.1 i} ⟨g, fun _ _ => rfl⟩
    exact ⟨g', m, fun h hP hh => not_lt.mp (least ⟨h, hP⟩ hh)⟩
  choose nx n1 n2 using step
  let st : ℕ → P := fun n => Nat.rec ⟨_, ne.choose_spec⟩ nx n
  obtain ⟨f, hf⟩ := exists_limit (fun n => (st n).1) fun n i l => n1 n (st n) i l
  refine ⟨f, fun n => ⟨_, (st n).2, hf n⟩, fun n g hP hg => ?_⟩
  rw [← hf (n+1) n (Nat.lt_succ_self n)]
  exact n2 n (st n) g hP fun i l => (hg i l).trans (hf n i l).symm

/-- **A bad sequence with least labels.** If `r` has a bad sequence, it has one, `f`, with the following property: if a bad sequence `h` can be put after the first `n` terms of `f`
such that the whole is bad, then the weight of its first term is at least that of `f n`. -/
theorem exists_least_bad {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (w : X → Λ) {r : X → X → Prop} {f₀ : ℕ → X} (h₀ : Bad r f₀) :
    ∃ f, Bad r f ∧ ∀ n h, Bad r h → (∀ i j, i < n → ¬ r (f i) (h j)) → w (f n) ≤ w (h 0) := by
  obtain ⟨f, app, least⟩ := exists_least w {f | Bad r f} ⟨f₀, h₀⟩
  have bad : Bad r f := fun i j hij => by
    obtain ⟨g, b, e⟩ := app (j+1)
    rw [← e i (by omega), ← e j (by omega)]; exact b i j hij
  refine ⟨f, bad, fun n h hh c => ?_⟩
  have := least n (splice f n h) (bad.splice hh c) fun i l => splice_lt l
  rwa [show splice f n h n = h 0 from splice_add 0] at this
end Sequences

/-! ## 2. The minimality principle -/
section Minimal
variable {X : Type u} {Λ : Type v} [LinearOrder Λ]

/-- **What the principle needs.** `le` is the relation in question, `label` a label for each element, `part y x` says that `y` is a part of `x`.
* `up`: what goes into a part of `t` goes into `t`, if its label is at most that of `t`;
* `trans`: a part of a part is a part, if the label in the middle is at least that of the whole. -/
structure Parts (le part : X → X → Prop) (label : X → Λ) : Prop where
  wf : WellFounded part
  up : ∀ {r s t}, le r s → part s t → label r ≤ label t → le r t
  trans : ∀ {a b c}, part a b → part b c → label c ≤ label b → part a c

/-- Equal, or a part with a label that is not smaller. -/
def PartEq (part : X → X → Prop) (label : X → Λ) (y x : X) : Prop := y = x ∨ part y x ∧ label x ≤ label y

variable {le part : X → X → Prop} {label : X → Λ}

theorem PartEq.trans (S : Parts le part label) {a b c : X} (h : PartEq part label a b) (k : PartEq part label b c) : PartEq part label a c := by
  rcases h with rfl | ⟨h, l⟩
  · exact k
  · rcases k with rfl | ⟨k, l'⟩
    · exact .inr ⟨h, l⟩
    · exact .inr ⟨S.trans h k l', l'.trans l⟩
theorem PartEq.antisymm (S : Parts le part label) {a b : X} (h : PartEq part label a b) (k : PartEq part label b a) : a = b := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · rcases k with k | ⟨k, _⟩
    · exact k.symm
    · exact (S.wf.asymmetric _ _ h k).elim
/-- A part of a part. -/
theorem Parts.part_of (S : Parts le part label) {a b c : X} (h : part a b) (k : PartEq part label b c) : part a c := by
  rcases k with rfl | ⟨k, l⟩
  · exact h
  · exact S.trans h k l
/-- In a bad sequence with labels that do not decrease, terms before the place `k` do not go into parts of terms from `k` on. -/
theorem Parts.cross (S : Parts le part label) {g : ℕ → X} (bad : Bad le g) (mono : Monotone fun n => label (g n)) {i k n : ℕ} {y : X}
    (hi : i < k) (hn : k ≤ n) (h : part y (g n)) : ¬ le (g i) y := fun l =>
  bad i n (hi.trans_le hn) (S.up l h (mono (hi.trans_le hn).le))

/-- The sequences used in the construction: bad, with labels that do not decrease, and such that the label of the term at a place `k` is at most that of a part `h 0` of it,
if `h 0` is the beginning of a bad sequence of parts of terms from `k` on. -/
structure Tight (le part : X → X → Prop) (label : X → Λ) (g : ℕ → X) : Prop where
  bad : Bad le g
  mono : Monotone fun n => label (g n)
  parts : ∀ h k, Bad le h → part (h 0) (g k) → (∀ j, ∃ i ≥ k, part (h j) (g i)) → label (g k) ≤ label (h 0)

/-- `g'` refines `g`: at the first place `k` where they differ the term of `g'` is a part of that of `g`; all later terms of `g'` are, or are parts of, terms of `g` from `k` on. -/
def Refines (part : X → X → Prop) (label : X → Λ) (g' g : ℕ → X) : Prop :=
  ∀ k, (∀ i < k, g' i = g i) → PartEq part label (g' k) (g k) ∧ ∀ j ≥ k, ∃ i ≥ k, PartEq part label (g' j) (g i)

theorem Refines.refl (g : ℕ → X) : Refines part label g g := fun _ _ => ⟨.inl rfl, fun j hj => ⟨j, hj, .inl rfl⟩⟩
theorem Refines.trans (S : Parts le part label) {g'' g' g : ℕ → X} (A : Refines part label g'' g') (B : Refines part label g' g) :
    Refines part label g'' g := fun k e => by
  have e' : ∀ i < k, g' i = g i := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro l
      have b := (B i fun j hj => ih j hj (hj.trans l)).1
      have a := (A i fun j hj => (e j (hj.trans l)).trans (ih j hj (hj.trans l)).symm).1
      rw [e i l] at a
      exact b.antisymm S a
  have A := A k fun i l => (e i l).trans (e' i l).symm
  have B := B k e'
  refine ⟨A.1.trans S B.1, fun j hj => ?_⟩
  obtain ⟨i, hi, a⟩ := A.2 j hj
  obtain ⟨i', hi', b⟩ := B.2 i hi
  exact ⟨i', hi', a.trans S b⟩

section
variable [WellFoundedLT Λ]
/-- **The first sequence**: least labels among all bad sequences. -/
theorem exists_tight (S : Parts le part label) {f : ℕ → X} (hf : Bad le f) : ∃ g, Tight le part label g := by
  obtain ⟨g, bad, least⟩ := exists_least_bad label hf
  have mono : Monotone fun n => label (g n) := fun i j hij =>
    least i (fun n => g (j+n)) (fun a b h => bad _ _ (by omega)) fun a b h => bad _ _ (by omega)
  refine ⟨g, bad, mono, fun h k hb h0 hp => least k h hb fun i j hi => ?_⟩
  obtain ⟨n, hn, p⟩ := hp j
  exact S.cross bad mono hi hn p

/-- **The next sequence.** If parts of terms of `g` form a bad sequence, `g` has a proper refinement. -/
theorem Tight.next (S : Parts le part label) {g h : ℕ → X} (G : Tight le part label g) (hb : Bad le h) (hp : ∀ j, ∃ i, part (h j) (g i)) :
    ∃ g', Tight le part label g' ∧ Refines part label g' g ∧ g' ≠ g := by
  -- Pairs of a place `i` and a part of `g i`. A sequence of pairs is bad for `r` if its places do not decrease and its parts are a bad sequence.
  let Z := {z : ℕ × X // part z.2 (g z.1)}
  let r : Z → Z → Prop := fun y z => y.1.1 ≤ z.1.1 → le y.1.2 z.1.2
  have hr : ∀ {f : ℕ → Z}, Bad r f → (Monotone fun n => (f n).1.1) ∧ Bad le fun n => (f n).1.2 := fun {f} b =>
    ⟨monotone_nat_of_le_succ fun n => (Classical.not_imp.mp (b n (n+1) (by omega))).1, fun i j l => (Classical.not_imp.mp (b i j l)).2⟩
  have ex : ∃ f : ℕ → Z, Bad r f := by
    choose i hi using hp
    obtain ⟨s, hs⟩ := (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq i
    exact ⟨fun n => ⟨(i (s n), h (s n)), hi _⟩, fun a b l c => hb _ _ (s.strictMono l) (c (hs a b l.le))⟩
  -- the bad sequence of parts with least labels: `p n` is a part of the term of `g` at the place `t n`
  obtain ⟨f, fb, least⟩ := exists_least_bad (fun z : Z => label z.1.2) ex.choose_spec
  obtain ⟨tm, pb⟩ := hr fb
  set t : ℕ → ℕ := fun n => (f n).1.1 with ht
  set p : ℕ → X := fun n => (f n).1.2 with hp'
  have pt : ∀ n, part (p n) (g (t n)) := fun n => (f n).2
  have up : ∀ n, label (g (t n)) ≤ label (p n) := fun n =>
    G.parts (fun j => p (n+j)) (t n) (fun a b l => pb _ _ (by omega)) (pt n) fun j => ⟨_, tm (Nat.le_add_right n j), pt _⟩
  have pm : Monotone fun n => label (p n) := fun i j hij =>
    least i (fun n => f (j+n)) (fun a b h => fb _ _ (by omega)) fun a b h => fb _ _ (by omega)
  have t0 : ∀ n, t 0 ≤ t n := fun n => tm (Nat.zero_le n)
  refine ⟨splice g (t 0) p, ⟨G.bad.splice pb fun i j hi => S.cross G.bad G.mono hi (t0 j) (pt j), fun i j hij => ?_, fun h n hh h0 hn => ?_⟩, fun k e => ?_, fun e => ?_⟩
  · beta_reduce
    rcases splice_cases (t 0) i with hi | ⟨i, rfl⟩ <;> rcases splice_cases (t 0) j with hj | ⟨j, rfl⟩
    · rw [splice_lt hi, splice_lt hj]; exact G.mono hij
    · rw [splice_lt hi, splice_add]; exact (G.mono (hi.le.trans (t0 j))).trans (up j)
    · omega
    · rw [splice_add, splice_add]; exact pm (by omega)
  · rcases splice_cases (t 0) n with l | ⟨n, rfl⟩
    · rw [splice_lt l] at h0 ⊢
      refine G.parts h n hh h0 fun j => ?_
      obtain ⟨i, hi, q⟩ := hn j
      rcases splice_cases (t 0) i with l' | ⟨i, rfl⟩
      · rw [splice_lt l'] at q; exact ⟨i, hi, q⟩
      · rw [splice_add] at q; exact ⟨t i, l.le.trans (t0 i), S.trans q (pt i) (up i)⟩
    · rw [splice_add] at h0 ⊢
      have : ∀ j, ∃ i ≥ n, part (h j) (p i) := fun j => by
        obtain ⟨i, hi, q⟩ := hn j
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hi)
        exact ⟨i, by omega, by rwa [splice_add] at q⟩
      choose i hi q using this
      -- a subsequence that begins with `h 0`, with places that do not decrease
      let i' : ℕ → ℕ := fun j => if j = 0 then n else i j
      have hi' : ∀ j, n ≤ i' j ∧ part (h j) (p (i' j)) := fun j => by
        by_cases c : j = 0
        · subst c; exact ⟨le_rfl, h0⟩
        · simp only [i', if_neg c]; exact ⟨hi j, q j⟩
      obtain ⟨s, sm, s0, hs⟩ := exists_monotone_from_zero i' fun j => (hi' j).1
      have := least n (fun j => ⟨(t (i' (s j)), h (s j)), S.trans (hi' _).2 (pt _) (up _)⟩) (fun a b l c => hh _ _ (sm l) (c (tm (hs l.le))))
        fun a j l c => S.cross pb pm l (hi' (s j)).1 (hi' (s j)).2 (c (tm (l.le.trans (hi' (s j)).1)))
      simpa only [s0] using this
  · have ne : splice g (t 0) p (t 0) ≠ g (t 0) := by
      rw [show splice g (t 0) p (t 0) = p 0 from splice_add 0]
      exact fun e => S.wf.irrefl.irrefl _ (e ▸ pt 0 : part (g (t 0)) (g (t 0)))
    have kt : k ≤ t 0 := not_lt.mp fun l => ne (e _ l)
    refine ⟨?_, fun j hj => ?_⟩
    · rcases kt.lt_or_eq with l | rfl
      · rw [splice_lt l]; exact .inl rfl
      · rw [show splice g (t 0) p (t 0) = p 0 from splice_add 0]; exact .inr ⟨pt 0, up 0⟩
    · rcases splice_cases (t 0) j with l | ⟨j, rfl⟩
      · exact ⟨j, hj, .inl (splice_lt l)⟩
      · rw [splice_add]; exact ⟨t j, kt.trans (t0 j), .inr ⟨pt j, up j⟩⟩
  · have := congrFun e (t 0)
    rw [show splice g (t 0) p (t 0) = p 0 from splice_add 0] at this
    exact S.wf.irrefl.irrefl _ (this ▸ pt 0 : part (g (t 0)) (g (t 0)))
end

/-- No tight refinement of `g` changes a term before the place `n`. -/
def Settled (le part : X → X → Prop) (label : X → Λ) (n : ℕ) (g : ℕ → X) : Prop :=
  Tight le part label g ∧ ∀ g', Tight le part label g' → Refines part label g' g → ∀ i < n, g' i = g i

/-- **One more place can be settled**, since `part` is well-founded. -/
theorem Settled.step (S : Parts le part label) {n : ℕ} {g : ℕ → X} (G : Settled le part label n g) :
    ∃ g', Settled le part label (n+1) g' ∧ Refines part label g' g := by
  obtain ⟨_, ⟨g', T, R, rfl⟩, least⟩ := S.wf.has_min {x | ∃ g', Tight le part label g' ∧ Refines part label g' g ∧ g' n = x} ⟨g n, g, G.1, .refl g, rfl⟩
  refine ⟨g', ⟨T, fun f F Rf i hi => ?_⟩, R⟩
  have Rf' := Rf.trans S R
  have below : ∀ i < n, f i = g' i := fun i l => (G.2 f F Rf' i l).trans (G.2 g' T R i l).symm
  rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with l | rfl
  · exact below i l
  · exact (Rf i below).1.resolve_right fun q => least _ ⟨f, F, Rf', rfl⟩ q.1

/-- **The minimality principle.** If `le` has a bad sequence, it has one, `g`, with labels that do not decrease, such that `le` has no bad sequence of parts of terms of `g`. -/
theorem minimality [WellFoundedLT Λ] (S : Parts le part label) (H : ¬ WellQuasiOrdered le) :
    ∃ g, Bad le g ∧ (Monotone fun n => label (g n)) ∧ ∀ h, Bad le h → ¬ ∀ j, ∃ i, part (h j) (g i) := by
  obtain ⟨f₀, h₀⟩ : ∃ f, Bad le f := by rw [wqo_iff] at H; push Not at H; exact H
  obtain ⟨g₀, G₀⟩ := exists_tight S h₀
  have step : ∀ n (g : {g // Settled le part label n g}), ∃ g' : {g // Settled le part label (n+1) g}, Refines part label g'.1 g.1 := fun n g => by
    obtain ⟨g', G, R⟩ := g.2.step S; exact ⟨⟨g', G⟩, R⟩
  choose nx hx using step
  let st : ∀ n, {g // Settled le part label n g} := fun n => Nat.rec ⟨g₀, G₀, fun _ _ _ i h => absurd h (Nat.not_lt_zero i)⟩ nx n
  have ref : ∀ n d, Refines part label (st (n+d)).1 (st n).1 := fun n d => by
    induction d with
    | zero => exact .refl _
    | succ d ih => exact (hx _ (st (n+d))).trans S ih
  obtain ⟨g, hg⟩ := exists_limit (fun n => (st n).1) fun n i l => (st n).2.2 _ (st (n+1)).2.1 (ref n 1) i l
  -- the limit refines all sequences of the construction
  have Rg : ∀ n, Refines part label g (st n).1 := fun n k e => by
    have key : ∀ j, k ≤ j → PartEq part label (g k) ((st n).1 k) ∧ ∃ i ≥ k, PartEq part label (g j) ((st n).1 i) := fun j hj => by
      have R := ref n (j+1) k fun i l => by rw [hg _ i (by omega), e i l]
      rw [hg _ k (by omega)] at R
      have := R.2 j hj
      rw [hg _ j (by omega)] at this
      exact ⟨R.1, this⟩
    exact ⟨(key k le_rfl).1, fun j hj => (key j hj).2⟩
  have T : Tight le part label g := by
    refine ⟨fun i j l => ?_, fun i j l => ?_, fun h k hh h0 hp => ?_⟩
    · rw [← hg (j+1) i (by omega), ← hg (j+1) j (by omega)]; exact (st (j+1)).2.1.bad i j l
    · beta_reduce
      rw [← hg (j+1) i (by omega), ← hg (j+1) j (by omega)]; exact (st (j+1)).2.1.mono l
    · have e := hg (k+1) k (Nat.lt_succ_self k)
      rw [← e] at h0 ⊢
      refine (st (k+1)).2.1.parts h k hh h0 fun j => ?_
      obtain ⟨i, hi, q⟩ := hp j
      obtain ⟨i', hi', q'⟩ := (Rg (k+1) k fun i l => (hg (k+1) i (by omega)).symm).2 i hi
      exact ⟨i', hi', S.part_of q q'⟩
  refine ⟨g, T.bad, T.mono, fun h hh hp => ?_⟩
  obtain ⟨g', T', R', ne⟩ := T.next S hh hp
  exact ne (funext fun i => ((st (i+1)).2.2 g' T' (R'.trans S (Rg (i+1))) i (Nat.lt_succ_self i)).trans (hg _ i (Nat.lt_succ_self i)))
end Minimal

/-! ## 3. Lists: Higman's lemma -/
section Lists
variable {α : Type u} {r : α → α → Prop}

theorem sublistForall₂_of_suffix {l s t : List α} (h : List.SublistForall₂ r l s) : s <:+ t → List.SublistForall₂ r l t := by
  rintro ⟨p, rfl⟩
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons_right ih

/-- **Higman's lemma.** `List.SublistForall₂ r l l'` says that `l` is related term by term to a sublist of `l'`. Mathlib has this for reflexive and transitive relations
(`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`); here `r` need not be transitive. The proof uses the minimality principle with a single label. -/
theorem higman (hr : WellQuasiOrdered r) : WellQuasiOrdered (List.SublistForall₂ r) := by
  by_contra H
  have S : Parts (List.SublistForall₂ r) (fun s l => s <:+ l ∧ s.length < l.length) (fun _ => (0 : ℕ)) :=
    ⟨Subrelation.wf (fun {_ _} h => h.2) (InvImage.wf List.length wellFounded_lt), fun h p _ => sublistForall₂_of_suffix h p.1,
      fun h k _ => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩
  obtain ⟨g, bad, -, least⟩ := minimality S H
  have cons : ∀ n, ∃ a l, g n = a :: l := fun n => by
    rcases e : g n with _ | ⟨a, l⟩
    · exact (bad n (n+1) (by omega) (by rw [e]; exact .nil)).elim
    · exact ⟨a, l, rfl⟩
  choose a l e using cons
  obtain ⟨s, sm, hs⟩ := exists_good_subseq hr a
  refine least (fun n => l (s n)) (fun i j hij h => bad _ _ (sm hij) ?_) fun j => ⟨s j, ?_⟩
  · rw [e, e]; exact .cons (hs i j hij) h
  · rw [e]; exact ⟨List.suffix_cons _ _, Nat.lt_succ_self _⟩

/-- The same as a map of places. -/
theorem exists_strictMono_of_sublistForall₂ {l l' : List α} (h : List.SublistForall₂ r l l') :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i a, l[i]? = some a → ∃ b, l'[k i]? = some b ∧ r a b := by
  induction h with
  | nil => exact ⟨id, strictMono_id, fun i a h => by simp at h⟩
  | cons hab _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    refine ⟨fun i => Nat.casesOn i 0 fun i => k i + 1, strictMono_nat_of_lt_succ fun i => ?_, fun i a e => ?_⟩
    · rcases i with _ | i
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (hk (Nat.lt_succ_self i))
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at e ⊢; exact ⟨_, rfl, e ▸ hab⟩
      · simpa using h i a (by simpa using e)
  | cons_right _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨fun i => k i + 1, fun i j l => Nat.succ_lt_succ (hk l), fun i a e => by simpa using h i a e⟩
end Lists

/-! ## 4. Trees and embeddings -/

/-- **Finite ordered trees** with an element of `α` (a *mark*) at each vertex: the mark of the root and the list of the trees above it. -/
inductive Tree (α : Type u) : Type u
  | node (a : α) (children : List (Tree α)) : Tree α

namespace Tree
variable {α : Type u}
def root : Tree α → α
  | node a _ => a
def children : Tree α → List (Tree α)
  | node _ ts => ts

/-- **Vertices are addresses.** The root has the address `[]`, and the child number `i` (from 0) of the vertex `p` has the address `p ++ [i]`.
`t.mark? p` is the mark at the vertex `p`, and `none` if `t` has no such vertex. So `p <+: q` (`p` is a prefix of `q`) says that `p` is `q` or lies on the way from the root to `q`,
and the lexicographic order `p < q` of lists is the order in which the vertices are met in preorder. -/
def mark? : Tree α → List ℕ → Option α
  | t, [] => some t.root
  | t, i :: p => t.children[i]?.bind fun s => mark? s p

/-- `p` is a vertex of `t`. -/
def Vertex (t : Tree α) (p : List ℕ) : Prop := (t.mark? p).isSome

theorem mark?_nil (t : Tree α) : t.mark? [] = some t.root := by cases t; rfl
theorem mark?_cons {t s : Tree α} {i : ℕ} (h : t.children[i]? = some s) (p : List ℕ) : t.mark? (i :: p) = s.mark? p := by
  cases t; simp only [mark?, h, Option.bind_some]
theorem exists_child {t : Tree α} {i : ℕ} {p : List ℕ} {a : α} (h : t.mark? (i :: p) = some a) : ∃ s, t.children[i]? = some s ∧ s.mark? p = some a := by
  cases t; exact Option.bind_eq_some_iff.mp h
theorem vertex_iff {t : Tree α} {p : List ℕ} : t.Vertex p ↔ ∃ a, t.mark? p = some a := Option.isSome_iff_exists
theorem Vertex.nil (t : Tree α) : t.Vertex [] := vertex_iff.mpr ⟨_, t.mark?_nil⟩
/-- What lies on the way to a vertex is a vertex. -/
theorem Vertex.of_prefix {p q : List ℕ} (h : p <+: q) : ∀ {t : Tree α}, t.Vertex q → t.Vertex p := by
  induction p generalizing q with
  | nil => exact fun {t} _ => .nil t
  | cons i p ih =>
    intro t hq
    obtain ⟨q, rfl, h'⟩ := List.cons_prefix_iff.mp h
    obtain ⟨a, ha⟩ := vertex_iff.mp hq
    obtain ⟨s, hs, ha⟩ := exists_child ha
    rw [Vertex, mark?_cons hs]
    exact ih h' (vertex_iff.mpr ⟨a, ha⟩)
theorem sizeOf_child {t s : Tree α} (h : s ∈ t.children) : sizeOf s < sizeOf t := by
  cases t with
  | node a ts => have := List.sizeOf_lt_of_mem (show s ∈ ts from h); simp only [node.sizeOf_spec]; omega
end Tree
open Tree

variable {α : Type u} {Λ : Type v}

/-- **Embeddings of ordered trees.** `f` sends vertices to vertices and respects the marks. For each vertex `p` the children of `p` go above different children of `f p`, and
in the same order: the child number `i` of `p` goes to the child number `k i` of `f p`, or to a vertex above it, where `k` is strictly increasing. -/
structure Embedding (r : α → α → Prop) (t s : Tree α) (f : List ℕ → List ℕ) : Prop where
  mark : ∀ p a, t.mark? p = some a → ∃ b, s.mark? (f p) = some b ∧ r a b
  child : ∀ p, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, t.Vertex (p ++ [i]) → f p ++ [k i] <+: f (p ++ [i])

/-- **The gap condition.** Each mark has a label `ℓ a`; the label of a vertex that is not the root can be read as the label of the edge below it.
* `gap`: for a child `p ++ [i]` of `p`, all vertices `x` after `f p` on the way to `f (p ++ [i])`, with the last one, have at least the label of `p ++ [i]`;
  in other words, all edges on the way from `f p` to `f (p ++ [i])` have at least the label of the edge from `p` to `p ++ [i]`.
* `base`: all vertices on the way from the root to the image of the root, with the last one, have at least the label of the root. If the root goes to the root, this says that its
  label is at most that of its image. -/
structure GapEmbedding [LE Λ] (ℓ : α → Λ) (r : α → α → Prop) (t s : Tree α) (f : List ℕ → List ℕ) : Prop extends Embedding r t s f where
  gap : ∀ p i a, t.mark? (p ++ [i]) = some a → ∀ x b, f p <+: x → x ≠ f p → x <+: f (p ++ [i]) → s.mark? x = some b → ℓ a ≤ ℓ b
  base : ∀ x b, x <+: f [] → s.mark? x = some b → ℓ t.root ≤ ℓ b

/-! ### What the definition gives -/
/-- Two addresses: one is a prefix of the other, or they part at a vertex `c`. -/
theorem address_cases : ∀ p q : List ℕ, p <+: q ∨ q <+: p ∨ ∃ c i j p' q', i ≠ j ∧ p = c ++ i :: p' ∧ q = c ++ j :: q'
  | [], q => .inl (List.nil_prefix)
  | _ :: _, [] => .inr (.inl List.nil_prefix)
  | i :: p, j :: q => by
    by_cases e : i = j
    · subst e
      rcases address_cases p q with h | h | ⟨c, i', j', p', q', ne, rfl, rfl⟩
      · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact .inr (.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · exact .inr (.inr ⟨i :: c, i', j', p', q', ne, rfl, rfl⟩)
    · exact .inr (.inr ⟨[], i, j, p, q, e, rfl, rfl⟩)

/-- Preorder: an ancestor comes first, and otherwise the vertex in the earlier branch. -/
theorem address_lt_iff : ∀ {p q : List ℕ}, p < q ↔ (p <+: q ∧ p ≠ q) ∨ ∃ c i j p' q', i < j ∧ p = c ++ i :: p' ∧ q = c ++ j :: q'
  | p, [] => by simp
  | [], j :: q => by simp
  | i :: p, j :: q => by
    rw [List.cons_lt_cons_iff, address_lt_iff (p := p) (q := q), List.cons_prefix_cons]
    constructor
    · rintro (h | ⟨rfl, ⟨h, ne⟩ | ⟨c, i', j', p', q', l, rfl, rfl⟩⟩)
      · exact .inr ⟨[], i, j, p, q, h, rfl, rfl⟩
      · exact .inl ⟨⟨rfl, h⟩, fun e => ne (List.cons.inj e).2⟩
      · exact .inr ⟨i :: c, i', j', p', q', l, rfl, rfl⟩
    · rintro (⟨⟨rfl, h⟩, ne⟩ | ⟨_ | ⟨c₀, c⟩, i', j', p', q', l, e, e'⟩)
      · exact .inr ⟨rfl, .inl ⟨h, fun e => ne (by rw [e])⟩⟩
      · simp only [List.nil_append, List.cons.injEq] at e e'
        exact .inl (by omega)
      · simp only [List.cons_append, List.cons.injEq] at e e'
        obtain ⟨rfl, rfl⟩ := e; obtain ⟨rfl, rfl⟩ := e'
        exact .inr ⟨rfl, .inr ⟨c, i', j', p', q', l, rfl, rfl⟩⟩

namespace Embedding
variable {r : α → α → Prop} {t s : Tree α} {f : List ℕ → List ℕ}
theorem vertex (M : Embedding r t s f) {p : List ℕ} (h : t.Vertex p) : s.Vertex (f p) := by
  obtain ⟨a, ha⟩ := vertex_iff.mp h
  obtain ⟨b, hb, _⟩ := M.mark p a ha
  exact vertex_iff.mpr ⟨b, hb⟩
/-- Ancestors go to ancestors. -/
theorem mono (M : Embedding r t s f) {p : List ℕ} (q : List ℕ) (h : t.Vertex (p ++ q)) : f p <+: f (p ++ q) := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton q i ih =>
    rw [← List.append_assoc] at h ⊢
    obtain ⟨k, _, hk⟩ := M.child (p ++ q)
    exact (ih (h.of_prefix (List.prefix_append _ _))).trans ((List.prefix_append _ _).trans (hk i h))
/-- What stands above different children of `c` goes above different children of `f c`, in the same order. -/
theorem branch (M : Embedding r t s f) (c : List ℕ) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i p, t.Vertex (c ++ i :: p) → f c ++ [k i] <+: f (c ++ i :: p) := by
  obtain ⟨k, hk, h⟩ := M.child c
  refine ⟨k, hk, fun i p v => ?_⟩
  have e : c ++ i :: p = c ++ [i] ++ p := by simp
  rw [e] at v ⊢
  exact (h i (v.of_prefix (List.prefix_append _ _))).trans (M.mono p v)
theorem append_singleton_inj {c q : List ℕ} {i j : ℕ} (h : c ++ [i] <+: q) (h' : c ++ [j] <+: q) : i = j := by
  have := List.prefix_of_prefix_length_le h h' (by simp)
  simpa using this
/-- **Ancestors in both directions.** -/
theorem prefix_iff (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) : f p <+: f q ↔ p <+: q := by
  constructor
  · intro h
    rcases address_cases p q with c | ⟨q', rfl⟩ | ⟨c, i, j, p', q', ne, rfl, rfl⟩
    · exact c
    · rcases q' with _ | ⟨i, q'⟩
      · rw [List.append_nil]
      · obtain ⟨k, _, hk⟩ := M.branch q
        have := ((hk i q' hp).trans h).length_le
        rw [List.length_append, List.length_singleton] at this
        omega
    · obtain ⟨k, hk, h'⟩ := M.branch c
      exact (ne (hk.injective (append_singleton_inj ((h' i p' hp).trans h) (h' j q' hq)))).elim
  · rintro ⟨q', rfl⟩; exact M.mono q' hq
theorem injective (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : f p = f q) : p = q :=
  ((M.prefix_iff hp hq).mp (by rw [h])).eq_of_length_le ((M.prefix_iff hq hp).mp (by rw [h])).length_le
/-- **Preorder is kept.** -/
theorem lt (M : Embedding r t s f) {p q : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : p < q) : f p < f q := by
  rcases address_lt_iff.mp h with ⟨h, ne⟩ | ⟨c, i, j, p', q', l, rfl, rfl⟩
  · exact address_lt_iff.mpr (.inl ⟨(M.prefix_iff hp hq).mpr h, fun e => ne (M.injective hp hq e)⟩)
  · obtain ⟨k, hk, h'⟩ := M.branch c
    obtain ⟨x, hx⟩ := h' i p' hp
    obtain ⟨y, hy⟩ := h' j q' hq
    exact address_lt_iff.mpr (.inr ⟨f c, k i, k j, x, y, hk l, by simp [← hx], by simp [← hy]⟩)
/-- **Greatest common ancestors go to greatest common ancestors**: what lies on the ways to `f p` and to `f q` lies on the way to the image of a common ancestor of `p` and `q`. -/
theorem meet (M : Embedding r t s f) {p q x : List ℕ} (hp : t.Vertex p) (hq : t.Vertex q) (h : x <+: f p) (h' : x <+: f q) :
    ∃ c, c <+: p ∧ c <+: q ∧ x <+: f c := by
  rcases address_cases p q with c | c | ⟨c, i, j, p', q', ne, rfl, rfl⟩
  · exact ⟨p, List.prefix_rfl, c, h⟩
  · exact ⟨q, c, List.prefix_rfl, h'⟩
  · refine ⟨c, List.prefix_append _ _, List.prefix_append _ _, ?_⟩
    obtain ⟨k, hk, hh⟩ := M.branch c
    have a := hh i p' hp
    have b := hh j q' hq
    rcases List.prefix_or_prefix_of_prefix h ((List.prefix_append _ _).trans a) with w | ⟨w, rfl⟩
    · exact w
    · rcases w with _ | ⟨m, w⟩
      · rw [List.append_nil]
      · have e : f c ++ [m] <+: f c ++ m :: w := ⟨w, by simp⟩
        exact (ne (hk.injective ((append_singleton_inj a (e.trans h)).trans (append_singleton_inj b (e.trans h')).symm))).elim
end Embedding

/-- The label of a vertex is at most that of its image. -/
theorem GapEmbedding.label_le [LE Λ] {ℓ : α → Λ} {r : α → α → Prop} {t s : Tree α} {f : List ℕ → List ℕ} (F : GapEmbedding ℓ r t s f) {p : List ℕ} {a b : α}
    (ha : t.mark? p = some a) (hb : s.mark? (f p) = some b) : ℓ a ≤ ℓ b := by
  rcases List.eq_nil_or_concat p with rfl | ⟨p, i, rfl⟩
  · rw [mark?_nil] at ha; cases ha; exact F.base _ b List.prefix_rfl hb
  · rw [List.concat_eq_append] at ha hb
    refine F.gap p i a ha _ b (F.mono [i] (vertex_iff.mpr ⟨a, ha⟩)) (fun e => ?_) List.prefix_rfl hb
    have v := vertex_iff.mpr ⟨a, ha⟩
    have := F.injective v (v.of_prefix (List.prefix_append _ _)) e
    simp at this

/-- The identity. -/
theorem GapEmbedding.refl [Preorder Λ] {ℓ : α → Λ} {r : α → α → Prop} (hr : ∀ a, r a a) (t : Tree α) : GapEmbedding ℓ r t t id where
  mark _ a h := ⟨a, h, hr a⟩
  child p := ⟨id, strictMono_id, fun _ _ => List.prefix_rfl⟩
  gap p i a h x b hx ne hx' hb := by
    obtain ⟨_ | ⟨j, y⟩, rfl⟩ := hx
    · simp at ne
    · have e : p ++ j :: y = p ++ [i] := hx'.eq_of_length_le (by simp)
      change t.mark? (p ++ j :: y) = some b at hb
      rw [e, h] at hb; cases hb; exact le_rfl
  base x b hx hb := by
    rw [id, List.prefix_nil] at hx; subst hx
    rw [mark?_nil] at hb; cases hb; exact le_rfl

/-- A vertex `x` after `f c` on the way to `f (c ++ q)` is after `f p` on the way to `f (p ++ [i])`, for a vertex `p ++ [i]` after `c` on the way to `c ++ q`. -/
theorem exists_edge (f : List ℕ → List ℕ) {c x : List ℕ} (q : List ℕ) (h : f c <+: x) (ne : x ≠ f c) (h' : x <+: f (c ++ q))
    (up : ∀ q', q' <+: q → f (c ++ q') <+: f (c ++ q)) :
    ∃ q' i, q' ++ [i] <+: q ∧ f (c ++ q') <+: x ∧ x ≠ f (c ++ q') ∧ x <+: f (c ++ (q' ++ [i])) := by
  -- the shortest beginning of `q` whose image is not before `x`
  have ex : ∃ n, x <+: f (c ++ q.take n) := ⟨q.length, by rwa [List.take_length]⟩
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => ne (by
    have := Nat.find_spec ex
    rw [e, List.take_zero, List.append_nil] at this
    exact this.eq_of_length_le h.length_le)
  have h1 := Nat.find_spec ex
  have h2 := Nat.find_min ex (m := m) (by omega)
  rw [hm] at h1
  have l : m < q.length := by
    by_contra l
    rw [List.take_of_length_le (by omega)] at h2; exact h2 h'
  refine ⟨q.take m, q[m], ?_, (List.prefix_or_prefix_of_prefix h' (up _ (List.take_prefix _ _))).resolve_left h2, fun e => h2 (by rw [← e]), ?_⟩
  · rw [List.take_append_getElem l]; exact List.take_prefix _ _
  · rwa [List.take_append_getElem l]

/-- **Embeddings with the gap condition can be composed.** So for reflexive and transitive `r` the relation of the theorem is reflexive and transitive. -/
theorem GapEmbedding.comp [Preorder Λ] {ℓ : α → Λ} {r : α → α → Prop} (hr : ∀ a b c, r a b → r b c → r a c) {t s w : Tree α} {f g : List ℕ → List ℕ}
    (G : GapEmbedding ℓ r s w g) (F : GapEmbedding ℓ r t s f) : GapEmbedding ℓ r t w fun p => g (f p) := by
  -- a vertex on the way from `g c` to `g d` has at least the label of a vertex on the way from `c` to `d`
  have key : ∀ {c d x b}, c <+: d → s.Vertex d → g c <+: x → x ≠ g c → x <+: g d → w.mark? x = some b →
      ∃ y e, c <+: y ∧ y ≠ c ∧ y <+: d ∧ s.mark? y = some e ∧ ℓ e ≤ ℓ b := by
    rintro c _ x b ⟨q, rfl⟩ v h ne h' hb
    obtain ⟨q', i, hq, h1, h2, h3⟩ := exists_edge g q h ne h' fun q' ⟨q'', e⟩ => by
      subst e; rw [← List.append_assoc] at v ⊢; exact G.mono q'' v
    have hq : c ++ (q' ++ [i]) <+: c ++ q := (List.prefix_append_right_inj c).mpr hq
    obtain ⟨e, he⟩ := vertex_iff.mp (v.of_prefix hq)
    refine ⟨_, e, List.prefix_append _ _, by simp, hq, he, ?_⟩
    rw [← List.append_assoc] at he h3
    exact G.gap _ i e he x b h1 h2 h3 hb
  refine ⟨⟨fun p a h => ?_, fun p => ?_⟩, fun p i a ha x b h ne h' hb => ?_, fun x b h hb => ?_⟩
  · obtain ⟨b, hb, hab⟩ := F.mark p a h
    obtain ⟨c, hc, hbc⟩ := G.mark _ b hb
    exact ⟨c, hc, hr _ _ _ hab hbc⟩
  · obtain ⟨k, hk, h⟩ := F.child p
    obtain ⟨k', hk', h'⟩ := G.branch (f p)
    refine ⟨fun i => k' (k i), hk'.comp hk, fun i v => ?_⟩
    obtain ⟨q, hq⟩ := h i v
    have v' := F.vertex v
    have e : f (p ++ [i]) = f p ++ k i :: q := by rw [← hq]; simp
    beta_reduce
    rw [e] at v' ⊢
    exact h' _ _ v'
  · have v := vertex_iff.mpr ⟨a, ha⟩
    obtain ⟨y, e, h1, h2, h3, he, l⟩ := key (F.mono [i] v) (F.vertex v) h ne h' hb
    exact (F.gap p i a ha y e h1 h2 h3 he).trans l
  · have hr := F.base [] _ List.nil_prefix (mark?_nil s)
    by_cases c : x <+: g []
    · exact hr.trans (G.base x b c hb)
    · have h0 : g [] <+: x := (List.prefix_or_prefix_of_prefix h (G.mono (p := []) (f []) (F.vertex (.nil t)))).resolve_left c
      obtain ⟨y, e, -, -, h3, he, l⟩ := key List.nil_prefix (F.vertex (.nil t)) h0 (fun e => c (by rw [e])) h hb
      exact (F.base y e h3 he).trans l

/-! ## 5. The theorem -/
section Theorem
variable [LinearOrder Λ] {ℓ : α → Λ} {r : α → α → Prop}

/-- `t` goes into `s`; the root of `t` may go to any vertex of `s`, if the labels up to it allow it. -/
def Fits (ℓ : α → Λ) (r : α → α → Prop) (t s : Tree α) : Prop := ∃ f, GapEmbedding ℓ r t s f

/-- **Root to root**: from embeddings of the trees above the root of `t` into trees above the root of `s`, in order. -/
theorem fits_of_children {t s : Tree α} (hr : r t.root s.root) (hl : ℓ t.root ≤ ℓ s.root) (h : List.SublistForall₂ (Fits ℓ r) t.children s.children) :
    ∃ f, GapEmbedding ℓ r t s f ∧ f [] = [] := by
  obtain ⟨k, hk, h⟩ := exists_strictMono_of_sublistForall₂ h
  have ex : ∀ i, ∃ g : List ℕ → List ℕ, ∀ u, t.children[i]? = some u → ∃ w, s.children[k i]? = some w ∧ GapEmbedding ℓ r u w g := fun i => by
    rcases e : t.children[i]? with _ | u
    · exact ⟨id, fun u h => by cases h⟩
    · obtain ⟨w, hw, g, hg⟩ := h i u e
      exact ⟨g, fun u' h => by cases h; exact ⟨w, hw, hg⟩⟩
  choose g hg using ex
  let f : List ℕ → List ℕ := fun p => match p with
    | [] => []
    | i :: p => k i :: g i p
  refine ⟨f, ⟨⟨fun p a hp => ?_, fun p => ?_⟩, fun p i a hp x b hx ne hx' hb => ?_, fun x b hx hb => ?_⟩, rfl⟩
  · rcases p with _ | ⟨i, p⟩
    · rw [mark?_nil] at hp; cases hp; exact ⟨_, mark?_nil s, hr⟩
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg i u hu
      obtain ⟨b, hb, hab⟩ := G.mark p a hp
      exact ⟨b, (mark?_cons hw _).trans hb, hab⟩
  · rcases p with _ | ⟨i, p⟩
    · exact ⟨k, hk, fun i _ => ⟨g i [], rfl⟩⟩
    · rcases e : t.children[i]? with _ | u
      · refine ⟨id, strictMono_id, fun j v => ?_⟩
        obtain ⟨a, ha⟩ := vertex_iff.mp v
        obtain ⟨u, hu, _⟩ := exists_child ha
        rw [e] at hu; cases hu
      · obtain ⟨w, hw, G⟩ := hg i u e
        obtain ⟨m, hm, h⟩ := G.child p
        refine ⟨m, hm, fun j v => ?_⟩
        rw [Vertex, List.cons_append, mark?_cons e] at v
        exact List.cons_prefix_cons.mpr ⟨rfl, h j v⟩
  · rcases p with _ | ⟨j, p⟩
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg i u hu
      rw [mark?_nil] at hp; cases hp
      rcases List.prefix_cons_iff.mp hx' with rfl | ⟨x, rfl, h'⟩
      · exact (ne rfl).elim
      · exact G.base x b h' ((mark?_cons hw x).symm.trans hb)
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg j u hu
      obtain ⟨x, rfl, h'⟩ := List.cons_prefix_iff.mp hx
      exact G.gap p i a hp x b h' (fun e => ne (by rw [e])) (List.cons_prefix_cons.mp hx').2 ((mark?_cons hw x).symm.trans hb)
  · obtain rfl := List.prefix_nil.mp hx
    rw [mark?_nil] at hb; cases hb; exact hl

/-- **Deeper**: from an embedding into a tree above the root. -/
theorem fits_of_child {t s w : Tree α} (hl : ℓ t.root ≤ ℓ s.root) (hw : w ∈ s.children) (h : Fits ℓ r t w) : Fits ℓ r t s := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨f, F⟩ := h
  refine ⟨fun p => n :: f p, ⟨⟨fun p a hp => ?_, fun p => ?_⟩, fun p i a hp x b hx ne hx' hb => ?_, fun x b hx hb => ?_⟩⟩
  · rw [mark?_cons hn]; exact F.mark p a hp
  · obtain ⟨k, hk, h⟩ := F.child p
    exact ⟨k, hk, fun i v => List.cons_prefix_cons.mpr ⟨rfl, h i v⟩⟩
  · obtain ⟨x, rfl, h'⟩ := List.cons_prefix_iff.mp hx
    exact F.gap p i a hp x b h' (fun e => ne (by rw [e])) (List.cons_prefix_cons.mp hx').2 ((mark?_cons hn x).symm.trans hb)
  · rcases List.prefix_cons_iff.mp hx with rfl | ⟨x, rfl, h'⟩
    · rw [mark?_nil] at hb; cases hb; exact hl
    · exact F.base x b h' ((mark?_cons hn x).symm.trans hb)

theorem Fits.label_le {t s : Tree α} (h : Fits ℓ r t s) : ℓ t.root ≤ ℓ s.root := by
  obtain ⟨f, F⟩ := h
  exact F.base [] _ List.nil_prefix s.mark?_nil

/-- `s` is a proper subtree of `t`, and the roots of all trees strictly between them have labels `≥ m`. -/
inductive Above (ℓ : α → Λ) (m : Λ) : Tree α → Tree α → Prop
  | child {s t : Tree α} : s ∈ t.children → Above ℓ m s t
  | step {s u t : Tree α} : Above ℓ m s u → m ≤ ℓ u.root → u ∈ t.children → Above ℓ m s t

theorem Above.weaken {m n : Λ} {s t : Tree α} (h : Above ℓ m s t) (l : n ≤ m) : Above ℓ n s t := by
  induction h with
  | child h => exact .child h
  | step _ k h ih => exact .step ih (l.trans k) h
theorem Above.trans {m : Λ} {s u t : Tree α} (h : Above ℓ m s u) (l : m ≤ ℓ u.root) (k : Above ℓ m u t) : Above ℓ m s t := by
  induction k with
  | child k => exact .step h l k
  | step _ k' k ih => exact .step ih k' k
theorem Above.size {m : Λ} {s t : Tree α} (h : Above ℓ m s t) : sizeOf s < sizeOf t := by
  induction h with
  | child h => exact sizeOf_child h
  | step _ _ h ih => exact ih.trans (sizeOf_child h)
/-- What goes into `s` goes into `t`, if its label is at most all labels on the way. -/
theorem Fits.above {m : Λ} {c s t : Tree α} (h : Above ℓ m s t) (k : Fits ℓ r c s) (l : ℓ c.root ≤ m) (l' : ℓ c.root ≤ ℓ t.root) : Fits ℓ r c t := by
  induction h with
  | child h => exact fits_of_child l' h k
  | step _ h' h ih => exact fits_of_child l' h (ih (l.trans h'))

/-- `s` is a proper subtree of `t`, and no label strictly between them is smaller than both of theirs. -/
def GapPart (ℓ : α → Λ) (s t : Tree α) : Prop := Above ℓ (min (ℓ s.root) (ℓ t.root)) s t

theorem gapParts (ℓ : α → Λ) (r : α → α → Prop) : Parts (Fits ℓ r) (GapPart ℓ) fun t => ℓ t.root where
  wf := Subrelation.wf (fun {_ _} h => Above.size h) (InvImage.wf sizeOf wellFounded_lt)
  up h p l := h.above p (le_min h.label_le l) l
  trans h k l := (h.weaken (le_min (min_le_left _ _) ((min_le_right _ _).trans l))).trans ((min_le_right _ _).trans l)
    (k.weaken (le_min ((min_le_right _ _).trans l) (min_le_right _ _)))

/-- If embeddability is a well-quasi-order on the trees above the roots of the `g n`, then two roots and the lists of trees above them are related. -/
theorem exists_children_good (hr : WellQuasiOrdered r) (g : ℕ → Tree α)
    (H : ∀ h : ℕ → Tree α, (∀ j, ∃ i, h j ∈ (g i).children) → ¬ Bad (Fits ℓ r) h) :
    ∃ i j, i < j ∧ r (g i).root (g j).root ∧ List.SublistForall₂ (Fits ℓ r) (g i).children (g j).children := by
  let Y := {s : Tree α // ∃ i, s ∈ (g i).children}
  have hY : WellQuasiOrdered fun s s' : Y => Fits ℓ r s.1 s'.1 := wqo_iff.mpr fun h => H (fun j => (h j).1) fun j => (h j).2
  let L : ℕ → List Y := fun n => (g n).children.attach.map fun s => ⟨s.1, n, s.2⟩
  have hL : ∀ n, (L n).map Subtype.val = (g n).children := fun n => by
    simp only [L, List.map_map]; exact List.attach_map_subtype_val _
  obtain ⟨i, j, hij, h, h'⟩ := wqo_and_comap hr (higman hY) (fun n => (g n).root) L id
  refine ⟨i, j, hij, h, ?_⟩
  rw [id, id] at h'
  rw [← hL i, ← hL j, List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff]
  exact h'

/-- **The gap theorem, strong gap condition**: the root may go to a vertex above the root, if all labels up to it are at least its own. -/
theorem fits_wqo [WellFoundedLT Λ] (ℓ : α → Λ) (hr : WellQuasiOrdered r) : WellQuasiOrdered (Fits ℓ r) := by
  by_contra H
  obtain ⟨g, bad, mono, least⟩ := minimality (gapParts ℓ r) H
  obtain ⟨i, j, hij, h, h'⟩ := exists_children_good (ℓ := ℓ) hr g fun h hh hb => least h hb fun j => (hh j).imp fun _ h => .child h
  obtain ⟨f, F, _⟩ := fits_of_children h (mono hij.le) h'
  exact bad i j hij ⟨f, F⟩

/-- **The gap theorem for finite ordered trees.** Let `r` be a well-quasi-order on the marks and `ℓ` labels of the marks in a linear well-order. In every infinite sequence of finite
ordered trees there are an earlier tree `t` and a later tree `s` with an embedding `f` of `t` into `s` that sends the root to the root and satisfies the gap condition. -/
theorem gap_theorem [WellFoundedLT Λ] (ℓ : α → Λ) (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun t s : Tree α => ∃ f, GapEmbedding ℓ r t s f ∧ f [] = [] := fun g => by
  have hr' : WellQuasiOrdered fun a b => r a b ∧ ℓ a ≤ ℓ b := wqo_and_comap hr wellQuasiOrdered_le id ℓ
  obtain ⟨s, sm, hs⟩ := exists_good_subseq hr' fun n => (g n).root
  obtain ⟨i, j, hij, h, h'⟩ := exists_children_good (ℓ := ℓ) hr (fun n => g (s n)) fun h _ => wqo_iff.mp (fits_wqo ℓ hr) h
  exact ⟨s i, s j, sm hij, fits_of_children h (hs i j hij).2 h'⟩
end Theorem

/-! ## 6. Special cases -/
section Cases
variable {r : α → α → Prop}

/-- **Kruskal's theorem** for finite ordered trees with marks: a single label. -/
theorem kruskal (hr : WellQuasiOrdered r) : WellQuasiOrdered fun t s : Tree α => ∃ f, Embedding r t s f ∧ f [] = [] := fun g => by
  obtain ⟨i, j, hij, f, F, h⟩ := gap_theorem (fun _ => (0 : ℕ)) hr g
  exact ⟨i, j, hij, f, F.toEmbedding, h⟩

/-- **Finitely many labels, which are kept.** This is H. Friedman's theorem on trees with `n` labels (published by S. Simpson, 1985; compared with the statement in A. Freund,
arXiv 2003.02714, only), for ordered trees and with the root sent to the root. -/
theorem gap_finite [LinearOrder Λ] [Finite Λ] : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id Eq t s f ∧ f [] = [] :=
  gap_theorem id (Finite.wellQuasiOrdered Eq)

/-- The same with a further mark at each vertex: the label is kept, the marks are related. -/
theorem gap_finite_marks [LinearOrder Λ] [Finite Λ] (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun t s : Tree (Λ × α) => ∃ f, GapEmbedding Prod.fst (fun a b => a.1 = b.1 ∧ r a.2 b.2) t s f ∧ f [] = [] :=
  gap_theorem Prod.fst (wqo_and_comap (Finite.wellQuasiOrdered Eq) hr Prod.fst Prod.snd)

/-- **Labels in a linear well-order, no other marks.** The relation on the marks is `≤`; `GapEmbedding.base` and `gap` contain it already. -/
theorem gap_labels [LinearOrder Λ] [WellFoundedLT Λ] : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] :=
  gap_theorem id wellQuasiOrdered_le
/-- **Labels are natural numbers.** -/
theorem gap_nat : WellQuasiOrdered fun t s : Tree ℕ => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] := gap_labels
/-- **Labels are ordinals.** -/
theorem gap_ordinal : WellQuasiOrdered fun t s : Tree Ordinal.{v} => ∃ f, GapEmbedding id (· ≤ ·) t s f ∧ f [] = [] := gap_labels

/-- For a linear order of labels "well-ordered" is also necessary: trees with one vertex show it. -/
theorem wellFounded_of_gap [LinearOrder Λ] (H : WellQuasiOrdered fun t s : Tree Λ => ∃ f, GapEmbedding id (fun _ _ => True) t s f) : WellFoundedLT Λ := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  obtain ⟨i, j, hij, f, F⟩ := H fun n => .node (g n) []
  exact absurd (F.base [] _ List.nil_prefix (mark?_nil _)) (not_le.mpr (g.map_rel_iff.mpr hij))

/-- The word `l` as a tree: a root without a letter, and the letters as its children. -/
def ofWord (l : List α) : Tree (Option α) := .node none (l.map fun a => .node (some a) [])
theorem ofWord_letter {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : (ofWord l).mark? [i] = some (some a) := by
  rw [mark?_cons (s := .node (some a) []) (by simp [ofWord, children, h]), mark?_nil]; rfl
theorem ofWord_mark {l : List α} {i : ℕ} {p : List ℕ} {b : Option α} (h : (ofWord l).mark? (i :: p) = some b) : p = [] ∧ ∃ a, l[i]? = some a ∧ b = some a := by
  obtain ⟨s, hs, h⟩ := exists_child h
  simp only [ofWord, children, List.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  rcases p with _ | ⟨j, p⟩
  · rw [mark?_nil] at h; cases h; exact ⟨rfl, a, ha, rfl⟩
  · obtain ⟨s, hs, _⟩ := exists_child h
    simp [children] at hs

/-- **Higman's lemma from Kruskal's theorem.** Words are trees of height one. `higman` above is used in the proof of the theorem, so this is not a new proof; it shows that the
statement about trees contains the one about words: `k` is a strictly increasing map of places, and the letter at `i` is related to the letter at `k i`. -/
theorem higman_of_kruskal (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun l l' : List α => ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i a, l[i]? = some a → ∃ b, l'[k i]? = some b ∧ r a b := fun g => by
  have hr' : WellQuasiOrdered (Option.Rel r) := fun f => by
    -- along a subsequence all terms are `none`, or none of them is
    obtain ⟨s, sm, hs⟩ := exists_good_subseq (Finite.wellQuasiOrdered (Eq : Bool → Bool → Prop)) fun n => (f n).isSome
    rcases e : f (s 0) with _ | a
    · have h1 := hs 0 1 Nat.one_pos
      have h2 : f (s 1) = none := by rw [e] at h1; simpa using h1.symm
      exact ⟨s 0, s 1, sm Nat.one_pos, by rw [e, h2]; exact .none⟩
    · have : ∀ n, ∃ b, f (s (n+1)) = some b := fun n => Option.isSome_iff_exists.mp (by rw [← hs 0 (n+1) (Nat.succ_pos n), e]; rfl)
      choose b hb using this
      obtain ⟨i, j, hij, h⟩ := hr b
      exact ⟨_, _, sm (Nat.succ_lt_succ hij), by rw [hb, hb]; exact .some h⟩
  obtain ⟨i, j, hij, f, F, hf⟩ := kruskal hr' fun n => ofWord (g n)
  obtain ⟨k, hk, h⟩ := F.child []
  refine ⟨i, j, hij, k, hk, fun n a ha => ?_⟩
  have h1 := ofWord_letter ha
  obtain ⟨b, hb, hab⟩ := F.mark [n] _ h1
  obtain ⟨p, hp⟩ := h n (vertex_iff.mpr ⟨_, h1⟩)
  rw [hf, List.nil_append, List.nil_append] at hp
  rw [← hp] at hb
  obtain ⟨-, b, hb', rfl⟩ := ofWord_mark hb
  cases hab with
  | some hab => exact ⟨b, hb', hab⟩

/-! ### The conditions have content -/
/-- The path with the marks of `l`, from the root up. -/
def path (a : α) : List α → Tree α
  | [] => .node a []
  | b :: l => .node a [path b l]
theorem path_vertex {l : List α} : ∀ {a : α} {p : List ℕ}, (path a l).Vertex p → ∀ i ∈ p, i = 0 := by
  induction l with
  | nil =>
    intro a p h
    rcases p with _ | ⟨i, p⟩
    · simp
    · obtain ⟨b, hb⟩ := vertex_iff.mp h
      obtain ⟨s, hs, _⟩ := exists_child hb
      simp [path, children] at hs
  | cons c l ih =>
    intro a p h
    rcases p with _ | ⟨i, p⟩
    · simp
    · obtain ⟨b, hb⟩ := vertex_iff.mp h
      obtain ⟨s, hs, hb⟩ := exists_child hb
      rcases i with _ | i
      · simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rfl
        · exact ih (vertex_iff.mpr ⟨b, hb⟩) i hi
      · simp [path, children] at hs
/-- **Branches stay apart**: a root with two children has no embedding into a path. -/
theorem fork_not_into_path (a b c d : α) (l : List α) (f : List ℕ → List ℕ) : ¬ Embedding r (.node a [.node b [], .node c []]) (path d l) f := fun F => by
  obtain ⟨k, hk, h⟩ := F.child []
  have v : (Tree.node a [.node b [], .node c []]).Vertex [1] := vertex_iff.mpr ⟨c, rfl⟩
  have h0 := path_vertex ((F.vertex v).of_prefix (h 1 v)) (k 1) (by simp)
  have := hk Nat.one_pos
  omega
/-- **The gap condition is a condition**: the path with the labels 0, 1 goes into the path with the labels 0, 0, 1 as a tree, but not with the gap condition. -/
theorem gap_bites (f : List ℕ → List ℕ) : ¬ (GapEmbedding id Eq (path 0 [1]) (path 0 [0, 1]) f ∧ f [] = []) := fun ⟨F, h0⟩ => by
  have v : (path 0 [1]).mark? [0] = some 1 := rfl
  obtain ⟨b, hb, rfl⟩ := F.mark [0] 1 v
  obtain ⟨k, _, h⟩ := F.child []
  have hk := h 0 (vertex_iff.mpr ⟨_, v⟩)
  rw [h0, List.nil_append] at hk
  have k0 := path_vertex ((F.vertex (vertex_iff.mpr ⟨_, v⟩)).of_prefix hk) (k 0) (by simp)
  rw [k0] at hk
  have := F.gap [] 0 1 v [0] 0 (by rw [h0]; exact List.nil_prefix) (by rw [h0]; simp) hk rfl
  simp at this
theorem kruskal_misses_gap : Embedding Eq (path 0 [1]) (path 0 [0, 1]) (fun p => match p with | [] => [] | _ => [0, 0]) where
  mark p a h := by
    rcases p with _ | ⟨i, p⟩
    · exact ⟨a, h, rfl⟩
    · have hi := path_vertex (vertex_iff.mpr ⟨_, h⟩) i (by simp)
      subst hi
      rcases p with _ | ⟨j, p⟩
      · exact ⟨a, h, rfl⟩
      · obtain ⟨s, hs, h⟩ := exists_child h
        simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs
        obtain ⟨s, hs, _⟩ := exists_child h
        simp [children] at hs
  child p := by
    refine ⟨id, strictMono_id, fun i v => ?_⟩
    have hi := path_vertex v
    rcases p with _ | ⟨j, p⟩
    · rw [hi i (by simp)]; exact ⟨[0], rfl⟩
    · obtain ⟨b, hb⟩ := vertex_iff.mp v
      obtain rfl := hi j (by simp)
      obtain ⟨s, hs, h⟩ := exists_child hb
      simp only [path, children, List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      rcases p with _ | ⟨m, p⟩ <;>
      · obtain ⟨s, hs, _⟩ := exists_child h
        simp [children] at hs
end Cases
end TreeGap

#print axioms TreeGap.minimality
#print axioms TreeGap.gap_theorem
#print axioms TreeGap.kruskal
#print axioms TreeGap.higman_of_kruskal
#print axioms TreeGap.gap_finite
#print axioms TreeGap.gap_finite_marks
#print axioms TreeGap.gap_ordinal
