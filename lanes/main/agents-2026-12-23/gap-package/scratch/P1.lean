import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.List.Forall2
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
theorem _root_.WellQuasiOrdered.and_comap {Z : Type*} {r : X → X → Prop} {s : Y → Y → Prop} (hr : WellQuasiOrdered r)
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
end TreeGap
#print axioms TreeGap.minimality
