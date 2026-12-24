import LogicUnity.CrossRepo.RoadMixedFastWord
import Std.Data.HashMap.Lemmas

/-!
# MIXED, FAST 3: a parser with a table and a counter

`parse B U` parses the pattern `U` (without the stem) over the base step `B`. It returns the result of the library's parser and the number of steps that it has counted.

## Cost model

The program is written in the state monad `M`. The state is the table and the counter. The table is a hash map from (stage, pattern) to the result of the parser. The counter only grows by `tick`.

**One step is one pass over one row**: reading it, comparing it with another row, applying a renaming to its labels, copying it, or hashing it. Every function ticks, before it works, at least the number of rows that it will handle, up to a constant factor (at most 12, from the 12 copies of the step before in the next one). The weight `wt B P = |P| + |B| + 20` bounds the rows of the pattern, of the base step of the stage, and of the constant pieces.

* The rows have as many labels as the rows of the input, or at most six if the program builds them. The numbers in them are labels of the input, moved up or down by at most the number of rows in `wt`, or positions.
* Not counted: the search in a bucket of the hash map (one look-up counts as one pass over the pattern), garbage collection, and the arithmetic on indices. The numbers of indices are at most the number of rows.
* The result shares its parts: the counter counts the building of the result, not its size as a tree.
-/

namespace LogicUnity.CrossRepo.RoadMixedFast

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.RoadMixedCost
open BOPath.Above BOPath.Above.Product
open Diagram (baseStep)
open BOGainMultiplication (stub)

abbrev Key := ℕ × Pat

structure St where
  tab : Std.HashMap Key (Option Mixed)
  cnt : ℕ

def M (α : Type) := St → α × St

namespace M

variable {α β : Type}

@[inline] def pure (a : α) : M α := fun s => (a, s)
@[inline] def bind (x : M α) (k : α → M β) : M β := fun s => match x s with | (a, s) => k a s

/-- Count `n` steps. -/
@[inline] def tick (n : ℕ) : M Unit := fun s => ((), { s with cnt := s.cnt + n })
@[inline] def find (key : Key) : M (Option (Option Mixed)) := fun s => (s.tab[key]?, s)
@[inline] def save (key : Key) (v : Option Mixed) : M Unit := fun s => ((), { s with tab := s.tab.insert key v })

end M

def wt (B P : Pat) : ℕ := P.length + B.length + 20

/-- The link whose row is `r`, in one pass. -/
def linkGo (r : Row × ℕ) (top : ℕ) : ℕ → ℕ → List ℕ → Option ℕ
  | _, _, [] => none
  | acc, i, x :: xs => if r == nodeRow acc top then some i else linkGo r top (acc + x) (i + 1) xs

/-- The reader of words; `f` is the parser for the children, `w` the weight. -/
def wordM (f : Pat → M (Option Mixed)) (B : Pat) (o w : ℕ) : ℕ → List ℕ → Pat → M (Option Events)
  | _, _, [] => M.pure (some [])
  | 0, _, _ :: _ => M.pure none
  | n + 1, xs, r :: V =>
    (M.tick (4 * w)).bind fun _ =>
    match linkGo r (o + xs.sum) o 0 xs with
    | some i => (wordM f B o w n (xs ++ [1]) V).bind fun t => M.pure (t.map (.link i :: ·))
    | none =>
      if (r :: V).take B.length = liftAt o xs.sum B then
        let W := (r :: V).drop B.length
        let N := cut (fits (sK o B.length xs.sum) (bK o B.length xs.sum)) (o + xs.sum) W
        (f (rename (bK o B.length xs.sum) (W.take N))).bind fun p =>
        match p with
        | none => M.pure none
        | some p => (wordM f B o w n (xs ++ [B.length + N]) (W.drop N)).bind fun t => M.pure (t.map (.kid p :: ·))
      else M.pure none

/-- One length `i` of the first part. -/
def tryM (f : Pat → M (Option Mixed)) (B U : Pat) (w i : ℕ) : M (Option Mixed) :=
  (M.tick (8 * w)).bind fun _ =>
  let P := U.take i
  let S := extendBase B (4 + i)
  let k := 4 + i + S.length
  let F := P ++ (S ++ atBlock P (4 + i) k)
  if U.take F.length = F then
    (f P).bind fun p =>
    match p with
    | none => M.pure none
    | some p =>
      let W := U.drop F.length
      let s := jump (k - 3) F.length
      let b := unjump F.length
      let N := cut (fits s b) (s 3) W
      let Q := rename b (W.take N)
      (f Q).bind fun q =>
      match q with
      | none => M.pure none
      | some q =>
        let o := 4 + F.length + N
        (wordM f (baseStep (extendBase B) P Q o) o w (W.length - N) [] (W.drop N)).bind fun t => M.pure (t.map (pack p q))
  else M.pure none

/-- All lengths of the first part from `i` on; `V` is what follows. A row that is not the first row of a step is passed over. -/
def goM (f : Pat → M (Option Mixed)) (B U : Pat) (w : ℕ) : ℕ → Pat → M (Option Mixed)
  | _, [] => M.pure none
  | i, r :: V =>
    (M.tick 1).bind fun _ =>
    if r = stub (4 + i) then
      (tryM f B U w i).bind fun t =>
      match t with
      | some t => M.pure (some t)
      | none => goM f B U w (i + 1) V
    else goM f B U w (i + 1) V

/-- The parser: fuel, stage, base step of the stage at slot 5, pattern. -/
def look : ℕ → ℕ → Pat → Pat → M (Option Mixed)
  | 0, _, B, P => (M.tick (wt B P)).bind fun _ => M.pure (if P = factorRows then some .seed else none)
  | n + 1, k, B, P =>
    (M.tick (wt B P)).bind fun _ =>
    if P = factorRows then M.pure (some .seed)
    else if P.take 5 = factorRows ∧ B.length + 19 ≤ P.length then
      (M.find (k, P)).bind fun v =>
      match v with
      | some v => M.pure v
      | none =>
        ((goM (look n k B) B P (wt B P) 0 P).bind fun r =>
          match r with
          | some p => M.pure (some p)
          | none => (look n (k + 1) (raiseBlock B 5) P).bind fun q => M.pure (q.map Mixed.raise)).bind fun v =>
        (M.save (k, P) v).bind fun _ => M.pure v
    else M.pure none

def parse (B U : Pat) : Option Mixed × ℕ :=
  match look (U.length - (B.length + 18)) 0 B U ⟨∅, 0⟩ with
  | (r, s) => (r, s.cnt)

/-! ## What a run does -/

section runs

variable (val : ℕ → Pat → Option Mixed) (dom : Key → Prop) (μ : Key → ℕ) (C : ℕ)

/-- Every entry of the table is right and belongs to a key of the domain. -/
def Good (s : St) : Prop := ∀ key v, s.tab[key]? = some v → v = val key.1 key.2 ∧ dom key

/-- From a good state the program returns `a` and a good state. The counter grows by at most `c`, and by `C` for each new entry; new entries have measure below `m`. -/
structure Runs {α : Type} (x : M α) (a : α) (m c : ℕ) (s : St) : Prop where
  out : (x s).1 = a
  good : Good val dom (x s).2
  size : s.tab.size ≤ (x s).2.tab.size
  cost : (x s).2.cnt + C * s.tab.size ≤ s.cnt + c + C * (x s).2.tab.size
  new : ∀ key, key ∈ (x s).2.tab → key ∈ s.tab ∨ μ key < m

def Run {α : Type} (x : M α) (a : α) (m c : ℕ) : Prop := ∀ s, Good val dom s → Runs val dom μ C x a m c s

variable {val dom μ C} {α β : Type} {x : M α} {a : α} {b : β} {m c c' : ℕ} {k : α → M β}

theorem Run.pure (a : α) : Run val dom μ C (M.pure a) a 0 0 := fun s h => ⟨rfl, h, le_rfl, le_rfl, fun _ h => .inl h⟩

theorem Run.tick (n : ℕ) : Run val dom μ C (M.tick n) () 0 n := fun s h => ⟨rfl, h, le_rfl, le_rfl, fun _ h => .inl h⟩

theorem Run.mono {m' : ℕ} (h : Run val dom μ C x a m c) (hm : m ≤ m') (hc : c ≤ c') : Run val dom μ C x a m' c' := by
  intro s g
  have q := h s g
  exact ⟨q.out, q.good, q.size, by have := q.cost; omega, fun key e => (q.new key e).imp_right fun l => lt_of_lt_of_le l hm⟩

theorem Run.bind {m' : ℕ} (h : Run val dom μ C x a m c) (g : Run val dom μ C (k a) b m' c') (hm : m ≤ m') : Run val dom μ C (x.bind k) b m' (c + c') := by
  intro s gs
  have q := h s gs
  have r := g (x s).2 q.good
  have e : x.bind k s = k a (x s).2 := by rw [← q.out]; rfl
  refine ⟨e ▸ r.out, e ▸ r.good, e ▸ q.size.trans r.size, ?_, ?_⟩
  · rw [e]; have := q.cost; have := r.cost; omega
  · rw [e]; intro key i
    rcases r.new key i with j | j
    · exact (q.new key j).imp_right fun l => lt_of_lt_of_le l hm
    · exact .inr j

theorem Run.map (h : Run val dom μ C x a m c) (φ : α → β) : Run val dom μ C (x.bind fun t => M.pure (φ t)) (φ a) m c :=
  Run.mono (c := c + 0) (h.bind ((Run.pure _).mono (Nat.zero_le _) le_rfl) le_rfl) le_rfl le_rfl

/-- A look-up: the value is in the table, or the program computes it and saves it. The entry pays for the computation. -/
theorem Run.table {key : Key} {v : Option Mixed} {y : M (Option Mixed)} (hv : v = val key.1 key.2) (hd : dom key) (hy : Run val dom μ C y v (μ key) C) :
    Run val dom μ C ((M.find key).bind fun u => match u with
      | some v => M.pure v
      | none => y.bind fun v => (M.save key v).bind fun _ => M.pure v) v (μ key + 1) 0 := by
  intro s gs
  cases e : s.tab[key]? with
  | some u =>
    have : ((M.find key).bind fun u => match u with
      | some v => M.pure v
      | none => y.bind fun v => (M.save key v).bind fun _ => M.pure v) s = (u, s) := by simp only [M.bind, M.find, e, M.pure]
    have hu : u = v := by rw [(gs key u e).1, hv]
    exact ⟨by rw [this]; exact hu, by rw [this]; exact gs, by rw [this], by rw [this]; dsimp only; omega, by rw [this]; exact fun _ h => .inl h⟩
  | none =>
    have q := hy s gs
    have eq : ((M.find key).bind fun u => match u with
      | some v => M.pure v
      | none => y.bind fun v => (M.save key v).bind fun _ => M.pure v) s = (v, ⟨(y s).2.tab.insert key v, (y s).2.cnt⟩) := by
      have := q.out
      simp only [M.bind, M.find, e, M.pure, M.save, this]
    have fresh : key ∉ (y s).2.tab := by
      intro i
      rcases q.new key i with j | j
      · rw [Std.HashMap.mem_iff_isSome_getElem?, e] at j; cases j
      · exact lt_irrefl _ j
    have sz : ((y s).2.tab.insert key v).size = (y s).2.tab.size + 1 := by
      rw [Std.HashMap.size_insert, if_neg fresh]
    refine ⟨by rw [eq], ?_, ?_, ?_, ?_⟩
    · rw [eq]
      intro key' v' h
      dsimp only at h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · next i =>
        have i := beq_iff_eq.mp i
        cases h; subst i; exact ⟨hv, hd⟩
      · exact q.good key' v' h
    · rw [eq]; dsimp only; rw [sz]; have := q.size; omega
    · rw [eq]; dsimp only; rw [sz]; have := q.cost; rw [Nat.mul_add]; omega
    · rw [eq]; intro key' h
      dsimp only at h
      rcases Std.HashMap.mem_insert.mp h with i | i
      · right; rw [← beq_iff_eq.mp i]; omega
      · exact (q.new key' i).imp_right fun l => by omega

end runs

/-! ## The reader of words -/

theorem linkGo_eq (r : Row × ℕ) (top : ℕ) : ∀ (xs : List ℕ) (acc i : ℕ),
    linkGo r top acc i xs = ((List.range xs.length).find? fun j => r == nodeRow (acc + (xs.take j).sum) top).map (i + ·) := by
  intro xs
  induction xs with
  | nil => intro acc i; rfl
  | cons x xs ih =>
    intro acc i
    rw [linkGo, List.length_cons, List.range_succ_eq_map, List.find?_cons]
    by_cases h : (r == nodeRow acc top) = true
    · simp [h]
    · rw [if_neg h, ih]
      simp only [List.take_zero, List.sum_nil, Nat.add_zero, h, List.find?_map, Option.map_map]
      congr 1
      · funext j; simp; omega
      · congr 1; funext j; simp [Nat.add_assoc]

theorem linkGo_at (r : Row × ℕ) (o : ℕ) (xs : List ℕ) : linkGo r (o + xs.sum) o 0 xs = linkAt o xs r := by
  rw [linkGo_eq, linkAt]; simp

section word

variable {val : ℕ → Pat → Option Mixed} {dom : Key → Prop} {μ : Key → ℕ} {C : ℕ}
variable {f : Pat → M (Option Mixed)} {R : Reader} {P : Pat} {m c w o : ℕ}

/-- The payload that the reader cuts out is a segment. -/
theorem kid_seg (ho : 4 < o) {l : ℕ} (hl : 0 < l) (x N : ℕ) (hN : ∀ r ∈ (P.drop (o - 4 + l + x)).take N, fits (sK o l x) (bK o l x) r = true) :
    rename (bK o l x) ((P.drop (o - 4 + l + x)).take N) = seg P (o - 4 + l + x) (o - 4 + l + x + N) := by
  have h := (fit_all _).mpr hN
  have e : rename (unjump (o - 4 + l + x)) (rename (sK o l x) (rename (bK o l x) ((P.drop (o - 4 + l + x)).take N))) = rename (bK o l x) ((P.drop (o - 4 + l + x)).take N) := by
    rw [rename_comp, rename_id (f := fun i => unjump (o - 4 + l + x) (sK o l x i)) fun i => child_back (by omega) x l hl i]
  rw [h] at e
  rw [← e, seg, List.take_drop]

theorem word_run (B : Pat) (hB : 0 < B.length) (ho : 4 < o) (hf : ∀ a b, o - 4 ≤ a → Run val dom μ C (f (seg P a b)) (R (seg P a b)) m c) :
    ∀ (n : ℕ) (xs : List ℕ), Run val dom μ C (wordM f B o w n xs (P.drop (o - 4 + xs.sum))) (wordD R B o n xs (P.drop (o - 4 + xs.sum))) m (n * (4 * w + c)) := by
  intro n
  induction n with
  | zero =>
    intro xs
    cases P.drop (o - 4 + xs.sum) <;> exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | succ n ih =>
    intro xs
    cases hV : P.drop (o - 4 + xs.sum) with
    | nil => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | cons r V =>
      have e : (n + 1) * (4 * w + c) = 4 * w + (c + n * (4 * w + c)) := by ring
      rw [wordM, wordD, linkGo_at, e]
      refine (Run.tick _).bind ?_ (Nat.zero_le _)
      cases linkAt o xs r with
      | some i =>
        have h1 : V = P.drop (o - 4 + (xs ++ [1]).sum) := by
          rw [List.sum_append, List.sum_singleton, ← Nat.add_assoc, ← List.drop_drop, hV]; rfl
        dsimp only
        rw [h1]
        exact ((ih _).map _).mono le_rfl (by omega)
      | none =>
        dsimp only
        split
        swap; · exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
        rw [← hV]
        have h2 : (P.drop (o - 4 + xs.sum)).drop B.length = P.drop (o - 4 + B.length + xs.sum) := by
          rw [List.drop_drop]; congr 1; omega
        rw [h2]
        set N := cut (fits (sK o B.length xs.sum) (bK o B.length xs.sum)) (o + xs.sum) (P.drop (o - 4 + B.length + xs.sum)) with hN
        have hk := kid_seg (P := P) ho hB xs.sum N (by
          intro r m
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
          rw [List.length_take] at hi
          rw [List.getElem_take]
          have hi' := Nat.lt_min.mp hi
          exact (cut_ok hi'.2 hi'.1).1)
        rw [hk]
        refine (hf _ _ (by omega)).bind ?_ le_rfl
        cases R (seg P (o - 4 + B.length + xs.sum) (o - 4 + B.length + xs.sum + N)) with
        | none => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
        | some p =>
          have h3 : (P.drop (o - 4 + B.length + xs.sum)).drop N = P.drop (o - 4 + (xs ++ [B.length + N]).sum) := by
            rw [List.drop_drop, List.sum_append, List.sum_singleton]; congr 1; omega
          rw [h3]
          exact ((ih _).map _).mono le_rfl (by omega)

end word

/-! ## Moves -/

/-- One length `i` of the first part, without state. -/
def tryD (B : Pat) (R : Reader) (U : Pat) (i : ℕ) : Option Mixed :=
  let P := U.take i
  let S := extendBase B (4 + i)
  let k := 4 + i + S.length
  let F := P ++ (S ++ atBlock P (4 + i) k)
  if U.take F.length = F then
    (R P).bind fun p =>
      let W := U.drop F.length
      let s := jump (k - 3) F.length
      let b := unjump F.length
      let N := cut (fits s b) (s 3) W
      let Q := rename b (W.take N)
      (R Q).bind fun q =>
        let o := 4 + F.length + N
        (wordD R (baseStep (extendBase B) P Q o) o (W.length - N) [] (W.drop N)).map (pack p q)
  else none

theorem moveD_try (B : Pat) (R : Reader) (U : Pat) : moveD B R U = (List.range U.length).findSome? (tryD B R U) := rfl

theorem seg_len (U : Pat) (a b : ℕ) : (seg U a b).length = min b U.length - a := by
  rw [seg, rename, List.length_map, List.length_drop, List.length_take]

section move

variable {val : ℕ → Pat → Option Mixed} {dom : Key → Prop} {μ : Key → ℕ} {C : ℕ}
variable {f : Pat → M (Option Mixed)} {R : Reader} {X U B : Pat} {T : ℕ → Pat} {m c w : ℕ}

theorem try_run (hU : U ∈ segs X) (hf : ∀ Q ∈ segs X, Q.length < U.length → Run val dom μ C (f Q) (R Q) m c) {i : ℕ} (hi : i < U.length) :
    Run val dom μ C (tryM f B U w i) (tryD B R U i) m (8 * w + (c + (c + U.length * (4 * w + c)))) := by
  unfold tryM tryD
  refine (Run.tick _).bind ?_ (Nat.zero_le _)
  dsimp only
  set F := U.take i ++ (extendBase B (4 + i) ++ atBlock (U.take i) (4 + i) (4 + i + (extendBase B (4 + i)).length))
  have lF : 0 < F.length := by simp [F, atBlock, extendBy, pairAt]
  split
  swap; · exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  refine (hf _ (take_mem hU i) (by rw [List.length_take]; omega)).bind ?_ le_rfl
  cases R (U.take i) with
  | none => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | some p =>
    simp only [Option.bind_some]
    set N := cut (fits (jump (4 + i + (extendBase B (4 + i)).length - 3) F.length) (unjump F.length)) (jump (4 + i + (extendBase B (4 + i)).length - 3) F.length 3) (U.drop F.length)
    have hQ : rename (unjump F.length) ((U.drop F.length).take N) = seg U F.length (F.length + N) := by rw [seg, List.take_drop]
    rw [hQ]
    refine (hf _ (sub_mem hU _ _) (by rw [seg_len]; omega)).bind ?_ le_rfl
    cases R (seg U F.length (F.length + N)) with
    | none => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    | some q =>
      simp only [Option.bind_some]
      have hV : (U.drop F.length).drop N = U.drop (4 + F.length + N - 4 + ([] : List ℕ).sum) := by
        rw [List.drop_drop, List.sum_nil]; congr 1; omega
      rw [hV]
      have h := word_run (val := val) (dom := dom) (μ := μ) (C := C) (f := f) (R := R) (P := U) (m := m) (c := c) (w := w) (o := 4 + F.length + N)
        (baseStep (extendBase B) (U.take i) (seg U F.length (F.length + N)) (4 + F.length + N)) (base_pos _ _ _ _) (by omega)
        (fun a b ha => hf _ (sub_mem hU _ _) (by rw [seg_len]; omega)) ((U.drop F.length).length - N) []
      exact (h.map _).mono le_rfl (Nat.mul_le_mul_right _ (by rw [List.length_drop]; omega))

/-- A length is possible only if the next row is the first row of a step. -/
theorem try_none (g : Base T) (u : Sound T R) {i : ℕ} (hi : i < U.length) (h : U[i] ≠ stub (4 + i)) : tryD (T 5) R U i = none := by
  unfold tryD
  dsimp only
  split
  swap; · rfl
  next fit =>
  rcases Nat.eq_zero_or_pos i with z | z
  · subst z; rw [List.take_zero, sound_nil u]; rfl
  · exfalso
    obtain ⟨V, e⟩ := g.segm.head (4 + i) (by omega)
    rw [stored g.segm (show 4 < 4 + i by omega)] at e
    have lp : (U.take i).length = i := by rw [List.length_take]; omega
    rw [e] at fit
    have a := congrArg (fun l : Pat => l[i]?) fit
    simp only [List.getElem?_take] at a
    rw [if_pos (by rw [List.length_append, List.length_append, List.length_cons, lp]; omega), List.getElem?_append_right (by omega), lp, Nat.sub_self, List.getElem?_eq_getElem hi] at a
    simp at a
    exact h a

theorem go_run (g : Base T) (u : Sound T R) (hU : U ∈ segs X) (hf : ∀ Q ∈ segs X, Q.length < U.length → Run val dom μ C (f Q) (R Q) m c) :
    ∀ (V : Pat) (i : ℕ), V = U.drop i → Run val dom μ C (goM f (T 5) U w i V) ((List.range' i V.length).findSome? (tryD (T 5) R U)) m
      (V.length * (1 + (8 * w + (c + (c + U.length * (4 * w + c)))))) := by
  intro V
  induction V with
  | nil => intro i _; exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | cons r V ih =>
    intro i h
    have hi : i < U.length := by
      by_contra c
      rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    rw [List.drop_eq_getElem_cons hi] at h
    injection h with h1 h2
    set D := 8 * w + (c + (c + U.length * (4 * w + c))) with hD
    have e : (r :: V).length * (1 + D) = 1 + (D + V.length * (1 + D)) := by rw [List.length_cons]; ring
    rw [e, goM, List.length_cons, List.range'_succ, List.findSome?_cons]
    refine (Run.tick _).bind ?_ (Nat.zero_le _)
    split
    · refine (try_run hU hf hi).bind ?_ le_rfl
      cases tryD (T 5) R U i with
      | some t => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | none => exact ih _ h2
    · next ne =>
      rw [try_none g u hi (h1 ▸ ne)]
      exact (ih _ h2).mono le_rfl (by omega)

theorem move_run (g : Base T) (u : Sound T R) (hU : U ∈ segs X) (hf : ∀ Q ∈ segs X, Q.length < U.length → Run val dom μ C (f Q) (R Q) m c) :
    Run val dom μ C (goM f (T 5) U w 0 U) (moveD (T 5) R U) m (U.length * (1 + (8 * w + (c + (c + U.length * (4 * w + c)))))) := by
  rw [moveD_try, List.range_eq_range']
  exact go_run g u hU hf U 0 rfl

end move

/-! ## The parser -/

/-- The step of stage `k`. -/
def stg (T : ℕ → Pat) : ℕ → ℕ → Pat
  | 0 => T
  | k + 1 => nextBase (stg T k)

theorem stg_base {T : ℕ → Pat} (g : Base T) : ∀ k, Base (stg T k)
  | 0 => g
  | k + 1 => (stg_base g k).next

theorem stg_len (T : ℕ → Pat) : ∀ k, (stg T k 5).length = (T 5).length + 6 * k
  | 0 => rfl
  | k + 1 => by rw [stg, next_len, stg_len T k]; ring

theorem segs_le {X P : Pat} (h : P ∈ segs X) : P.length ≤ X.length := by
  obtain ⟨a, _, k⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp k
  rw [seg_len]; omega

/-- The weight for the whole run. -/
def big (B U : Pat) : ℕ := 2 * U.length + B.length + 20

theorem look_run {T : ℕ → Pat} (g : Base T) (X : Pat) : ∀ (n k : ℕ) (P : Pat), P ∈ segs X → P.length - ((T 5).length + 6 * k + 18) ≤ n → (stg T k 5).length ≤ X.length + (T 5).length →
    Run (fun k P => readRows (stg T k) P) (fun key => key.1 < X.length ∧ key.2 ∈ segs X) (fun key => key.2.length - ((T 5).length + 6 * key.1 + 18)) (20 * big (T 5) X ^ 3)
      (look n k (stg T k 5) P) (readRows (stg T k) P) (P.length - ((T 5).length + 6 * k + 18) + 1) (big (T 5) X) := by
  intro n
  induction n with
  | zero =>
    intro k P hP hn hB
    have z : P.length - ((stg T k 5).length + 18) = 0 := by rw [stg_len]; omega
    have := segs_le hP
    rw [look, readRows, z, descend]
    exact ((Run.tick (wt (stg T k 5) P)).map _).mono (Nat.zero_le _) (by unfold wt big; omega)
  | succ n ih =>
    intro k P hP hn hB
    have lP := segs_le hP
    have gk := stg_base g k
    have lk := stg_len T k
    have hw : wt (stg T k 5) P ≤ big (T 5) X := by unfold wt big; omega
    rw [look, tail_step gk]
    refine Run.mono (c := wt (stg T k 5) P + 0) ((Run.tick _).bind ?_ (Nat.zero_le _)) le_rfl (by omega)
    split
    · exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    next hs =>
    split
    swap; · exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    next hg =>
    have hv : (moveD (stg T k 5) (readRows (stg T k)) P <|> (readRows (nextBase (stg T k)) P).map Mixed.raise) = readRows (stg T k) P := by
      conv_rhs => rw [tail_step gk, if_neg hs, if_pos hg]
    refine Run.table (key := (k, P)) (y := _) hv ⟨by dsimp only; omega, hP⟩ ?_
    dsimp only
    set W := big (T 5) X with hW
    set w := wt (stg T k 5) P
    have mv := move_run (w := w) gk (readRows_sound (stg T k)) hP (m := P.length - ((T 5).length + 6 * k + 18))
      (c := W) (val := fun k P => readRows (stg T k) P) (dom := fun key => key.1 < X.length ∧ key.2 ∈ segs X) (μ := fun key => key.2.length - ((T 5).length + 6 * key.1 + 18)) (C := 20 * W ^ 3)
      (f := look n k (stg T k 5)) (fun Q hQ lQ => (ih k Q hQ (by omega) hB).mono (by omega) le_rfl)
    have W20 : 20 ≤ W := by rw [hW]; unfold big; omega
    have PW : P.length ≤ W := by rw [hW]; unfold big; omega
    refine Run.mono (c := _ + W) (mv.bind (c' := W) ?_ le_rfl) le_rfl ?_
    · cases moveD (stg T k 5) (readRows (stg T k)) P with
      | some p => exact (Run.pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      | none =>
        have r := ih (k + 1) P hP (by omega) (by rw [stg_len]; omega)
        exact (r.mono (by omega) le_rfl).map _
    · calc P.length * (1 + (8 * w + (W + (W + P.length * (4 * w + W))))) + W
          ≤ W * (1 + (8 * W + (W + (W + W * (4 * W + W))))) + W := by gcongr
        _ ≤ 20 * W ^ 3 := by nlinarith [mul_le_mul W20 W20 (by omega) (by omega), Nat.mul_le_mul_right (W ^ 2) W20, Nat.mul_le_mul_right W W20]

theorem tab_size {val : ℕ → Pat → Option Mixed} {X : Pat} {s : St} (h : Good val (fun key => key.1 < X.length ∧ key.2 ∈ segs X) s) : s.tab.size ≤ X.length * (X.length + 1) ^ 2 := by
  classical
  have nd : s.tab.keys.Nodup := Std.HashMap.nodup_keys
  rw [← Std.HashMap.length_keys, ← List.toFinset_card_of_nodup nd]
  refine (Finset.card_le_card (t := Finset.range X.length ×ˢ (segs X).toFinset) fun key m => ?_).trans ?_
  · have m := Std.HashMap.mem_keys.mp (List.mem_toFinset.mp m)
    rw [Std.HashMap.mem_iff_isSome_getElem?] at m
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp m
    have := (h key v e).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr this.1, List.mem_toFinset.mpr this.2⟩
  · rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans (segs_len X).le)

theorem base_self (B : Pat) : extendBase B 5 = B := lift_id 5 B

theorem parse_run {B : Pat} (g : Base (extendBase B)) (U : Pat) :
    (parse B U).1 = readRows (extendBase B) U ∧ (parse B U).2 ≤ big B U + 20 * big B U ^ 3 * (U.length * (U.length + 1) ^ 2) := by
  have r := look_run g U (U.length - (B.length + 18)) 0 U (self_mem U) (by rw [base_self]) (by change (extendBase B 5).length ≤ _; rw [base_self]; omega)
  have e : stg (extendBase B) 0 5 = B := base_self B
  rw [e, base_self] at r
  have q := r ⟨∅, 0⟩ (by intro key v h; simp at h)
  refine ⟨q.out, ?_⟩
  have c := q.cost
  have s := Nat.mul_le_mul_left (20 * big B U ^ 3) (tab_size q.good)
  simp only [Std.HashMap.size_empty, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at c
  exact c.trans (Nat.add_le_add_left s _)

/-- **The parser with a table returns the result of the library's parser.** -/
theorem parse_eq {B : Pat} (g : Base (extendBase B)) (U : Pat) : (parse B U).1 = readRows (extendBase B) U := (parse_run g U).1

/-- **Its number of steps is polynomial.** -/
theorem parse_cost {B : Pat} (g : Base (extendBase B)) (U : Pat) : (parse B U).2 ≤ 20 * (2 * U.length + B.length + 20) ^ 6 := by
  refine (parse_run g U).2.trans ?_
  change _ ≤ 20 * big B U ^ 6
  have h : U.length + 1 ≤ big B U := by unfold big; omega
  set W := big B U
  have h2 : U.length * (U.length + 1) ^ 2 + 1 ≤ W ^ 3 := by
    calc U.length * (U.length + 1) ^ 2 + 1 ≤ (U.length + 1) ^ 3 := by nlinarith [Nat.zero_le U.length]
      _ ≤ W ^ 3 := Nat.pow_le_pow_left h 3
  have h3 : W ≤ 20 * W ^ 3 := by nlinarith [Nat.zero_le W, Nat.pow_le_pow_left (show 1 ≤ W by omega) 2]
  calc W + 20 * W ^ 3 * (U.length * (U.length + 1) ^ 2) ≤ 20 * W ^ 3 * (U.length * (U.length + 1) ^ 2 + 1) := by rw [Nat.mul_add]; omega
    _ ≤ 20 * W ^ 3 * W ^ 3 := Nat.mul_le_mul_left _ h2
    _ = 20 * W ^ 6 := by ring

/-- The parser of tapes; three steps for the stem. -/
def decodeFast (B U : Pat) : Option Mixed × ℕ :=
  if U.take stem.length = stem then (parse B (U.drop stem.length)).map id (· + 3) else (none, 3)

theorem decodeFast_eq {B : Pat} (g : Base (extendBase B)) (U : Pat) : (decodeFast B U).1 = Mixed.Parse.decode B U := by
  unfold decodeFast Mixed.Parse.decode
  split
  · exact parse_eq g _
  · rfl

theorem decodeFast_cost {B : Pat} (g : Base (extendBase B)) (U : Pat) : (decodeFast B U).2 ≤ 20 * (2 * U.length + B.length + 20) ^ 6 := by
  have big' : 3 ≤ 20 * (2 * U.length + B.length + 20) ^ 6 := by have := Nat.one_le_pow 6 (2 * U.length + B.length + 20) (by omega); omega
  unfold decodeFast
  split
  · next h =>
    have l : (U.drop stem.length).length + 3 = U.length := by
      have := congrArg List.length h
      rw [List.length_take] at this
      have e : stem.length = 3 := rfl
      rw [List.length_drop]; omega
    refine (Nat.add_le_add_right (parse_cost g _) 3).trans ?_
    have : 2 * (U.drop stem.length).length + B.length + 20 + 1 ≤ 2 * U.length + B.length + 20 := by omega
    refine le_trans ?_ (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left this 6))
    have := Nat.pow_lt_pow_left (Nat.lt_succ_self (2 * (U.drop stem.length).length + B.length + 20)) (n := 6) (by decide)
    simp only [Nat.succ_eq_add_one] at this; omega
  · exact big'

/-- The condition on the base step, for a step of the library: a finite check of its rows at slot 5. -/
theorem base_of {T : ℕ → Pat} (g : Product.Segment T) (h : Clean (T 5)) : Base T :=
  ⟨g, fun j hj => by rw [shift_five g hj]; exact h.lift (by omega) _⟩

theorem base_ext {T : ℕ → Pat} (g : Base T) : Base (extendBase (T 5)) :=
  base_of ((stored g.segm).segment g.segm) (by rw [base_self]; exact g.clean 5 (by omega))

theorem eps_base : Base epsStep := base_of epsilon_jump.toSegment (by unfold Clean; decide)

end LogicUnity.CrossRepo.RoadMixedFast
