import Mathlib.Data.List.Sort
import LogicUnity.TrackA.ForestRank

/-!
# LogicUnity.TrackA.RawBLP

Qi's basic Laver patterns as literal data — lists of integer rows with steps — and his
operations on them, transcribed from R. Qi, "Notes on Laver tables" (arXiv 2501.06733),
Definitions 2.10 (`ap`), 2.12 (`Copied`), 2.15–2.16 (types of the last row), 2.20–2.22
(`comp`, `fullcomp`, `M`, with the correction of 2.22 from the Jiang–Zhang report), 2.24
(the five cases) and 4.10 (the rank).  The transcription follows `code/blp.py` line by
line; `RawBLPVectors.lean` checks it by `decide` against the worked examples of the paper.

Rows are 1-based in the paper: row `i` is the `(i-1)`-th element of the list.

Second half: **Lemma M, rules 1–2, for forest patterns** (notes A-R08, A-R26).  `pat x` is
the pattern of the ordered forest `x` in depth-first order (rows `N(0) = (0,1,2,i,i+1)/2`
for roots and `N(a) = (0,1,2,a,i,i+1)/3` for a child of row `a`).  On these patterns the
raw operations are the forest operations of `ForestRank.lean`:

* `case_node`, `case_pat_limit` — the case is `successor` / `limit`;
* `E_pat` — `E (pat (snoc i c)) m = some (pat (F.E m (snoc i c)))`;
* `raw_theorem_O` — `HasRankRaw (pat x) x.o`: Theorem O from the literal row operations;
* `hasRankRaw_unique` — Qi's rank relation is functional on all raw patterns.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal

/-! ### The data and the operations -/

abbrev Row := List ℕ

/-- A pattern: rows with their steps. -/
abbrev Pat := List (Row × ℕ)

/-- The pattern of 0: rows `(0,1,2)/1` and `(0,1,2,3)/1`. -/
def base : Pat := [([0, 1, 2], 1), ([0, 1, 2, 3], 1)]

/-- `t[-k]`: the `k`-th entry from the end. -/
def fromEnd (t : Row) (k : ℕ) : ℕ := t.getD (t.length - k) 0

/-- Map with a partial function; `none` if it is undefined anywhere. -/
def optMap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, optMap f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- One entry of `ap(s, t, l)` (Definition 2.10). -/
def apEntry (t : Row) (l : ℕ) (x : ℕ) : Option ℕ :=
  if fromEnd t (l + 1) < x then none
  else if x < t.headD 0 then some x
  else if x < fromEnd t (l + 2) then
    (if x ∈ t then some (t.getD (t.idxOf x + l) 0) else none)
  else some (fromEnd t 2 + x - fromEnd t (l + 2))

/-- `ap(s, t, l)`; `none` where undefined. -/
def ap (s t : Row) (l : ℕ) : Option Row :=
  if t.length < l + 2 ∨ fromEnd t (l + 2) = 0 then none else optMap (apEntry t l) s

/-- `p.Copied` for last row `t` of step `l`: rows `t[-l-2] … t[-l-1]-1` are copied by `ap`
and replace the last row. -/
def copiedWith (p : Pat) (t : Row) (l : ℕ) : Option Pat :=
  if t.length < l + 2 ∨ fromEnd t (l + 2) < 1 then none
  else (optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s, r.2)))
      ((p.drop (fromEnd t (l + 2) - 1)).take (fromEnd t (l + 1) - fromEnd t (l + 2)))).map
    (p.dropLast ++ ·)

/-- `p.Copied` (Definition 2.12); `none` if `p` is not copyable. -/
def copied (p : Pat) : Option Pat :=
  if p.length = 2 then none else
  match p.getLast? with
  | none => none
  | some (t, l) => copiedWith p t l

/-- The five cases of Definition 2.24. -/
inductive Case
  | zero | del | successor | limit | M
  deriving DecidableEq, Repr

/-- The type of the last row (Definitions 2.15, 2.16); `M` stands for "transient". -/
def kind (p : Pat) : Case :=
  if p.length = 2 then .zero else
  match p.getLast? with
  | none => .M
  | some (s, l) =>
    if s.take 3 = [0, 1, 2] ∧ s.length = 6 ∧ l = 3 then .limit
    else if s.take 3 = [0, 1, 2] ∧ s.length = 5 then .successor
    else .M

/-- Which clause of Definition 2.24 applies. -/
def case (p : Pat) : Case :=
  if p.length = 2 then .zero else if copied p = none then .del else kind p

/-- One round of `E`: append `(a, n+1, n+2)/1` and copy. -/
def Estep (a : ℕ) (q : Pat) : Option Pat :=
  copied (q ++ [([a, q.length + 1, q.length + 2], 1)])

def Eiter (a : ℕ) : ℕ → Pat → Option Pat
  | 0, q => some q
  | m + 1, q => (Estep a q).bind (Eiter a m)

/-- `p.E(m)`: with `a` the third entry from the end of the last row, delete the last row
and `m` times append `(a, n+1, n+2)/1` and take `Copied`. -/
def E (p : Pat) (m : ℕ) : Option Pat :=
  match p.getLast? with
  | none => none
  | some (t, _) => Eiter (fromEnd t 3) m p.dropLast

/-- A row is suitable for completion: odd length above 3. -/
def suitable (s : Row) : Bool := decide (3 < s.length) && s.length % 2 == 1

/-- `comp(p, i, T)` (Definition 2.20). -/
def comp (p : Pat) (i : ℕ) (T : List ℕ) : Pat :=
  let T := T.insertionSort (· ≤ ·)
  let u := T.length
  if u = 0 then p else
  match p[i - 1]? with
  | none => p
  | some (s, l) =>
    p.take (i - 1)
      ++ (List.range u).map (fun r =>
          (s.take l ++ T.take (r + 1) ++ (s.drop l).dropLast ++ List.range' (i + 1) (r + 1),
            l + r + 1))
      ++ [(s.take l ++ T ++ (s.drop l).dropLast ++ List.range' (i + 1) (u + 1), l + u)]
      ++ (p.drop i).map (fun r => (r.1.map (fun x => if i < x then x + u else x), r.2))

/-- The chain `s[l], row(s[l])[-3], …` down to the first entry `≤ lo`. -/
def chainXs (p : Pat) (lo : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | fuel + 1, x =>
    if lo < x then x :: chainXs p lo fuel (fromEnd (p.getD (x - 1) ([], 0)).1 3) else [x]

/-- `fullcomp(p, i)` (Definition 2.21).  The chain is strictly decreasing in a blp, so the
fuel `s[l]` suffices. -/
def fullcomp (p : Pat) (i : ℕ) : Pat :=
  match p[i - 1]? with
  | none => p
  | some (s, l) =>
    comp p i ((chainXs p (s.getD (l - 1) 0) (s.getD l 0) (s.getD l 0)).drop 1).dropLast

/-- `p.M` (Definition 2.22, corrected): `Copied`, then `fullcomp` at each suitable row of
`p.Copied`, from the last such row to the first. -/
def M (p : Pat) : Option Pat :=
  (copied p).map fun q =>
    ((List.range q.length).reverse.filter (fun k => suitable (q.getD k ([], 0)).1)).foldl
      (fun acc k => fullcomp acc (k + 1)) q

/-- **Qi's rank** (Definition 4.10) as a relation on raw patterns; the supremum is over
`m ≥ 1`. -/
inductive HasRankRaw : Pat → Ordinal.{0} → Prop
  | zero {p : Pat} : case p = .zero → HasRankRaw p 0
  | del {p : Pat} {α : Ordinal.{0}} : case p = .del → HasRankRaw p.dropLast α → HasRankRaw p α
  | succ {p : Pat} {α : Ordinal.{0}} :
      case p = .successor → HasRankRaw p.dropLast α → HasRankRaw p (α + 1)
  | lim {p : Pat} (f : ℕ → Ordinal.{0}) (q : ℕ → Pat) :
      case p = .limit → (∀ m, E p (m + 1) = some (q m)) → (∀ m, HasRankRaw (q m) (f m)) →
      HasRankRaw p (⨆ m, f m)
  | trans {p q : Pat} {α : Ordinal.{0}} : case p = .M → M p = some q → HasRankRaw q α →
      HasRankRaw p α

/-- The rank relation is functional. -/
theorem hasRankRaw_unique {p : Pat} {α β : Ordinal.{0}} (h1 : HasRankRaw p α)
    (h2 : HasRankRaw p β) : α = β := by
  induction h1 generalizing β with
  | zero hc =>
    cases h2 with
    | zero _ => rfl
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | del hc _ ih =>
    cases h2 with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del _ h => exact ih h
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | succ hc _ ih =>
    cases h2 with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ _ h => rw [ih h]
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | lim f q hc hq _ ih =>
    cases h2 with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim g q' _ hq' hg =>
      have : f = g := funext fun m => by
        have e : q m = q' m := Option.some.inj ((hq m).symm.trans (hq' m))
        exact ih m (e ▸ hg m)
      rw [this]
    | trans hc' _ _ => rw [hc] at hc'; cases hc'
  | trans hc hM _ ih =>
    cases h2 with
    | zero hc' => rw [hc] at hc'; cases hc'
    | del hc' _ => rw [hc] at hc'; cases hc'
    | succ hc' _ => rw [hc] at hc'; cases hc'
    | lim _ _ hc' _ _ => rw [hc] at hc'; cases hc'
    | trans _ hM' h =>
      have e := Option.some.inj (hM.symm.trans hM')
      exact ih (e ▸ h)

/-! ### Basic facts about the operations -/

theorem optMap_eq_map {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → optMap f l = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := optMap_eq_map (l := xs) (fun y hy => h y (by simp [hy]))
    simp [optMap, h1, h2]

theorem copied_concat {q : Pat} {t : Row} {l : ℕ} (h : q.length ≠ 1) :
    copied (q ++ [(t, l)]) = copiedWith (q ++ [(t, l)]) t l := by
  unfold copied
  rw [if_neg (by rw [List.length_append]; simp; omega), List.getLast?_concat]

theorem kind_concat {q : Pat} {s : Row} {l : ℕ} (h : q.length ≠ 1) :
    kind (q ++ [(s, l)]) =
      if s.take 3 = [0, 1, 2] ∧ s.length = 6 ∧ l = 3 then .limit
      else if s.take 3 = [0, 1, 2] ∧ s.length = 5 then .successor
      else .M := by
  unfold kind
  rw [if_neg (by rw [List.length_append]; simp; omega), List.getLast?_concat]

theorem E_concat (q : Pat) (t : Row) (l m : ℕ) :
    E (q ++ [(t, l)]) m = Eiter (fromEnd t 3) m q := by
  unfold E
  rw [List.getLast?_concat, List.dropLast_concat]

/-- The shift of a copy with last row `(a, a+d, a+d+1)/1`. -/
def sh (a d x : ℕ) : ℕ := if x < a then x else x + d

theorem apEntry_shift {a d x : ℕ} (hx : x ≤ a + d) :
    apEntry [a, a + d, a + d + 1] 1 x = some (sh a d x) := by
  have e1 : fromEnd [a, a + d, a + d + 1] (1 + 1) = a + d := rfl
  have e2 : fromEnd [a, a + d, a + d + 1] (1 + 2) = a := rfl
  have e4 : ([a, a + d, a + d + 1] : Row).headD 0 = a := rfl
  unfold apEntry
  rw [e1, e2, e4, if_neg (Nat.not_lt.2 hx)]
  by_cases h : x < a
  · simp [sh, h]
  · simp [sh, h]; omega

theorem ap_shift {a d : ℕ} (ha : 0 < a) {s : Row} (hs : ∀ x ∈ s, x ≤ a + d) :
    ap s [a, a + d, a + d + 1] 1 = some (s.map (sh a d)) := by
  have e2 : fromEnd [a, a + d, a + d + 1] (1 + 2) = a := rfl
  have hc : ¬ (([a, a + d, a + d + 1] : Row).length < 1 + 2 ∨ a = 0) := by
    intro h
    rcases h with h | h
    · simp at h
    · omega
  unfold ap
  rw [e2, if_neg hc]
  exact optMap_eq_map fun x hx => apEntry_shift (hs x hx)

/-- Copying a block that starts at row `a` and runs to the end. -/
theorem copied_snoc {pre blk blk' : Pat} {a n : ℕ} (hpre : pre.length + 1 = a)
    (hn : n = pre.length + blk.length) (h2 : 2 ≤ n)
    (hmap : optMap (fun r : Row × ℕ => (ap r.1 [a, n + 1, n + 2] 1).map (fun s => (s, r.2)))
      blk = some blk') :
    copied (pre ++ blk ++ [([a, n + 1, n + 2], 1)]) = some (pre ++ blk ++ blk') := by
  have e1 : fromEnd [a, n + 1, n + 2] (1 + 2) = a := rfl
  have e2 : fromEnd [a, n + 1, n + 2] (1 + 1) = n + 1 := rfl
  have hc : ¬ (([a, n + 1, n + 2] : Row).length < 1 + 2 ∨ a < 1) := by
    intro h
    rcases h with h | h
    · simp at h
    · omega
  have hd : ((pre ++ blk ++ [(([a, n + 1, n + 2] : Row), 1)]).drop (a - 1)).take (n + 1 - a)
      = blk := by
    have h3 : a - 1 = pre.length := by omega
    have h4 : n + 1 - a = blk.length := by omega
    rw [h3, h4, List.append_assoc]; simp
  rw [copied_concat (by rw [List.length_append]; omega)]
  unfold copiedWith
  rw [e1, e2, if_neg hc, hd, hmap]
  simp

/-! ### Forest patterns -/

open F in
/-- Number of nodes. -/
def size : F → ℕ
  | .nil => 0
  | .snoc i k => size i + size k + 1

/-- The row of a node at index `j` whose parent is row `p` (`p = 0`: a root). -/
def nodeRow (p j : ℕ) : Row × ℕ :=
  if p = 0 then ([0, 1, 2, j, j + 1], 2) else ([0, 1, 2, p, j, j + 1], 3)

/-- The rows of a forest whose trees hang under row `p`, the first at index `i`, in
depth-first order. -/
def enc : F → ℕ → ℕ → Pat
  | .nil, _, _ => []
  | .snoc init kids, p, i =>
    enc init p i ++ nodeRow p (i + size init) :: enc kids (i + size init) (i + size init + 1)

/-- The pattern of a forest. -/
def pat (x : F) : Pat := base ++ enc x 0 3

theorem length_enc : ∀ (x : F) (p i : ℕ), (enc x p i).length = size x
  | .nil, _, _ => rfl
  | .snoc init kids, p, i => by
    simp only [enc, size, List.length_append, List.length_cons, length_enc init, length_enc kids]
    omega

theorem size_rep (c : F) (i : F) : ∀ n : ℕ, size (F.rep n i c) = size i + size (F.rep n .nil c)
  | 0 => by simp [F.rep, size]
  | n + 1 => by
    have := size_rep c i n
    simp only [F.rep, size, this]; omega

theorem rep_add (i c : F) (N : ℕ) : ∀ M : ℕ, F.rep (N + M) i c = F.rep M (F.rep N i c) c
  | 0 => rfl
  | M + 1 => by
    show F.snoc (F.rep (N + M) i c) c = F.snoc (F.rep M (F.rep N i c) c) c
    rw [rep_add i c N M]

theorem enc_rep (c i : F) (p j : ℕ) :
    ∀ n : ℕ, enc (F.rep n i c) p j = enc i p j ++ enc (F.rep n .nil c) p (j + size i)
  | 0 => by simp [F.rep, enc]
  | n + 1 => by
    have ih := enc_rep c i p j n
    have hs := size_rep c i n
    show enc (F.snoc (F.rep n i c) c) p j = enc i p j ++ enc (F.snoc (F.rep n .nil c) c) p (j + size i)
    simp only [enc, ih, hs, List.append_assoc, ← Nat.add_assoc]

/-- A row of a shifted copy. -/
def shRow (a d : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map (sh a d), r.2)

theorem shRow_nodeRow {a d p j : ℕ} (ha : 3 ≤ a) (hj : a ≤ j) :
    shRow a d (nodeRow p j) = nodeRow (sh a d p) (j + d) := by
  have h0 : sh a d 0 = 0 := by unfold sh; rw [if_pos (by omega)]
  have h1 : sh a d 1 = 1 := by unfold sh; rw [if_pos (by omega)]
  have h2 : sh a d 2 = 2 := by unfold sh; rw [if_pos (by omega)]
  have h3 : sh a d j = j + d := by unfold sh; rw [if_neg (by omega)]
  have h4 : sh a d (j + 1) = j + d + 1 := by unfold sh; rw [if_neg (by omega)]; omega
  by_cases hp : p = 0
  · subst hp
    simp [shRow, nodeRow, h0, h1, h2, h3, h4]
  · have hp' : sh a d p ≠ 0 := by unfold sh; split_ifs <;> omega
    simp [shRow, nodeRow, hp, hp', h0, h1, h2, h3, h4]

theorem enc_shift {a d : ℕ} (ha : 3 ≤ a) :
    ∀ (x : F) (p i : ℕ), a ≤ i → (enc x p i).map (shRow a d) = enc x (sh a d p) (i + d)
  | .nil, _, _, _ => rfl
  | .snoc init kids, p, i, hi => by
    have h1 := enc_shift (d := d) ha init p i hi
    have h2 := enc_shift (d := d) ha kids (i + size init) (i + size init + 1) (by omega)
    have h3 : sh a d (i + size init) = i + size init + d := by
      unfold sh; rw [if_neg (by omega)]
    have e1 : i + d + size init = i + size init + d := by omega
    have e2 : i + size init + 1 + d = i + size init + d + 1 := by omega
    simp only [enc, List.map_append, List.map_cons, h1, h2, h3,
      shRow_nodeRow ha (show a ≤ i + size init by omega), e1, e2]

theorem enc_le {B : ℕ} (hB : 2 ≤ B) :
    ∀ (x : F) (p i : ℕ), p ≤ B → i + size x ≤ B → ∀ r ∈ enc x p i, ∀ y ∈ r.1, y ≤ B
  | .nil, _, _, _, _ => by intro r hr; simp [enc] at hr
  | .snoc init kids, p, i, hp, hi => by
    simp only [size] at hi
    intro r hr y hy
    simp only [enc, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact enc_le hB init p i hp (by omega) r hr y hy
    · unfold nodeRow at hy
      split_ifs at hy <;> simp at hy <;> omega
    · exact enc_le hB kids _ _ (by omega) (by omega) r hr y hy

/-- One round of `E` on a block of `N` equal trees at the end: the block is doubled. -/
theorem Estep_block {pre : Pat} {c : F} {p a : ℕ} (N : ℕ) (hpre : pre.length + 1 = a)
    (ha : 3 ≤ a) (hp : p < a) :
    Estep a (pre ++ enc (F.rep N .nil c) p a) = some (pre ++ enc (F.rep (N + N) .nil c) p a) := by
  set B := enc (F.rep N .nil c) p a with hB
  have hlen : B.length = size (F.rep N .nil c) := length_enc _ _ _
  set d := size (F.rep N .nil c) with hd
  have hn : (pre ++ B).length = pre.length + B.length := List.length_append
  have hn1 : (pre ++ B).length + 1 = a + d := by omega
  have hn2 : (pre ++ B).length + 2 = a + d + 1 := by omega
  have hmap : optMap (fun r : Row × ℕ =>
      (ap r.1 [a, (pre ++ B).length + 1, (pre ++ B).length + 2] 1).map (fun s => (s, r.2))) B
        = some (B.map (shRow a d)) := by
    rw [hn1, hn2]
    apply optMap_eq_map
    intro r hr
    rw [ap_shift (by omega) (fun y hy =>
      enc_le (B := a + d) (by omega) _ p a (by omega) (by omega) r hr y hy)]
    rfl
  have hsh : sh a d p = p := by unfold sh; rw [if_pos hp]
  unfold Estep
  rw [copied_snoc hpre hn (by omega) hmap, hB, enc_shift ha _ p a le_rfl, hsh, rep_add,
    enc_rep c (F.rep N .nil c) p a N, List.append_assoc]

theorem Eiter_block {pre : Pat} {c : F} {p a : ℕ} (hpre : pre.length + 1 = a) (ha : 3 ≤ a)
    (hp : p < a) : ∀ (m N : ℕ),
    Eiter a m (pre ++ enc (F.rep N .nil c) p a) = some (pre ++ enc (F.rep (N * 2 ^ m) .nil c) p a)
  | 0, N => by simp [Eiter]
  | m + 1, N => by
    show (Estep a (pre ++ enc (F.rep N .nil c) p a)).bind (Eiter a m) = _
    rw [Estep_block N hpre ha hp]
    show Eiter a m (pre ++ enc (F.rep (N + N) .nil c) p a) = _
    rw [Eiter_block hpre ha hp m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

/-- **Lemma M, rule 2**: on the rows of a forest whose last tree has a child, the raw `E`
is the forest operation `F.E`. -/
theorem E_enc (m : ℕ) : ∀ (k : F), k ≠ .nil → ∀ (i0 : F) (p i : ℕ) (pre : Pat),
    pre.length + 1 = i → 3 ≤ i → p < i →
    E (pre ++ enc (.snoc i0 k) p i) m = some (pre ++ enc (F.E m (.snoc i0 k)) p i)
  | .nil, h, _, _, _, _, _, _, _ => absurd rfl h
  | .snoc c' .nil, _, i0, p, i, pre, hpre, hi, hp => by
    have hsplit : pre ++ enc (.snoc i0 (.snoc c' .nil)) p i
        = (pre ++ enc i0 p i) ++ enc (F.rep 1 .nil c') p (i + size i0)
          ++ [nodeRow (i + size i0) (i + size i0 + 1 + size c')] := by
      simp [enc, F.rep, size, List.append_assoc]
    have hrow : fromEnd (nodeRow (i + size i0) (i + size i0 + 1 + size c')).1 3
        = i + size i0 := by
      have h0 : i + size i0 ≠ 0 := by omega
      unfold nodeRow
      rw [if_neg h0]; rfl
    have hpre' : (pre ++ enc i0 p i).length + 1 = i + size i0 := by
      rw [List.length_append, length_enc]; omega
    have hnode : nodeRow (i + size i0) (i + size i0 + 1 + size c')
        = ((nodeRow (i + size i0) (i + size i0 + 1 + size c')).1,
           (nodeRow (i + size i0) (i + size i0 + 1 + size c')).2) := rfl
    rw [hsplit, hnode, E_concat, hrow, Eiter_block hpre' (by omega) (by omega) m 1, F.E_leaf,
      enc_rep c' i0 p i (2 ^ m), one_mul, List.append_assoc]
  | .snoc c' (.snoc d e), _, i0, p, i, pre, hpre, hi, hp => by
    have ih := E_enc m (.snoc d e) (by simp) c' (i + size i0) (i + size i0 + 1)
      (pre ++ enc i0 p i ++ [nodeRow p (i + size i0)])
      (by simp only [List.length_append, length_enc, List.length_singleton]; omega)
      (by omega) (by omega)
    have h1 : ∀ k' : F, pre ++ enc (.snoc i0 k') p i
        = (pre ++ enc i0 p i ++ [nodeRow p (i + size i0)])
          ++ enc k' (i + size i0) (i + size i0 + 1) := by
      intro k'; simp [enc, List.append_assoc]
    rw [F.E_deep, h1 (.snoc c' (.snoc d e)), h1 (F.E m (.snoc c' (.snoc d e))), ih]

/-- `E` on the pattern of a forest whose last tree has a child. -/
theorem E_pat (m : ℕ) (i c : F) (hc : c ≠ .nil) :
    E (pat (.snoc i c)) m = some (pat (F.E m (.snoc i c))) :=
  E_enc m c hc i 0 3 base rfl le_rfl (by norm_num)

/-! ### The case of a forest pattern -/

theorem copied_node_ne_none (X : Pat) (q j : ℕ) :
    copied (base ++ X ++ [nodeRow q j]) ≠ none := by
  have hl : (base ++ X).length ≠ 1 := by simp [base]
  by_cases hq : q = 0
  · subst hq
    show copied (base ++ X ++ [(([0, 1, 2, j, j + 1] : Row), 2)]) ≠ none
    rw [copied_concat hl]
    simp [copiedWith, ap, apEntry, optMap, fromEnd, base]
  · have e : nodeRow q j = (([0, 1, 2, q, j, j + 1] : Row), 3) := by simp [nodeRow, hq]
    rw [e, copied_concat hl]
    simp [copiedWith, ap, apEntry, optMap, fromEnd, base]

/-- **Lemma M, rule 1 and the type in rule 2**: a pattern ending in a node row is of
successor type if the row is a root and of limit type otherwise. -/
theorem case_node (X : Pat) (q j : ℕ) :
    case (base ++ X ++ [nodeRow q j]) = if q = 0 then .successor else .limit := by
  have hl : (base ++ X).length ≠ 1 := by simp [base]
  unfold case
  rw [if_neg (by simp [base]), if_neg (copied_node_ne_none X q j)]
  by_cases hq : q = 0
  · subst hq
    show kind (base ++ X ++ [(([0, 1, 2, j, j + 1] : Row), 2)]) = _
    rw [kind_concat hl]; simp
  · have e : nodeRow q j = (([0, 1, 2, q, j, j + 1] : Row), 3) := by simp [nodeRow, hq]
    rw [e, kind_concat hl]; simp [hq]

theorem pat_snoc_leaf (i : F) :
    pat (.snoc i .nil) = base ++ enc i 0 3 ++ [nodeRow 0 (3 + size i)] := by
  simp [pat, enc, List.append_assoc]

theorem enc_last : ∀ (k : F), k ≠ .nil → ∀ (p i : ℕ), 0 < p → 0 < i →
    ∃ (X : Pat) (q j : ℕ), 0 < q ∧ enc k p i = X ++ [nodeRow q j]
  | .nil, h, _, _, _, _ => absurd rfl h
  | .snoc init .nil, _, p, i, hp, _ => ⟨enc init p i, p, i + size init, hp, by simp [enc]⟩
  | .snoc init (.snoc d e), _, p, i, _, hi => by
    obtain ⟨X, q, j, hq, h⟩ := enc_last (.snoc d e) (by simp) (i + size init)
      (i + size init + 1) (by omega) (by omega)
    exact ⟨enc init p i ++ nodeRow p (i + size init) :: X, q, j, hq, by
      rw [enc, h]; simp⟩

theorem case_pat_limit (i c : F) (hc : c ≠ .nil) : case (pat (.snoc i c)) = .limit := by
  obtain ⟨X, q, j, hq, h⟩ := enc_last c hc (3 + size i) (3 + size i + 1) (by omega) (by omega)
  have e : pat (.snoc i c)
      = base ++ (enc i 0 3 ++ nodeRow 0 (3 + size i) :: X) ++ [nodeRow q j] := by
    simp [pat, enc, h, List.append_assoc]
  rw [e, case_node, if_neg (by omega)]

/-! ### Theorem O from the raw operations -/

/-- The forest rank relation of `ForestRank.lean` is Qi's rank relation on the patterns. -/
theorem raw_of_forest {x : F} {α : Ordinal.{0}} (h : TrackA.HasRank x α) :
    HasRankRaw (pat x) α := by
  induction h with
  | nil => exact HasRankRaw.zero rfl
  | @succ i α _ ih =>
    refine HasRankRaw.succ ?_ ?_
    · rw [pat_snoc_leaf, case_node]; rfl
    · rw [pat_snoc_leaf, List.dropLast_concat]; exact ih
  | @lim i c hc f _ ih =>
    exact HasRankRaw.lim f (fun m => pat (F.E (m + 1) (.snoc i c))) (case_pat_limit i c hc)
      (fun m => E_pat (m + 1) i c hc) ih

/-- **Theorem O from Qi's literal row operations**: the pattern of an ordered forest has
rank `o`, the ordinal sum of `ω ^ (children)`. -/
theorem raw_theorem_O (x : F) : HasRankRaw (pat x) x.o := raw_of_forest (theorem_O x)

/-- Qi's rank of a forest pattern is exactly `o`. -/
theorem raw_rank_forest (x : F) (α : Ordinal.{0}) : HasRankRaw (pat x) α ↔ α = x.o :=
  ⟨fun h => hasRankRaw_unique h (raw_theorem_O x), fun h => h ▸ raw_theorem_O x⟩

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.raw_theorem_O
#print axioms LogicUnity.TrackA.Raw.raw_rank_forest
