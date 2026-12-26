-- Origin: logic-unity, module LogicUnity.TrackA.RawBLP; 69 of 529 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import Mathlib.Tactic

/-! # RawBLP

13 of the 54 declarations of the library file are kept.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal

abbrev Row := List ℕ

/-- A pattern: rows with their steps. -/
abbrev Pat := List (Row × ℕ)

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

end LogicUnity.TrackA.Raw
