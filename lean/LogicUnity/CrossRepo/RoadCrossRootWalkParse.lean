import LogicUnity.CrossRepo.RoadCrossRootWalkSmall

/-!
# CROSS-ROOT: the one-function clause on a parser of the word

`allW` finds its word by a scan over codes `pair p.code (pair q.code (wCode e))`; a step
followed by an index letter already has code 17 850 625. Here the word is read from the rows.

* `closeItems`, `bestLetter`, `parseE`: the segment after the base is read step by step. At
  slot `j`: if the rows continue with the step `L j`, the item is an index step by the source
  with the longest matching image, or else the step alone; if the next row is a closing row
  `nodeRow j₀ j`, the items from slot `j₀` on are closed. The result is the left-nested
  concatenation of the items.
* `allWP b`: for the pairs of sources with codes below `b` whose step begins the segment,
  parse the word and run the attempt `tryAQ` (which checks the tape against the parse).
* `allWP_free`: sound on every input, for every `b`, with no promise.
  `ParsedW`, **`allWP_law : LimitLawOnC (ParsedW b) (allWP b)`**: it returns on every tape
  for which the parser's answer passes the check. That the parser's answer passes on every
  tape of `AllW` with sources below `b` (completeness of the parser) is not proved here.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- An item of the parse: the slot at which it starts and its word. -/
abbrev Item := ℕ × SegE (Option Src)

/-- Close the items from slot `j₀` on (the stack has the last item first): their
concatenation, and the rest of the stack. -/
def closeItems (j₀ : ℕ) : List Item → Option (SegE (Option Src) × List Item)
  | [] => none
  | (st,w)::rest =>
    if st = j₀ then some (w,rest)
    else if j₀ < st then (closeItems j₀ rest).map fun r => (.cat r.1 w,r.2)
    else none

/-- The source with code below `b` and a level whose index step at slot `j` begins the rows,
with the longest image. -/
def bestLetter (b j : ℕ) (L : ℕ → Pat) (rows : Pat) : Option Src :=
  (List.range b).foldl (fun acc c =>
    let s := Src.ofNat c c
    if s.lv4.isSome && decide (Product.placed L (LX s) j <+: rows) &&
        (acc.map fun t : Src => decide ((LX t).length < (LX s).length)).getD true
    then some s else acc) none

/-- The stack as one word: the left-nested concatenation. -/
def finishItems (stack : List Item) : Option (SegE (Option Src)) :=
  match stack.reverse with
  | [] => none
  | (_,w)::ws => some (ws.foldl (fun a x => .cat a x.2) w)

/-- Is the row a closing row at slot `j`; its pointer. -/
def capRow (r : Row × ℕ) (j : ℕ) : Option ℕ :=
  if r.2 = 3 ∧ r.1.take 3 = [0,1,2] ∧ r.1.length = 6 ∧ r.1.getD 4 0 = j then some (r.1.getD 3 0)
  else none

/-- **The parser of the word.** `L` is the step; `j` the current slot. -/
def parseE (b : ℕ) (L : ℕ → Pat) : ℕ → ℕ → Pat → List Item → Option (SegE (Option Src))
  | 0,_,_,_ => none
  | f+1,j,rows,stack =>
    match rows with
    | [] => finishItems stack
    | r::rest =>
      if L j <+: rows then
        match bestLetter b j L rows with
        | some s =>
          parseE b L f (j + (Product.placed L (LX s) j).length)
            (rows.drop (Product.placed L (LX s) j).length) ((j,.atom (some s))::stack)
        | none => parseE b L f (j + (L j).length) (rows.drop (L j).length) ((j,.atom none)::stack)
      else
        match capRow r j with
        | some j₀ =>
          match closeItems j₀ stack with
          | some (w,st) => parseE b L f (j+1) rest ((j₀,.cap w)::st)
          | none => none
        | none => none

/-- The rows between the base and the last row. -/
def segOf (P : Pat) : Pat := (P.drop (3 + (baseOf P).length)).dropLast

/-- One attempt: the pair of sources with codes `c / b`, `c % b`. -/
def bodyP (b : ℕ) (P : Pat) (n c : ℕ) : Option CutAddr :=
  let p := Src.ofNat (c / b) (c / b)
  let q := Src.ofNat (c % b) (c % b)
  if gStep p q (slot (baseOf P)) <+: segOf P then
    (parseE b (gStep p q) ((segOf P).length + 1) (slot (baseOf P)) (segOf P) []).bind fun e =>
      tryAQ P n p q e
  else none

/-- **The one-function clause on the parser.** `b` bounds the codes of the sources (of the
step and of the index letters); the word is not bounded. -/
def allWP (b : ℕ) : LimitCodeC := fun P n => firstSome (bodyP b P n) (b*b)

variable {b n : ℕ} {P : Pat} {i : CutAddr}

/-- **Sound on every input, with no promise.** -/
theorem allWP_free (h : allWP b P n = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  unfold bodyP at hc
  dsimp only at hc
  split at hc
  · obtain ⟨e,_,he⟩ := Option.bind_eq_some_iff.mp hc
    exact tryA_freeQ he
  · cases hc

theorem allWP_safe {x : O} (tg : Target P x) (h : allWP b P n = some i) : denotesC epsStep i x := by
  obtain ⟨y,ry,dy⟩ := allWP_free h
  rwa [hasRankRaw_unique tg.2.1 ry]

/-- The tapes on which the parser's answer passes the check of the attempt. -/
def ParsedW (b : ℕ) (P : Pat) : Prop :=
  ∃ (c : ℕ) (e : SegE (Option Src)), c < b*b ∧
    (Src.ofNat (c / b) (c / b)).lv4.isSome = true ∧ (Src.ofNat (c % b) (c % b)).lv4.isSome = true ∧
    gStep (Src.ofNat (c / b) (c / b)) (Src.ofNat (c % b) (c % b)) (slot (baseOf P)) <+: segOf P ∧
    parseE b (gStep (Src.ofNat (c / b) (c / b)) (Src.ofNat (c % b) (c % b)))
      ((segOf P).length + 1) (slot (baseOf P)) (segOf P) [] = some e ∧
    P = stem ++ closeAt (baseOf P)
      (e.den (advAtoms (gStep (Src.ofNat (c / b) (c / b)) (Src.ofNat (c % b) (c % b))) LX)
        (slot (baseOf P))) ∧
    recognized epsStep (stem ++ baseOf P) = true

theorem allWP_solves (K : ParsedW b P) : ∃ k₀, ∀ n ≥ k₀, (allWP b P n).isSome = true := by
  obtain ⟨c,e,lt,lp,lq,pre,pe,eP,rc⟩ := K
  obtain ⟨w,k⟩ := Option.isSome_iff_exists.mp rc
  obtain ⟨c',⟨n₁,hit⟩,_⟩ := all_namedQ (p:=Src.ofNat (c / b) (c / b))
    (q:=Src.ofNat (c % b) (c % b)) e k
  refine ⟨n₁,fun n hn => firstSome_hits (c:=c) ?_ lt⟩
  unfold bodyP
  dsimp only
  rw [if_pos pre,pe,Option.bind_some]
  unfold tryAQ
  rw [if_pos ⟨lp,lq,eP⟩,k]
  change (((nameHeadQ epsStep 0 _ _ _ _).run n).map _).isSome = true
  rw [(nameHeadQ epsStep 0 _ _ _ _).stays hn hit]
  rfl

/-- **The clause on the parser is sound on every target and returns on `ParsedW b`.** -/
theorem allWP_law (b : ℕ) : LimitLawOnC (ParsedW b) (allWP b) :=
  ⟨fun _ _ tg _ _ h => allWP_safe tg h,fun _ K => allWP_solves K⟩

/-- Every tape on which the parser's answer passes is in the class of `allW`. -/
theorem parsed_class (K : ParsedW b P) : AllW P := by
  obtain ⟨c,e,_,lp,lq,_,_,eP,rc⟩ := K
  exact ⟨baseOf P,_,_,e,lp,lq,eP,rc⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_safe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_solves
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parsed_class
