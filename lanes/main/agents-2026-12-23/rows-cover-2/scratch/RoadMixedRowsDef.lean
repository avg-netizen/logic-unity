import LogicUnity.CrossRepo.RoadWeakBaseTapText

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 1: the definition

Everything here is read from the rows of a tape: lists of numbers. No source, no value and no parser occurs.
The row number i of U (the first three rows, the stem, are left out) has the *place* i + 4.
* `shp r`: `n` if the row begins with 0; else `a`, `b`, `c` for 4, 5, more entries. `nam a r`: the place that the row r at the place a names: the fourth entry for `n`, else the
  largest of the first three entries below a.
* The *section* of a row s: the rows after s as long as they name places ≥ that of s. `run` goes through the tape and keeps the open sections in a list (`Ent`: place, depth, state).
* A *kid row*: a row `a` that names a row `n`, is followed by a row `n`, and whose place is the first entry of some later row. It counts as lying in the section of the piece before it: its depth is
  one more. In a kid row the rows `n` that name a row `b` or `c` are left out, with their sections.
* **`read U`**: the kept rows in their order, each with its depth and its label. The section of a kept row are the rows after it as long as their depth is larger (`Sec`).
* **`RCov U V`**: a map f of the positions of `read U` into those of `read V` that is increasing, keeps the labels, keeps "is in the section of" in both directions, and keeps the parent of each row with
  a label b, c, nc or nb (`Lab.dir`).
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw

inductive Shp | n | a | b | c deriving DecidableEq, Repr
/-- `n`, `a`, `b`, `c`: the shapes; `k`: a kid row; `g`: a row of shape a that names one of shape b; `nc`, `nb`: a row of shape n that names one of shape c or b. -/
inductive Lab | n | nc | nb | a | k | g | b | c deriving DecidableEq, Repr
/-- The rows whose parent has to be kept. -/
def Lab.dir : Lab → Bool | .nc | .nb | .b | .c => true | _ => false

/-- The first entry. -/
def fe (r : Row × ℕ) : ℕ := r.1.headD 0
def shp (r : Row × ℕ) : Shp := if fe r = 0 then .n else if r.1.length ≤ 4 then .a else if r.1.length = 5 then .b else .c
/-- The place that the row r names, if it stands at the place a. -/
def nam (a : ℕ) (r : Row × ℕ) : ℕ := if fe r = 0 then r.1.getD 3 0 else ((r.1.take 3).filter (· < a)).foldr max 0

/-- An open section: the place of its row, the depth, and 0, or 1 for a kid row, or 2 for a row that is left out. -/
structure Ent where
  pl : ℕ
  dep : ℕ
  st : ℕ
  deriving DecidableEq, Repr

/-- The shape of the row at the place x; `n` for the places below 4. -/
def look (H : List Shp) (x : ℕ) : Shp := if x < 4 then .n else H.getD (x - 4) .n
def lab : Shp → Shp → Bool → Lab
  | .n, .c, _ => .nc
  | .n, .b, _ => .nb
  | .n, _, _ => .n
  | .a, .b, _ => .g
  | .a, _, true => .k
  | .a, _, false => .a
  | .b, _, _ => .b
  | .c, _, _ => .c
def isKid (a : ℕ) (r : Row × ℕ) (t : Shp) (Z : Pat) : Bool :=
  shp r = .a && t = .n && (match Z with | [] => false | q :: _ => shp q = .n) && Z.any (fun q => fe q = a)
/-- The entry for a row at the place a with the label l and the parents st. -/
def ent (a : ℕ) (l : Lab) (st : List Ent) : Ent :=
  let κ := if l = .k then 1 else 0
  match st with
  | [] => ⟨a, κ, κ⟩
  | p :: _ => ⟨a, p.dep + 1 + κ, if p.st = 2 ∨ p.st = 1 ∧ (l = .nc ∨ l = .nb) then 2 else κ⟩
/-- H: the shapes of the rows before; st: the open sections, the last one first. -/
def run : List Shp → List Ent → Pat → List (ℕ × Lab)
  | _, _, [] => []
  | H, st, r :: Z =>
    let a := H.length + 4
    let x := nam a r
    let t := look H x
    let l := lab (shp r) t (isKid a r t Z)
    let st' := st.dropWhile (fun e => x < e.pl)
    let e := ent a l st'
    (if e.st = 2 then [] else [(e.dep, l)]) ++ run (H ++ [shp r]) (e :: st') Z
/-- **The kept rows, with depth and label.** -/
def read (U : Pat) : List (ℕ × Lab) := run [] [] (U.drop 3)

/-! ### The relation -/

def dep (X : List (ℕ × Lab)) (i : ℕ) : ℕ := (X.getD i (0, .n)).1
def lb (X : List (ℕ × Lab)) (i : ℕ) : Lab := (X.getD i (0, .n)).2
/-- j is in the section of i. -/
def Sec (X : List (ℕ × Lab)) (i j : ℕ) : Prop := i < j ∧ ∀ t, i < t → t ≤ j → dep X i < dep X t
/-- i is the parent of j. -/
def Par (X : List (ℕ × Lab)) (i j : ℕ) : Prop := Sec X i j ∧ ∀ t, i < t → t < j → ¬ Sec X t j

/-- f maps the positions of X into those of Y and keeps order, labels, sections, and the parents of direct rows. -/
structure IsMap (X Y : List (ℕ × Lab)) (f : ℕ → ℕ) : Prop where
  bd : ∀ i, i < X.length → f i < Y.length
  lt : ∀ i j, i < j → j < X.length → f i < f j
  lb : ∀ i, i < X.length → lb Y (f i) = lb X i
  sec : ∀ i j, i < X.length → j < X.length → (Sec X i j ↔ Sec Y (f i) (f j))
  par : ∀ i j, i < X.length → j < X.length → (MixedRows.lb X j).dir = true → Par X i j → Par Y (f i) (f j)
/-- **U is covered by V.** -/
def RCov (U V : Pat) : Prop := ∃ f, IsMap (read U) (read V) f

theorem Sec.trans {X : List (ℕ × Lab)} {i j k : ℕ} (h : Sec X i j) (l : Sec X j k) : Sec X i k :=
  ⟨h.1.trans l.1, fun t a b => by
    rcases le_or_gt t j with c | c
    · exact h.2 t a c
    · exact (h.2 j h.1 le_rfl).trans (l.2 t c b)⟩
theorem RCov.refl (U : Pat) : RCov U U := ⟨id, fun _ h => h, fun _ _ h _ => h, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩
theorem RCov.trans {U V W : Pat} : RCov U V → RCov V W → RCov U W := fun ⟨f, h⟩ ⟨g, k⟩ =>
  ⟨g ∘ f, fun i a => k.bd _ (h.bd i a), fun i j a b => k.lt _ _ (h.lt i j a b) (h.bd j b), fun i a => (k.lb _ (h.bd i a)).trans (h.lb i a),
    fun i j a b => (h.sec i j a b).trans (k.sec _ _ (h.bd i a) (h.bd j b)),
    fun i j a b c d => k.par _ _ (h.bd i a) (h.bd j b) (by rw [h.lb j b]; exact c) (h.par i j a b c d)⟩

end LogicUnity.CrossRepo.MixedRows
