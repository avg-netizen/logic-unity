import LogicUnity.Lanes.AstraA2.Repeat
import LogicUnity.Lanes.AstraA.Named

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

inductive Instruction
  | move (count : ℕ)
  | expand (indexMinusOne : ℕ)
  | cut (length : ℕ)

def Instruction.step : Instruction → Pat → Option Pat
  | .move n,p => moves n p
  | .expand n,p => if Raw.case p = .limit then E p (n+1) else none
  | .cut k,p =>
    let q := p.take k
    if 2 ≤ q.length ∧ (∀ r ∈ q, suitable r.1 = true → Local q r) then some q else none

theorem Instruction.sound {p q : Pat} (s : Instruction) (e : s.step p = some q) : Below q p := by
  cases s with
  | move n => exact below_moves e
  | expand n =>
    simp only [step] at e
    split at e
    · next hc => exact below_E n hc e
    · contradiction
  | cut k =>
    simp only [step] at e

    split at e
    · next h =>
        obtain rfl := Option.some.inj e
        exact below_prefix (stable_of_local h.2) h.1 (List.take_prefix ..)
    · contradiction

def run : List Instruction → Pat → Option Pat
  | [],p => some p
  | s :: ss,p => (s.step p).bind (run ss)

theorem run_sound {p q : Pat} {ss : List Instruction} (h : run ss p = some q) : Below q p := by
  induction ss generalizing p with
  | nil => obtain rfl := Option.some.inj h; exact fun h => ⟨_,le_rfl,h⟩
  | cons s ss ih =>
    obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp h
    exact Below.comp (ih he) (s.sound hz)

/-- Starting with three K siblings, expose each enclosing parent by cutting
the fresh copy immediately after its head. The last cut exposes a root child. -/
def climb (k : ℕ) : List Instruction :=
  [.move 1,.expand 0,.cut k,.move 1,.expand 0,.cut k,.move 1,.cut k,.expand 0,.cut k]

def childClimb (k : ℕ) : List Instruction := [.expand 1,.cut k] ++ climb k

theorem flat_three_below : Below (base ++ crowned 3) (CopyChild.flat 3) :=
  run_sound (ss := climb 9) (by decide)

theorem child_below : Below (base ++ crowned 3) copyWithChild :=
  run_sound (ss := childClimb 9) (by decide)

theorem raw_crown : HasRankRaw (base ++ crowned 3) (siblingOrdinal*ω) := by
  have h := rank_crowned (R := []) (α := 0) (stable_of_local (by decide)) (.zero rfl) (a := 3) rfl
  simpa using h

theorem child_lower_mul {α : O} (h : HasRankRaw copyWithChild α) : siblingOrdinal*ω ≤ α := by
  obtain ⟨β,hle,hβ⟩ := child_below h
  rwa [hasRankRaw_unique hβ raw_crown] at hle

theorem above_lambda : siblingOrdinal < siblingOrdinal*ω := by
  have hpos : 0 < siblingOrdinal := zero_le.trans_lt gamma_one_lt_sibling
  simpa using mul_lt_mul_of_pos_left one_lt_omega0 hpos

/-- The four-row foreign prefix reaches an ordinary chain of depth three. -/
def chain3 := F.snoc .nil (.snoc .nil (.snoc .nil .nil))

theorem rank_of_moves {p q : Pat} {n : ℕ} {α : O} (h : moves n p = some q)
    (hq : HasRankRaw q α) : HasRankRaw p α := by
  induction n generalizing p with
  | zero => exact Option.some.inj h ▸ hq
  | succ n ih =>
    simp only [moves] at h
    split at h
    · next hc =>
        obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp h
        exact .trans hc hz (ih he)
    · contradiction

theorem raw_fourth : HasRankRaw Named.prefix4 (ω^ω) := by
  have h := rank_of_moves (p := Named.prefix4) (q := pat chain3) (n := 4) (by decide) (raw_theorem_O chain3)
  simpa [chain3,F.o] using h

def childBlock (a : ℕ) : Pat := headBlock a ++ [nodeRow (a+4) (a+5)]

theorem first_pair_moves : moves 7 (Named.prefix4 ++ Named.pairs 5 1) =
    some (Named.prefix4 ++ childBlock 5) := by decide

theorem first_pair_lower {α : O} (h : HasRankRaw (Named.prefix4 ++ Named.pairs 5 1) α) :
    siblingOrdinal*ω ≤ α := by
  have cert : Below (Named.prefix4 ++ crowned 5) (Named.prefix4 ++ Named.pairs 5 1) := Below.comp (run_sound (ss := childClimb 11)
    (p := Named.prefix4 ++ childBlock 5) (q := Named.prefix4 ++ crowned 5) (by decide))
    (below_moves first_pair_moves)
  obtain ⟨β,hβ,hr⟩ := cert h
  have H := rank_crowned (R := [nodeRow 0 3,Named.fourth]) (stable_of_local (by decide)) raw_fourth
    (a := 5) rfl
  rw [hasRankRaw_unique hr H] at hβ
  exact (le_add_left le_rfl).trans hβ

theorem bo_lower_mul {α : O} (h : HasRankRaw Named.bo α) : siblingOrdinal*ω ≤ α := by
  obtain ⟨β,hβ,hr⟩ := below_prefix (p := Named.prefix4 ++ Named.pairs 5 1)
    (stable_of_local (by decide)) (by decide) (q := Named.bo) (by decide) h
  exact (first_pair_lower hr).trans hβ

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.raw_crown
#print axioms LogicUnity.Lanes.AstraA2.above_lambda
#print axioms LogicUnity.Lanes.AstraA2.flat_three_below
#print axioms LogicUnity.Lanes.AstraA2.child_lower_mul
#print axioms LogicUnity.Lanes.AstraA2.raw_fourth
#print axioms LogicUnity.Lanes.AstraA2.first_pair_moves
#print axioms LogicUnity.Lanes.AstraA2.bo_lower_mul
