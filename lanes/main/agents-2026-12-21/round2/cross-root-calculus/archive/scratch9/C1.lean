import LogicUnity.CrossRepo.RoadCrossRootCalcClosed

/-!
# CROSS-ROOT: `raise` inside a move at grade 1, and the rank of indexed tapes over a free base
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W : Pat} {a b z : O}

/-! ## (1) Sources built from the seed by `move` and `raise`, with `raise` only over atoms -/

/-- The source of the `move`-core with the same tape: `raise` is admitted over `seed` and
over raised seeds only, moves have no children and empty index word. -/
def core : Mixed → Option Src
  | .seed => some .seed
  | .raise t => if core t = some .seed then some .seed else none
  | .move p q d _ w =>
    if d = 0 ∧ w = [] then (core p).bind fun p' => (core q).bind fun q' => some (.mv p' q')
    else none

theorem core_rows : ∀ (u : Mixed) (s : Src) (T : ℕ → Pat), core u = some s →
    u.rows T = s.term.rows T
  | .seed, s, T, h => by
    obtain rfl : Src.seed = s := Option.some.inj h
    rfl
  | .raise t, s, T, h => by
    rw [core] at h
    by_cases c : core t = some .seed
    · rw [if_pos c] at h
      obtain rfl : Src.seed = s := Option.some.inj h
      rw [Mixed.rows,core_rows t .seed (largeRows T) c]
      rfl
    · rw [if_neg c] at h
      cases h
  | .move p q d kids w, s, T, h => by
    rw [core] at h
    by_cases c : d = 0 ∧ w = []
    · rw [if_pos c] at h
      obtain ⟨p',hp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q',hq,h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl : Src.mv p' q' = s := Option.some.inj h
      obtain ⟨rfl,rfl⟩ := c
      rw [show (Src.mv p' q').term = Mixed.move p'.term q'.term 0 Fin.elim0 [] from rfl,
        Mixed.rows,Mixed.rows,core_rows p p' T hp,core_rows q q' T hq]
      unfold Diagram.following Diagram.baseStep indexed
      rw [build_zero,build_zero]
    · rw [if_neg c] at h
      cases h

theorem core_tape {u : Mixed} {s : Src} (h : core u = some s) (T : ℕ → Pat) :
    u.tape T = s.term.tape T := by
  unfold Mixed.tape
  rw [core_rows u s T h]

/-- **The translation halts on every source of the `move`/`raise` core**, under any number
of outermost `raise`. -/
theorem transSrc_core (g : Jumps T F) (n : ℕ) {u : Mixed} {s : Src} (h : core u = some s) :
    ∃ fuel i, transSrc T fuel ((Mixed.raise^[n] u).tape T) = some i := by
  have e : (Mixed.raise^[n] u).tape T = (Mixed.raise^[n] s.term).tape T := by
    unfold Mixed.tape
    rw [raise_rows,raise_rows,core_rows u s _ h]
  rw [e]
  exact transSrc_total g n s

/-! ## (2) Index words and children: the rank over a free base -/

/-- **Rank of an indexed tape over a free base.** Position block `V`, coefficient block `W`,
any base block `U` in the window, child blocks `D p` of ranks `r p`, an allowed index word:
the indexed tape over the image has the rank of the Mixed move with these parts. -/
theorem indexed_free_base (g : Jumps T F) {d : ℕ} {D : ℕ → Pat} {r : ℕ → O} {w : Word}
    (hV : Block V a) (hW : Block W b) (hU : Block U z) (e : (ω:O)^z = z) (l : 0 < U.length)
    (lo : a ≤ z) (hi : z < nextOf (level a F b) a) (q : ∀ p < d, Block (D p) (r p))
    (v : Allowed (lower d w)) :
    Block (indexed (img T U V W) (inscribe (atBlock V) W T) D d w)
      (sectionAfter F a b (amount r d w)) := by
  have j := linked_level hV hW g
  have blk : Block (img T U V W) (nextOf (level a F b) a) := free_base g hV hW hU e l lo hi
  rw [← offset_next j.normal a] at blk
  have lI : 0 < (img T U V W).length := by
    rw [img,List.length_append]
    omega
  exact advances blk lI j.advances q v

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.core_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.transSrc_core
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indexed_free_base
