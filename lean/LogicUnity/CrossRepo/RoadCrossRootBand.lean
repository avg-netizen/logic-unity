import LogicUnity.CrossRepo.RoadCrossRootExtend
import LogicUnity.CrossRepo.RoadCrossRootChoose
import LogicUnity.CrossRepo.PointerCoverNormalStable

/-!
# The invariant for a recursively translated position or coefficient

An available stub gives the initial row for the block and permits any
of the small right factors needed by a Cantor term.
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

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}

structure Band (T : ℕ → Pat) (F : O → O) (n : ℕ) (U : Pat) (x : O) : Prop where
  block : Block U x
  factor : factorRows <+: U
  readyAt : InPlace (pb T n) (ready U)
  lo : zr F n ≤ x
  hi : x < zr F (n+1)

theorem Band.higher (h : Band T F k U x) (g : Jumps T F) (l : k≤n) :
    x<zr F (n+1) := h.hi.trans_le (zr_mono g (Nat.succ_le_succ l))

theorem Band.available (h : Band T F k U x) (g : Jumps T F) (l : k≤n) :
    InPlace (pb T n) (initial U) :=
  pb_keep g l (h.readyAt.trans (ready_initial h.block (front_of_factor h.factor)))

theorem Band.letter (h : Band T F k U x) (g : Jumps T F) (l : k≤n)
    (e : (ω:O)^x=x) (t : pick f fuel=some V) :
    Block (product U V) ((ω:O)^(x+f.repr)) ∧
      InPlace (pb T n) (initial (product U V)) := by
  obtain ⟨v,d⟩ := pick_sound t
  rw [opow_add,e]
  exact ⟨h.block.mul v,pb_keep g l (h.readyAt.trans
    (ready_factor h.block (front_of_factor h.factor) (.pre h.factor d)))⟩

theorem seed_band (g : Jumps T F) : Band T F 0 factorRows coreBound := by
  refine ⟨factor_block,List.prefix_refl _,?_,le_rfl,zr_lt g 0⟩
  rw [pb_zero]
  exact .pre (ready_prefix g.toSegment.movePosition (by decide)) (.refl _)

theorem band_move (g : Jumps T F) (h : Band T F n V a) (q : Band T F k W b) (l : k≤n)
    (r : Fits (pb T n) ds (1+x)) :
    Band T F (n+1) (windowTape T (pb T n) V W ds) (sectionAfter F a b x) := by
  have pos : 1<b := strong.trans_le ((zr_mono g (Nat.zero_le k)).trans q.lo)
  have lo : zr F (n+1) < nextOf (level a F b) a := by
    rw [zr_succ]
    exact window_lo g.normal g.eps h.lo pos
  have dW : InPlace (seqB T V n 0) (initial W) := by rw [seqB_zero];exact q.available g l
  have s : Fits (seqB T V n 0) ds (1+x) := by rw [seqB_zero];exact r
  obtain ⟨p,d⟩ := window_spec g h.block (h.available g le_rfl) q.block dW h.hi lo s
  rw [seqB_zero] at p d
  have f : factorRows <+: windowTape T (pb T n) V W ds :=
    List.IsPrefix.trans (pb_factor T n) (digit_prefix ..)
  refine ⟨p,f,d,?_,?_⟩
  · exact lo.le.trans ((next_spec (level_normal g.normal g.eps a b) a).2
      ((section_tail g.normal g.eps a b _).mp ⟨x,rfl⟩))
  have h₀ := pb_block g (n+1)
  obtain ⟨w,o,z⟩ := reach_rank (d.reaches h₀) h₀.rank
  have v : 0<(windowTape T (pb T n) V W ds).length :=
    lt_of_lt_of_le (by decide : 0<factorRows.length) f.length_le
  rw [hasRankRaw_unique z (p.diagonal_rank v).rank] at o
  exact (bigger (p.large v)).trans_le o

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Band.higher
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Band.available
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Band.letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seed_band
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.band_move
