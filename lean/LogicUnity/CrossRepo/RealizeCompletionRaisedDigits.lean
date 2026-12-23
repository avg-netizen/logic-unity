import LogicUnity.CrossRepo.RealizeCompletionRaisedLatest
import LogicUnity.CrossRepo.RealizeCompletionForcedSplit

/-!
# Reading individual replies at arbitrary intermediate endpoints

A match at an intermediate endpoint can be studied numerically
without constructing a suffix which forces that endpoint on a tape.
The needed congruence is exact even for an arbitrary pure word.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace Raised
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}


open RealizeTapePointwise (Scale minimum_position zero_gap geometric_iff)
open DyadicRows (Band scaling addr entries entries_read entries_zero last_entries
  initialRows prefix_size Picks prev index row tape)
open ReverseExample (stretch)
variable {f g : (initial H).A}


open RealizeTapePointwise (Returns PosCross returns_pow exp_lt exp_le)
variable {a c x y₀ : ℕ}

open Proofs.III25 AppDyadicCritical AppFiniteSourceSupply
open RealizeLaverLimit (numeral_at lower_half_run)
variable {w : LTerm}
variable {z t : ℕ}

theorem Frame.below (_h : Frame q d) (v : i < d) :
    2^(q+d+i) < 2^(q+(d+d)) := pow_lt (by omega)

theorem base_at (l : 2^(q+d+i) < N) :
    Base q d i (evalL N w) ↔ AtBase w q d i := by
  rw [Base,AppMovingObserver.evalL_residue l,AtBase]

theorem Range.image_iff (h : Range q d n) (H : Leveled) (v : i < d)
    (t : 2^(q+d+i) < N) (a : AtBase w q d 1) :
    Base q d i (evalL N w) ↔ actN N w (2^(q+i)) = 2^(q+d+i) := by
  have r := h.floor.winner_ok H
  have j := r.twice h.toFrame (by omega)
  have s := r.residue h.toFrame (j i v)
  have e := r.residue h.toFrame (j 1 h.room)
  have l := Nat.add_right_cancel (a.trans e.symm)
  let A := initial H
  let f := term A (root H) w
  have room := h.room
  have b := pow_le (show q+i ≤ q+d+i by omega)
  rw [base_at t,finite_image H (b.trans t.le) t]
  constructor
  · intro m
    have k := Nat.add_right_cancel (m.trans s.symm)
    exact same_image H k (b.trans (Nat.le_succ _)) (Nat.lt_succ_self _) (j i v)
  intro u
  have p : 2^q < 2^(q+d+1)+1 := Nat.lt_succ_of_le (pow_le (by omega))
  have c : A.crit f = 2^q := (finite_critical H (w:=w) p).mp
    ((RoadWitnessRigid.same_residue l).1.trans
      ((finite_critical H p (w:=selected q d (d+d))).mpr r.1.choose_spec))
  have z := A.crit_fix f _ ((Nat.two_pow_pos _).trans_eq c.symm)
  have e₁ : A.act f (2^q) = 2^(q+d) :=
    same_image H l p.le (Nat.lt_succ_of_le (pow_le (Nat.le_succ _))) r.first
  let M := 2^(q+d+i)+1
  have b' : 2^(q+d) < M := Nat.lt_succ_of_le (pow_le (Nat.le_add_right _ _))
  have lt := pow_lt (show q < q+d by omega)
  have t' : 2^(q+d+i) < M := Nat.lt_succ_self _
  have c' := (finite_critical H (w:=w) (lt.trans b')).mpr c
  have w₀ := actN_fix ((Nat.two_pow_pos _).trans_eq c'.symm)
  have m (k) (o : k ≤ i) : actN M w (2^(q+k)) = 2^(q+d+k) := by
    have g := (pow_le (Nat.add_le_add_left o (q+d))).trans_lt t'
    exact (finite_image H ((pow_le (show q+k ≤ q+d+k by omega)).trans g.le) g).mpr
      (fill z e₁ u o)
  have eq := block_constant w₀ (c'.trans_lt lt) m t'
  have g : actN M w (2^q) = 2^(q+d) := m 0 (Nat.zero_le _)
  rw [AtBase,RealizeTapePointwise.unchanged
    ((c'.trans_lt lt).trans_le (pow_le (Nat.le_add_right _ _))) (m _ le_rfl) t',eq,
    ←RealizeTapePointwise.unchanged (c'.trans_lt lt) g b']
  exact RealizeRowSolver.residue_at_jump c' g lt b'

theorem dot_base {g : LTerm} (c : 2^(q+d+1) < sigN N g)
    (a : AtBase w q d 1) : AtBase (.dot g w) q d 1 := by
  let k := 2^(q+d+1)+1
  have h : k ≤ N := le_trans c (sigN_le _ _)
  have e : evalL k g = 2^k := (sigN_zero g h).mpr c
  change value (2^k) (evalL k g) (evalL k w) + _ = _
  rw [e,(value_source _).top (evalL_range _ _).1 (evalL_range _ _).2]
  exact a

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.image_iff
