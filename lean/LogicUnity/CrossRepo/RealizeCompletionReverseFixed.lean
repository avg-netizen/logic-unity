import LogicUnity.CrossRepo.RealizeCompletionReverseTape
import LogicUnity.CrossRepo.RealizeCompletionReverseStretch

/-!
# What a chart below the upper input has to retain

Addresses through 33 are at their absolute lower bounds. In the
stride-four row, 1 therefore maps to 2^32. Doubling through the
second source forces the requested value 2^58 at address 36.
Consecutive chart gaps then force the next three values.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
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

namespace ReverseExample
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (Scale minimum_position zero_gap)
open DyadicRows (scaling)

set_option maxRecDepth 4096

variable {ys : List ℕ}

theorem early_input (p y : ℕ) (l : i ≤ 32) : read (input p y) (i+1) = 2^i := by
  rewrite [input_split]
  exact first_read _ l

theorem small_indices (b : Admitted tape ys) (m : ys ⊑ input 56 y) (l : i ≤ 33) :
    read ys i = read (input 56 y) i := by
  have len : ys.length = 41 := b.length.trans (by rw [tape_size])
  refine le_antisymm ((pointwise_iff m.length_eq).mp m _ (by omega)) ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [early_input _ _ (by omega : i ≤ 32)]
    exact (Nat.le_add_left _ _).trans (minimum_position b (by omega))

theorem request_ge (H : Leveled) (b : Admitted tape ys) (m : ys ⊑ input 56 y) :
    2^58 ≤ read ys 36 := by
  have m₀ : copyRow ∈ tape := by simp [tape,prior]
  obtain ⟨g,d⟩ := ((supported_iff H).mp b).2.2.2 copyRow m₀
  let A := initial H
  have c : A.crit g = read ys 1 := d.1.choose_spec
  have u : A.act g (read ys 1) = read ys 33 := d.2 0 (by simp [copyRow])
  have v : A.act g (read ys 27) = read ys 36 := d.2 1 (by simp [copyRow])
  have l : read ys 1 = 1 :=
    (small_indices (i:=1) b m (by decide)).trans (early_input _ _ (by decide : 0 ≤ 32))
  have t : read ys 27 = 2^26 :=
    (small_indices (i:=27) b m (by decide)).trans (early_input _ _ (by decide : 26 ≤ 32))
  have w : read ys 33 = 2^32 :=
    (small_indices (i:=33) b m (by decide)).trans (early_input _ _ (by decide : 32 ≤ 32))
  rw [l] at c
  rw [l,w] at u
  rw [t] at v
  have h : A.act g 0 = 0 := A.crit_fix g _ (by rw [c];decide)
  have r := stretch h 0 26
  rw [pow_zero,Nat.zero_add,u,v] at r
  exact r

theorem fixed_later (H : Leveled) (b : Admitted tape ys) (m : ys ⊑ input 56 y) :
    read ys 36 = 2^58 ∧ read ys 37 = 2^59 ∧
    read ys 38 = 2^60 ∧ read ys 39 = 2^61 := by
  have z : read ys 0 = 0 := small_indices b m (by decide)
  have len : ys.length = 41 := b.length.trans (by rw [tape_size])
  have f := (pointwise_iff m.length_eq).mp m
  have a : read ys 36 = 2^58 :=
    le_antisymm ((f 36 (by rw [len];decide)).trans_eq (data 56 y).at36) (request_ge H b m)
  have c : read ys 37 = 2^59 := by
    refine le_antisymm ((f 37 (by rw [len];decide)).trans_eq (data 56 y).at37) ?_
    have e := zero_gap (i:=36) (j:=37) b z (by decide) (by decide) (by omega)
    rw [a] at e
    exact e
  have d : read ys 38 = 2^60 := by
    refine le_antisymm ((f 38 (by rw [len];decide)).trans_eq (data 56 y).at38) ?_
    have e := zero_gap (i:=37) (j:=38) b z (by decide) (by decide) (by omega)
    rw [c] at e
    exact e
  have g : read ys 39 = 2^61 := by
    refine le_antisymm ((f 39 (by rw [len];decide)).trans_eq (data 56 y).at39) ?_
    have e := zero_gap (i:=38) (j:=39) b z (by decide) (by decide) (by omega)
    rw [d] at e
    exact e
  exact ⟨a,c,d,g⟩

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.request_ge
#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.fixed_later
