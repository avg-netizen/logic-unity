import LogicUnity.CrossRepo.RealizeCompletionReverseFixed

/-!
# A minimal completion with a nonminimal projection

The stride-four row fixes entry 36 in a comparison from below.
A reply at most 2^62 then forces the two remaining source entries
at 34 and 35. This fixes the earlier part of the larger input,
while the smaller input still exists on the original tape.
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

variable {vs : List ℕ}

theorem source_pair (b : Admitted tape ys) (m : ys ⊑ input 56 y)
    (d : step.Feasible H ys vs) (g : vs ⊑ [2^62]) :
    read ys 34 = 2^56 ∧ read ys 35 = 2^57 := by
  obtain ⟨r,_,u,v⟩ := fixed_later H b m
  obtain ⟨f,c,rfl⟩ := d
  simp only [asks,List.map_cons,List.map_nil] at g
  rw [top_row] at c
  let A := initial H
  have w : A.act f (read ys 36) ≤ 2^62 := one_le.mp g
  have l : A.crit f = read ys 34 := c.1.choose_spec
  have a : A.act f (read ys 34) = read ys 38 := c.2 0 (by simp [activeRow])
  have t : A.act f (read ys 35) = read ys 39 := c.2 1 (by simp [activeRow])
  have len : ys.length = 41 := b.length.trans (by rw [tape_size])
  have pos := (Nat.zero_le _).trans_lt
    (read_lt b.sorted (show 0 < 34 by decide) (by omega))
  have z := A.crit_fix f 0 (pos.trans_eq l.symm)
  have p := (pointwise_iff m.length_eq).mp m
  exact fixed_sources z ((p 34 (by omega)).trans_eq (data 56 y).at34)
    ((p 35 (by omega)).trans_eq (data 56 y).at35) r.ge
    (a.trans u).ge (t.trans v).ge w

theorem locks (d : step.Feasible H (input 56 y) [2^62]) :
    step.Locks H (input 56 y) [2^62] := by
  refine ⟨d,?_⟩
  intro ys b m vs f g i l
  rw [tape_size] at l
  rcases le_or_gt i 33 with h|h
  · exact small_indices b m h
  obtain ⟨a,t⟩ := source_pair b m f g
  obtain ⟨r,s,u,v⟩ := fixed_later H b m
  interval_cases i
  · exact a.trans (data 56 y).at34.symm
  · exact t.trans (data 56 y).at35.symm
  · exact r.trans (data 56 y).at36.symm
  · exact s.trans (data 56 y).at37.symm
  · exact u.trans (data 56 y).at38.symm
  · exact v.trans (data 56 y).at39.symm

theorem obstruction (H : Leveled) :
    ∃ N, ∀ n > N,
      let P := Force.suffix tape n
      let xs := Force.chart (input 56 (Force.start n)) n
      Step P 38 ∧ Seen H P 38 xs ∧ xs ∉ front H P ∧ ¬ Descends H P 38 := by
  obtain ⟨N,h⟩ := common_roofs H
  refine ⟨N,?_⟩
  intro n l
  have u : n < Force.start n := ((Nat.lt_two_pow_self (n:=n)).trans
    (Nat.lt_two_pow_self (n:=2^n))).trans_le (Force.start_bounds _).1
  obtain ⟨w,⟨g,a⟩,f,b,d⟩ := h _ (lt_trans l u)
  have larger := admitted (p:=56) (by decide) (by decide) w b
  have smaller := admitted (p:=48) (by decide) (by decide) w a
  have stop := locks (feasible b d)
  exact ⟨step.on_extension (Force.original tape n) (Force.valid step.valid n),
    stop.counterexample larger rfl (last_attach ..) (by omega) smaller (input_le _)
      (input_ne _) ((last_attach ..).trans (last_attach ..).symm)⟩

theorem reverse_false (H : Leveled) :
    ∃ P k, Step P k ∧ ∃ zs ∈ front H (target P k), project P k zs ∉ front H P := by
  obtain ⟨N,h⟩ := obstruction H
  obtain ⟨s,⟨zs,m,q⟩,w,_⟩ := h (N+1) (Nat.lt_succ_self N)
  exact ⟨_,_,s,zs,m,by rw [q];exact w⟩

end ReverseExample
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.obstruction
#print axioms LogicUnity.CrossRepo.RealizeCompletion.ReverseExample.reverse_false
