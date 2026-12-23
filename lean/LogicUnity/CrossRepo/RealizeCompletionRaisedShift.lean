import LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic

/-!
# Exact translation of a column test into the final interval

For b < z < p translate a row x below 2^z by adding 2^p - 2^z.
The translated row hits 2^p in column 2^b precisely when the old
one hits 2^z in that column at its own level. All residues at
levels up to z are unchanged. This is a finite statement.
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

open RealizeTapePointwise (pairWord pair_actions)
variable {z : ℕ}

def move (z p x : ℕ) := 2^p - 2^z + x

theorem move_word (l : z < p) (a : 0 < x) (u : x ≤ 2^z) :
    evalL (p+1) (.dot (pairWord z p) (shiftWord (x-1))) = move z p x := by
  have d := pow_lt l
  have b := pow_le (Nat.le_succ p)
  have e : evalL (p+1) (pairWord z p) = 2^p-2^z :=
    numeral_at (Nat.sub_pos_of_lt d) ((Nat.sub_le _ _).trans b)
  have v : evalL (p+1) (shiftWord (x-1)) = x := numeral_at a (u.trans (d.le.trans b))
  change value (2^(p+1)) (evalL (p+1) (pairWord z p)) (evalL (p+1) (shiftWord (x-1))) = _
  rw [e,v]
  exact lower_half_run (Nat.sub_pos_of_lt d) (Nat.sub_add_cancel d.le) a u

theorem move_image (l : z < p) (t : b < z) :
    actN (p+1) (.dot (pairWord z p) w) b = p ↔ actN (z+1) w b = z := by
  obtain ⟨c,e⟩ := pair_actions l (Nat.lt_succ_self _)
  have f := actN_fix (t.trans_eq c.symm)
  have a := actN_app (p+1) (pairWord z p) w b
  have v := actN_project (M:=z+1) (N:=p+1) (Nat.succ_le_succ l.le) w b
  rw [f] at a
  rw [a,v]
  have h := e.trans_lt (Nat.lt_succ_self p)
  rcases lt_trichotomy (actN (p+1) w b) z with u|u|u
  · rw [actN_fix (u.trans_eq c.symm)];omega
  · rw [u,e];simp
  rw [min_eq_left (show z+1 ≤ actN (p+1) w b from u)]
  exact iff_of_false (e.symm.trans_lt (actN_strict_active u h)).ne' (Nat.succ_ne_self _)

def Column (b p x : ℕ) :=
  value (2^(p+1)) x (2^b) = 2^p

theorem move_column (l : z < p) (t : b < z) (a : 0 < x) (u : x ≤ 2^z) :
    Column b p (move z p x) ↔ Column b z x := by
  have v : evalL (z+1) (shiftWord (x-1)) = x :=
    numeral_at a (u.trans (pow_le (Nat.le_succ _)))
  have e := move_image (w:=shiftWord (x-1)) l t
  rwa [cell (t.trans l).le,cell t.le,move_word l a u,v] at e

theorem move_residue (l : z < p) (t : i ≤ z) (a : 0 < x) :
    PositiveResidue (2^i) (move z p x) = PositiveResidue (2^i) x := by
  have k : 2^i ∣ 2^p-2^z :=
    Nat.dvd_sub (pow_dvd_pow 2 (t.trans l.le)) (pow_dvd_pow 2 t)
  unfold PositiveResidue move
  rw [Nat.add_sub_assoc a,Nat.add_mod,Nat.mod_eq_zero_of_dvd k,Nat.zero_add,Nat.mod_mod]

theorem move_interval (l : z < p) (a : 0 < x) (u : x < 2^z) :
    2^p-2^z < move z p x ∧ move z p x < 2^p := by
  have := pow_lt l
  unfold move
  omega

theorem move_iff (l : z < p) :
    2^p-2^z < y ∧ y < 2^p ↔ ∃ x, 0 < x ∧ x < 2^z ∧ y = move z p x := by
  constructor
  · intro e
    refine ⟨y-(2^p-2^z),by omega,by omega,?_⟩
    unfold move
    omega
  rintro ⟨_,a,u,rfl⟩
  exact move_interval l a u

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.move_column
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.move_residue
