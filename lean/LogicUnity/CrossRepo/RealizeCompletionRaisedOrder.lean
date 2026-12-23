import LogicUnity.CrossRepo.RealizeCompletionRaisedPattern

/-!
# Arbitrarily many changes of minimality after the first match

The observations are on one actual Qi tape with one active request,
a least input, and a least target. Every selected numeral is a match
for the original row. Reading in increasing solver order, one can
require any finite sequence of membership results after the first
match. The matches need not be consecutive.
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

variable {bits : List Bool}

def Observed (H : Leveled) (q d n i : ℕ) (lower : ℕ) : List Bool → Prop
  | [] => True
  | bit :: bs => ∃ x, lower < x ∧ Fits q d n x ∧ Holds H q d n (issue H x) ∧
      Admitted (target (whole q d n [i]) (index q d)) (result H q d n [i] x) ∧
      (Good H q d n [i] x ↔ bit = true) ∧ Observed H q d n i x bs

theorem Range.read_pattern (h : Range q d n) (H : Leveled)
    (a : 2 ≤ i) (b : i < d) (p : Pattern q d i (2^(q+n)) y bits) :
    Observed H q d n i y bits := by
  induction bits generalizing y with
  | nil => trivial
  | cons bit bs ih =>
    obtain ⟨x,l,v,r,w⟩ := p
    obtain ⟨e,t⟩ := h.good H v (singleton a b) (by simp)
    have g : Good H q d n [i] x ↔ Base q d i x := by simpa using t
    exact ⟨x,l,v,(h.issued H v).1,e,g.trans r,ih w⟩

theorem after_first (H : Leveled) (s : ∃ k : ℕ, d = 2^k) (a : 2 ≤ i) (b : i < d)
    (bits : List Bool) :
    ∃ N, ∀ n > N, d+d ≤ n ∧ ∀ q, Range q d n →
      Observed H q d n i (number q d n) bits := by
  obtain ⟨N,g⟩ := pattern H s a b (true :: bits)
  refine ⟨N,fun n l => ⟨(g n l).1,fun q h => ?_⟩⟩
  obtain ⟨x,_,u,_,v⟩ := (g n l).2 q h
  exact h.read_pattern H a b (v.weaken ((h.next_first H).2 u))

theorem arbitrary_order (H : Leveled) (bits : List Bool) :
    ∃ q n, Range q 4 n ∧
      Step (whole q 4 n [3]) (index q 4) ∧
      Least (whole q 4 n [3]) (input q 4 n) ∧
      (∃ ys, Least (target (whole q 4 n [3]) (index q 4)) ys) ∧
      IsLeast {x | Fits q 4 n x} (number q 4 n) ∧
      Observed H q 4 n 3 (number q 4 n) bits := by
  obtain ⟨N,g⟩ := after_first H (d:=4) (i:=3) ⟨2,rfl⟩ (by decide) (by decide) bits
  obtain ⟨u,w⟩ := g (N+1) (Nat.lt_succ_self _)
  let q := 2^(N+2)
  have v : N+2 < q := Nat.lt_two_pow_self
  have h : Range q 4 (N+1) :=
    ⟨⟨by decide,by omega,⟨N+2,rfl⟩,⟨2,rfl⟩⟩,u,v⟩
  have s := h.step H (singleton (i:=3) (by decide) (by decide)) (by simp)
  exact ⟨q,_,h,s,h.least H _,⟨_,h.least_target s H⟩,h.earliest H,w q h⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.arbitrary_order
