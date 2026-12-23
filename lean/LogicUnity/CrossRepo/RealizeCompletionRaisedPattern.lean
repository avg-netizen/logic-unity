import LogicUnity.CrossRepo.RealizeCompletionRaisedSpare
import LogicUnity.CrossRepo.RealizeCompletionRaisedAlternatives

/-!
# Every finite binary pattern occurs in the actual row order

Keep d and one request i fixed. At all sufficiently high admissible
parameters, a subsequence of the matching numerals in increasing
order realizes any prescribed finite sequence of congruence results.
Nothing here requires the subsequence to begin at the first match.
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

variable {bits : List Bool} {bit : Bool}

def Pattern (q d i p : ℕ) (lower : ℕ) : List Bool → Prop
  | [] => True
  | bit :: bits => ∃ x, lower < x ∧ Slice q d p x ∧
      (Base q d i x ↔ bit = true) ∧ Pattern q d i p x bits

theorem Pattern.weaken (v : Pattern q d i p y bits) (l : x ≤ y) :
    Pattern q d i p x bits := by
  cases bits with
  | nil => trivial
  | cons b bs =>
    obtain ⟨w,e,u⟩ := v
    exact ⟨w,l.trans_lt e,u⟩

theorem Pattern.transport (v : Pattern q d i z y bits)
    (l : z < p) (t : 2^(q+d+1) < z) (m : 2^(q+d+i) < z) :
    Pattern q d i p (move z p y) bits := by
  induction bits generalizing y with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨x,g,w,e,u⟩ := v
    exact ⟨_,Nat.add_lt_add_left g _,w.move_up l t,(base_move l m w.1).trans e,ih u⟩

theorem early_bit (H : Leveled) (s : ∃ k : ℕ, d = 2^k)
    (a : 2 ≤ i) (b : i < d) (l : d+d ≤ m) (bit : Bool) :
    ∃ N, ∀ n > N, m < n ∧ ∀ q, Range q d n →
      ∃ x, Slice q d (2^(q+n)) x ∧ x + 2^(2^(q+m)) < 2^(2^(q+n)) ∧
        (Base q d i x ↔ bit = true) := by
  cases bit with
  | false =>
    obtain ⟨N,g⟩ := lifted_breaks H l
    refine ⟨N,fun n u => ⟨(g n u).1,fun q h => ?_⟩⟩
    obtain ⟨x,r,w,k,_⟩ := ((g n u).2 q h i a b).1
    exact ⟨x,r,w,iff_of_false k.2 (by decide)⟩
  | true =>
    obtain ⟨N,g⟩ := high_tight H s (a.trans b.le) l
    refine ⟨N,fun n u => ⟨(g n u).1,fun q h => ?_⟩⟩
    obtain ⟨x,r,w,k⟩ := (g n u).2 q h
    exact ⟨x,r,w,iff_of_true (k i b) rfl⟩

theorem pattern (H : Leveled) (s : ∃ k : ℕ, d = 2^k)
    (a : 2 ≤ i) (b : i < d) (bits : List Bool) :
    ∃ N, ∀ n > N, d+d ≤ n ∧ ∀ q, Range q d n → Pattern q d i (2^(q+n)) 0 bits := by
  induction bits with
  | nil => exact ⟨d+d,fun _ l => ⟨l.le,fun _ _ => trivial⟩⟩
  | cons bit bits ih =>
    obtain ⟨m,g⟩ := ih
    obtain ⟨v,w⟩ := g (m+1) (Nat.lt_succ_self _)
    obtain ⟨N,k⟩ := early_bit H s a b v bit
    refine ⟨N,?_⟩
    intro n l
    obtain ⟨u,j⟩ := k n l
    refine ⟨v.trans u.le,?_⟩
    intro q h
    have hm : Range q d (m+1) := ⟨h.toFrame,v,by have := h.top;omega⟩
    have r := (w q hm).transport (pow_lt (Nat.add_lt_add_left u q))
      (pow_lt (by omega)) (pow_lt (by omega))
    obtain ⟨x,t,e,o⟩ := j q h
    refine ⟨x,t.1,t,o,r.weaken ?_⟩
    unfold move
    omega

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.pattern
