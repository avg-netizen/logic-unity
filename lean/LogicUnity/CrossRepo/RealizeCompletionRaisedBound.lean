import LogicUnity.CrossRepo.RealizeCompletionRaisedActions

/-!
# The cost of moving a dyadic midpoint

Agreement at the start and a bound at the end of a dyadic block
force agreement at its midpoint, hence on the whole first half.
For a block of length two, the extra zero-based triple suffices.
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

open RealizeTapePointwise (exp_lt exp_le Slide)
variable {a x : ℕ}

theorem growth (z : (initial H).act f 0 = 0)
    (e : (initial H).act f (2^a) = 2^b) (i : ℕ) :
    2^(b+i) ≤ (initial H).act f (2^(a+i)) := by
  have t := stretch z a i
  rw [e,Nat.mul_comm,←pow_add] at t
  exact t

theorem fill (z : (initial H).act f 0 = 0) (e : (initial H).act f (2^a) = 2^b)
    (u : (initial H).act f (2^(a+m)) = 2^(b+m)) (l : i ≤ m) :
    (initial H).act f (2^(a+i)) = 2^(b+i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have t := stretch z (a+i) j
  rw [Nat.add_assoc,u,←Nat.add_assoc,pow_add _ (b+i),Nat.mul_comm (2^(b+i))] at t
  exact le_antisymm (Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)) (growth z e _)

theorem last_pair (t : Triple (2^b) x y) (p : Triple 0 x y)
    (w : 2^(b+1) < x) (v : x < y) : 2^(b+3) < y := by
  rcases lt_or_ge x (2^(b+2)) with u|u
  · have r := (Slide.zero (2^(b+2))).round (by simpa using w) (by simpa using u) v p
    rw [Nat.zero_add] at r
    exact r
  have e := (t.power_price (k:=0) v u).1
  exact (pow_lt (by norm_num : b+3 < b+2^(0+2))).trans_le e

theorem midpoint (z : (initial H).act f 0 = 0)
    (e : (initial H).act f (2^a) = 2^b)
    (d₀ : 2^(k+1) ∣ a) (d₁ : 2^(k+1) ∣ b)
    (w : (initial H).act f (2^(a+2^(k+1))) = 2^n)
    (u : n < b+2^(k+2)) :
    (initial H).act f (2^(a+2^k)) = 2^(b+2^k) := by
  let A := initial H
  have t := (geometric_iff (c:=a) (Nat.two_pow_pos k)).mpr ⟨k,rfl,d₀⟩
  rw [Nat.mul_comm,←pow_succ] at t
  have g := carry_triple t f
  rw [e,w] at g
  have r : A.act f (2^(a+2^k)) < 2^n :=
    (A.act_strictMono f (pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self k)) a))).trans_eq w
  refine (growth z e _).eq_or_lt.resolve_right (fun l => ?_) |>.symm
  rcases Nat.eq_zero_or_pos k with rfl|h
  · have p := carry_triple (jump_pow (a+1)) f
    rw [z,show a+1+1 = a+2^(0+1) by norm_num,w] at p
    have o := exp_lt (last_pair g p l r)
    norm_num at u
    omega
  exact u.not_ge (exp_le (g.sharp_price r d₁ h l).1)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.midpoint
