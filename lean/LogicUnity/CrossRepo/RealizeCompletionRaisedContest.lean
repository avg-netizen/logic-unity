import LogicUnity.CrossRepo.RealizeCompletionRaisedOrder

/-!
# Comparing only lower-half rows, without finding a minimum

A single bad row at height z can certify failure if no good row
can beat it at that height or later. Every lower height is then
irrelevant. Both competitors can be restricted to lower halves.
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

def Beats (t y z x : ℕ) := z < t ∨ (z = t ∧ y < x)

def Contest (q d p i : ℕ) :=
  ∀ z x, 2^(q+(d+d)) ≤ z → z ≤ p → Low q d z x → ¬ Base q d i x →
    ∃ t y, z ≤ t ∧ t ≤ p ∧ Low q d t y ∧ Base q d i y ∧ Beats t y z x

theorem beats_iff (a : Low q d z x) (b : Low q d t y) (l : z ≤ p) (u : t ≤ p) :
    Beats t y z x ↔ move t p y < move z p x := by
  rcases lt_trichotomy z t with v|rfl|v
  · exact iff_of_true (Or.inl v) (move_lt b.2 v u a.1.1)
  · simp [Beats,move]
  exact iff_of_false (by unfold Beats;omega) (move_lt a.2 v l b.1.1).asymm

theorem Range.contest (h : Range q d n) (H : Leveled) (p : Picks d (i::L)) :
    Pass H q d n (i::L) ↔ Contest q d (2^(q+n)) i := by
  obtain ⟨t,y,b,e⟩ := h.latest H
  have w := h.next_first H
  have l := h.inside
  rw [h.pass_latest H p b]
  constructor
  · intro g z x r u a bad
    have v := w.2 (a.1.transport (l.trans_le r) u)
    rw [e] at v
    have ne : move t (2^(q+n)) y ≠ move z (2^(q+n)) x := by
      intro eq
      obtain ⟨rfl,rfl⟩ := b.2.2.1.unique a b.2.1 u eq
      exact bad g
    have win := (beats_iff a b.2.2.1 u b.2.1).mpr (lt_of_le_of_ne v ne)
    exact ⟨t,y,by unfold Beats at win;omega,b.2.1,b.2.2.1,g,win⟩
  intro c
  by_contra bad
  obtain ⟨z,x,r,u,a,_,win⟩ := c t y b.1 b.2.1 b.2.2.1 bad
  have v := w.2 (a.1.transport ((l.trans_le b.1).trans_le r) u)
  rw [e] at v
  exact ((beats_iff b.2.2.1 a b.2.1 u).mp win).not_ge v

theorem failure_from (H : Leveled) (h : Range q d n)
    (a : 2 ≤ i) (b : i < d) (r : 2^(q+(d+d)) ≤ z) (u : z ≤ 2^(q+n))
    (g : Low q d z x) (v : ¬ Base q d i x)
    (none : ∀ t y, z ≤ t → t ≤ 2^(q+n) → Low q d t y → Base q d i y → ¬ Beats t y z x) :
    ¬ DyadicTests.Universal H := by
  intro w
  have p := singleton a b
  have j := w _ _ (h.step H p (by simp)) _ (h.front H [i])
  obtain ⟨_,_,l,m,s,k,o⟩ := (h.contest H p).mp j _ _ r u g v
  exact none _ _ l m s k o

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.contest
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.failure_from
