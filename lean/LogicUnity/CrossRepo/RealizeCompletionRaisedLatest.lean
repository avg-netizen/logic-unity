import LogicUnity.CrossRepo.RealizeCompletionRaisedRecord

/-!
# The unique starting row and the last lower-half hit

In the raised family the first possible endpoint has exactly one
matching numeral. All later first rows are translated from the most
recent height with a lower-half solution. Testing the latest such
height suffices, even if the height is not a power of two.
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

def seed (q d : ℕ) := 2^(2^(q+d))-2^(2^q)

theorem Frame.inside (h : Frame q d) : 2^(q+d+1) < 2^(q+(d+d)) :=
  pow_lt (by have := h.room;omega)

theorem Range.only (h : Range q d n) (H : Leveled)
    (a : Slice q d (2^(q+(d+d))) x) : x = seed q d := by
  have b := h.floor
  let v := shiftWord (x-1)
  have e : evalL (2^(q+(d+d))+1) v = x :=
    numeral_at a.1 (a.2.1.le.trans (pow_le (Nat.le_succ _)))
  have g := (b.fits H (w:=v)).mpr (by rw [e];exact a)
  have r := g.residue (i:=d) h.toFrame (by rw [Nat.add_assoc];exact g.endpt)
  rw [AtBase,Nat.add_assoc,e] at r
  exact (Nat.eq_sub_of_add_eq r)

theorem Range.bottom_row (h : Range q d n) (H : Leveled) :
    Slice q d (2^(q+(d+d))) x ↔ x = seed q d := by
  refine ⟨h.only H,fun e => ?_⟩
  have g := (h.floor.next_first H).ok
  rw [e,←h.only H g]
  exact g

theorem Range.last_interval (h : Range q d n) (H : Leveled) (l : d+d < n) :
    Slice q d (2^(q+n)) x ∧ 2^(2^(q+n))-2^(2^(q+(d+d))) < x ↔
    x = move (2^(q+(d+d))) (2^(q+n)) (seed q d) := by
  have e := pow_lt (Nat.add_lt_add_left l q)
  constructor
  · rintro ⟨a,w⟩
    obtain ⟨y,v,b⟩ := a.prev e h.inside w
    rwa [h.only H v] at b
  intro c
  rw [c]
  have a := (h.bottom_row H (x:=seed q d)).mpr rfl
  exact ⟨a.move_up e h.inside,(move_interval e a.1 a.2.1).1⟩

theorem Range.seed_low (h : Range q d n) (H : Leveled)
    (a : Slice q d (2^(q+(d+d))) x) : x+x < 2^(2^(q+(d+d))) := by
  have t : 2^(q+d)+1 < 2^(q+(d+d)) := by
    have s := h.inside
    rw [pow_succ] at s
    have := Nat.two_pow_pos (q+d)
    omega
  have l := pow_lt t
  rw [pow_succ] at l
  rw [h.only H a,seed,←Nat.mul_two]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) l

def Latest (q d p z x : ℕ) :=
  2^(q+(d+d)) ≤ z ∧ z ≤ p ∧ Low q d z x ∧ First q d z x ∧
    ∀ t, z < t → t ≤ p → ¬ Record q d t

theorem Range.latest (h : Range q d n) (H : Leveled) :
    ∃ z x, Latest q d (2^(q+n)) z x ∧ number q d n = move z (2^(q+n)) x := by
  have a := h.next_first H
  obtain ⟨z,l,u,x,w,t,e⟩ := a.ok.retract h.inside (pow_le (Nat.add_le_add_left h.bottom q))
  have k : x+x < 2^z := by
    rcases t with rfl|t
    · exact h.seed_low H w
    exact t
  have g := a.last (h.inside.trans_le l) u e w
  exact ⟨z,x,⟨l,u,⟨w,k⟩,g⟩,e⟩

theorem Latest.unique (a : Latest q d p z x) (b : Latest q d p t y) : z = t ∧ x = y := by
  rcases lt_trichotomy z t with l|rfl|l
  · exact (a.2.2.2.2 _ l b.2.1 ⟨_,b.2.2.1⟩).elim
  · exact ⟨rfl,le_antisymm (a.2.2.2.1.2 b.2.2.1.1) (b.2.2.2.1.2 a.2.2.1.1)⟩
  exact (b.2.2.2.2 _ l a.2.1 ⟨_,a.2.2.1⟩).elim

theorem Range.pass_latest (h : Range q d n) (H : Leveled) (u : Picks d (i::L))
    (a : Latest q d (2^(q+n)) z x) : Pass H q d n (i::L) ↔ Base q d i x := by
  obtain ⟨_,_,b,e⟩ := h.latest H
  obtain ⟨rfl,rfl⟩ := a.unique b
  have w : 2^(q+d+i) < z :=
    (pow_lt (show q+d+i < q+(d+d) by have := (u.2 i (by simp)).2;omega)).trans_le a.1
  have r : Pass H q d n (i::L) ↔ Stable q d (2^(q+n)) i := h.arithmetic H u
  rw [r,(h.next_first H).test,e]
  rcases a.2.1.eq_or_lt with l|l
  · rw [l,move_self]
  exact base_move l w a.2.2.1.1.1

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.last_interval
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.pass_latest
