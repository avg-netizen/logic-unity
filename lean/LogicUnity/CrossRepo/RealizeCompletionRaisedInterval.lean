import LogicUnity.CrossRepo.RealizeCompletionRaisedShift

/-!
# Which changes of the first matching row can affect F

The exact translation works for any two heights and an arbitrary fixed
low congruence. First rows either translate or precede every translated
row. In the former case all low observations agree.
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

/-- Allow every integer endpoint, even when there is no suffix forcing
it on a minimal input. -/
def Slice (q d p x : ℕ) :=
  0 < x ∧ x < 2^p ∧ Base q d 1 x ∧ Column (2^(q+d)) p x

def First (q d p x : ℕ) := IsLeast {y | Slice q d p y} x

def Stable (q d p i : ℕ) :=
  ∀ x, Slice q d p x → ∃ y ≤ x, Slice q d p y ∧ Base q d i y

theorem First.ok (e : First q d p x) : Slice q d p x := e.1

theorem First.test (e : First q d p x) : Stable q d p i ↔ Base q d i x := by
  constructor
  · intro t
    obtain ⟨y,l,v,u⟩ := t _ e.ok
    rwa [le_antisymm l (e.2 v)] at u
  exact fun a y b => ⟨_,e.2 b,e.ok,a⟩

theorem base_move (l : z < p) (r : 2^(q+d+i) < z) (a : 0 < x) :
    Base q d i (move z p x) ↔ Base q d i x := by
  rw [Base,Base,move_residue l r a]

theorem Slice.move_up (e : Slice q d z x) (l : z < p) (r : 2^(q+d+1) < z) :
    Slice q d p (move z p x) := by
  obtain ⟨v,b⟩ := move_interval l e.1 e.2.1
  have u := (pow_lt (Nat.lt_succ_self _)).trans r
  exact ⟨(Nat.zero_le _).trans_lt v,b,(base_move l r e.1).mpr e.2.2.1,
    (move_column l u e.1 e.2.1.le).mpr e.2.2.2⟩

theorem Slice.prev (e : Slice q d p y) (l : z < p) (r : 2^(q+d+1) < z)
    (w : 2^p-2^z < y) :
    ∃ x, Slice q d z x ∧ y = move z p x := by
  obtain ⟨x,a,b,rfl⟩ := (move_iff l).mp ⟨w,e.2.1⟩
  have u := (pow_lt (Nat.lt_succ_self _)).trans r
  exact ⟨_,⟨a,b,(base_move l r a).mp e.2.2.1,(move_column l u a b.le).mp e.2.2.2⟩,rfl⟩

theorem First.move_or_earlier (a : First q d z x) (b : First q d p y)
    (l : z < p) (r : 2^(q+d+1) < z) :
    y = move z p x ∨ y ≤ 2^p-2^z := by
  rcases lt_or_ge (2^p-2^z) y with h|h
  · have v := b.2 (a.ok.move_up l r)
    obtain ⟨t,e,k⟩ := b.ok.prev l r h
    have u := Nat.add_le_add_left (a.2 e) (2^p-2^z)
    exact Or.inl (le_antisymm v (u.trans_eq k.symm))
  exact Or.inr h

theorem First.monotone (a : First q d z x) (b : First q d p y)
    (l : z < p) (r : 2^(q+d+1) < z) : 2^z-x ≤ 2^p-y := by
  have u := b.2 (a.ok.move_up l r)
  have := pow_lt l
  unfold move at u
  omega

theorem First.changed (a : First q d z x) (b : First q d p y)
    (l : z < p) (r : 2^(q+d+1) < z) (v : 2^(q+d+i) < z)
    (g : ¬ (Stable q d z i ↔ Stable q d p i)) :
    y ≤ 2^p-2^z := by
  rcases a.move_or_earlier b l r with e|e
  · exact (g (by rw [a.test,b.test,e,base_move l v a.ok.1])).elim
  exact e

theorem Range.next_first (h : Range q d n) (H : Leveled) :
    First q d (2^(q+n)) (number q d n) := h.earliest H

theorem Range.first_change (h : Range q d n) (a : Range q d m) (H : Leveled)
    (l : n < m) (u : Picks d (i::L)) (v : ¬ (Pass H q d n (i::L) ↔ Pass H q d m (i::L))) :
    number q d m ≤ 2^(2^(q+m))-2^(2^(q+n)) := by
  have r := h.bottom
  have g := h.room
  have s := (u.2 i (by simp)).2
  apply (h.next_first H).changed (i:=i) (a.next_first H) (pow_lt (by omega))
    (pow_lt (by omega)) (pow_lt (by omega))
  rwa [h.arithmetic H u,a.arithmetic H u] at v

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.First.move_or_earlier
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.first_change
