import LogicUnity.CrossRepo.RealizeCompletionRaisedInterval

/-!
# Every numerical solution comes from one lower-half solution

At fixed pins, the first row comes from the *last* height at which
a lower-half solution occurs. The height and numeral are unique.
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

def Low (q d z x : ℕ) := Slice q d z x ∧ x+x < 2^z

def Record (q d z : ℕ) := ∃ x, Low q d z x

theorem Slice.off_midpoint (a : Slice q d (p+1) x) (h : 2^(q+d+1) < p) :
    x ≠ 2^p := by
  rintro rfl
  have e := a.2.2.1
  rw [Base,(positiveResidue_top_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mpr
    (pow_dvd_pow 2 h)] at e
  have l := pow_lt (show 2^(q+d) < 2^(q+d+1)+1 from
    (pow_lt (Nat.lt_succ_self _)).trans (Nat.lt_succ_self _))
  exact (l.trans_le (Nat.le_add_right _ _)).ne e.symm

theorem move_add (l : z ≤ p) (u : p ≤ n) (x : ℕ) :
    move p n (move z p x) = move z n x := by
  have := pow_le l
  have := pow_le u
  unfold move
  omega

theorem move_self (p x : ℕ) : move p p x = x := by simp [move]

theorem Slice.retract (h : 2^(q+d+1) < b) (l : b ≤ p)
    (e : Slice q d p x) :
    ∃ z, b ≤ z ∧ z ≤ p ∧ ∃ y, Slice q d z y ∧
      (z = b ∨ y+y < 2^z) ∧ x = move z p y := by
  induction p,l using Nat.le_induction generalizing x with
  | base => exact ⟨_,le_rfl,le_rfl,x,e,Or.inl rfl,(move_self _ _).symm⟩
  | succ p l ih =>
    rcases lt_or_ge x (2^p) with u|u
    · exact ⟨_,Nat.le_succ_of_le l,le_rfl,x,e,Or.inr (by rw [pow_succ];omega),
        (move_self _ _).symm⟩
    have v := h.trans_le l
    have k := lt_of_le_of_ne u (e.off_midpoint v).symm
    obtain ⟨w,a,rfl⟩ := e.prev (Nat.lt_succ_self p) v (by rw [pow_succ];omega)
    obtain ⟨z,d,m,y,g,r,rfl⟩ := ih a
    exact ⟨z,d,Nat.le_succ_of_le m,y,g,r,move_add m (Nat.le_succ _) _⟩

theorem Slice.transport (a : Slice q d z x) (v : 2^(q+d+1) < z) (l : z ≤ p) :
    Slice q d p (move z p x) := by
  rcases l.eq_or_lt with rfl|u
  · rwa [move_self]
  exact a.move_up u v

theorem move_lt (a : y+y < 2^t) (l : z < t) (u : t ≤ p) (e : 0 < x) :
    move t p y < move z p x := by
  have v := pow_le l
  rw [pow_succ] at v
  have := pow_le u
  unfold move
  omega

theorem First.last (a : First q d p x) (m : 2^(q+d+1) < z) (l : z ≤ p)
    (e : x = move z p y) (v : Slice q d z y) :
    First q d z y ∧ ∀ t, z < t → t ≤ p → ¬ Record q d t := by
  constructor
  · refine ⟨v,fun w g => ?_⟩
    have k := a.2 (Slice.transport g m l)
    rw [e] at k
    exact Nat.le_of_add_le_add_left k
  intro t h u r
  obtain ⟨w,g,d⟩ := r
  have k := a.2 (g.transport (m.trans h) u)
  rw [e] at k
  exact (move_lt d h u v.1).not_ge k

theorem Low.unique (a : Low q d z x) (b : Low q d t y) (l : z ≤ p) (u : t ≤ p)
    (e : move z p x = move t p y) : z = t ∧ x = y := by
  rcases lt_trichotomy z t with h|rfl|h
  · exact ((move_lt b.2 h u a.1.1).ne e.symm).elim
  · exact ⟨rfl,Nat.add_left_cancel e⟩
  exact ((move_lt a.2 h l b.1.1).ne e).elim

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.First.last
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Low.unique
