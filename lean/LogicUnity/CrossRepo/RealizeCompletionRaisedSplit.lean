import LogicUnity.CrossRepo.RealizeCompletionRaisedDigits

/-!
# Beating every translation from a given lower endpoint

A crossing word can move a requested answer to the old endpoint,
keep all earlier replies, and produce a numeral strictly before
the entire translated interval. The lower endpoint need not be
the floor, or even a power of two.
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

theorem Range.tight_row (h : Range q d n) (H : Leveled) (l : 2^(q+(d+d)) ≤ z) :
    ∃ x, Slice q d z x ∧ ∀ i < d, Base q d i x := by
  have a := h.floor.next_first H
  refine ⟨_,a.ok.transport h.inside l,?_⟩
  intro i e
  have v := h.floor.winner_ok H
  have u := v.residue h.toFrame (v.twice h.toFrame (by omega) i e)
  have t : Base q d i (number q d (d+d)) := (h.floor.base_iff e.le).mpr u
  rcases l.eq_or_lt with rfl|b
  · rwa [move_self]
  exact (base_move b (h.toFrame.below e) a.ok.1).mpr t

/-- One possible first failure of the sequence of congruences. -/
def BreakAt (q d i x : ℕ) := (∀ j < i, Base q d j x) ∧ ¬ Base q d i x

theorem Range.split (h : Range q d n) (H : Leveled)
    (l : 2^(q+(d+d)) ≤ z) (u : z < p) (a : 2 ≤ i) (b : i < d)
    (e : Triple (2^(q+d+i)) z p) :
    ∃ y, Slice q d p y ∧ y + 2^z < 2^p ∧ BreakAt q d i y ∧
      actN (p+1) (shiftWord (y-1)) (2^(q+i)) = z := by
  obtain ⟨x,s,r⟩ := h.tight_row H l
  let w := shiftWord (x-1)
  let M := p+1
  have top : p < M := Nat.lt_succ_self _
  have v := u.trans top
  have t := (h.toFrame.below b).trans_le l
  have owner := (pow_lt (show q+d < q+d+i by omega)).trans t
  have xM : evalL M w = x := numeral_at s.1 (s.2.1.le.trans (pow_le v.le))
  have xz : evalL (z+1) w = x := numeral_at s.1 (s.2.1.le.trans (pow_le (Nat.le_succ _)))
  have start := h.inside.trans_le l
  have a₁ : AtBase w q d 1 := (base_at (start.trans v)).mp (by rw [xM];exact s.2.2.1)
  have hit (j) (m : j < d) : actN M w (2^(q+j)) = 2^(q+d+j) :=
    (h.image_iff H m (((h.toFrame.below m).trans_le l).trans v) a₁).mp (by rw [xM];exact r j m)
  have cut : actN (z+1) w (2^(q+d)) = z :=
    (cell owner.le).mpr (by rw [xz];exact s.2.2.2)
  have wz : actN M w (2^(q+d)) = z := by
    rw [actN_project (N:=M) v] at cut
    exact (min_eq_iff.mp cut).elim (fun o => (Nat.succ_ne_self _ o.1).elim) (fun o => o.1)
  obtain ⟨g,c,f,k⟩ := (triple_iff (t.trans v) v top).mp e
  have o : 2^(q+d+1) < sigN M g :=
    (pow_lt (show q+d+1 < q+d+i by omega)).trans_eq c.symm
  have low := (pow_lt (Nat.lt_succ_self (q+d))).trans o
  have early := (RealizeRowSolver.split_order (hit i b) wz c f k
    (pow_lt (by omega)) owner t top).1
  have act (j) (m : j ≤ d) :
      actN M (.dot g w) (2^(q+j)) = actN M g (actN M w (2^(q+j))) := by
    have e' := actN_app M g w (2^(q+j))
    rwa [actN_fix ((pow_le (Nat.add_le_add_left m q)).trans_lt low)] at e'
  have roof := act d le_rfl
  rw [wz,k] at roof
  have p₁ := dot_base (w:=w) o a₁
  have t₁ := (base_at (start.trans v)).mpr p₁
  have reply := act i b.le
  rw [hit i b,f] at reply
  have pos := (evalL_range M (.dot g w)).1
  refine ⟨evalL M (.dot g w),⟨pos,(Nat.lt_of_add_right_lt early),t₁,
    (cell (owner.trans u).le).mp roof⟩,early,⟨?_,?_⟩,?_⟩
  · intro j m
    apply (h.image_iff H (m.trans b) (((h.toFrame.below (m.trans b)).trans_le l).trans v) p₁).mpr
    rw [act _ (m.trans b).le,hit _ (m.trans b)]
    exact actN_fix ((pow_lt (Nat.add_lt_add_left m _)).trans_eq c.symm)
  · intro g'
    have j := (h.image_iff H b (t.trans v) p₁).mp g'
    exact t.ne (j.symm.trans reply)
  · have eq : evalL M (shiftWord (evalL M (.dot g w)-1)) = evalL M (.dot g w) :=
      numeral_at pos (evalL_range _ _).2
    exact ((RoadWitnessRigid.same_residue eq).2 _).trans reply

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.split
