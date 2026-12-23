import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent

/-!
# Both kinds of reply occur at arbitrarily high lower-half rows

Every attainable pattern of exact and oversized dyadic replies can
occur at arbitrarily high levels in the lower half. In particular
there are such levels for the fully tight pattern and for each possible
first departure. This does not compare their respective first rows.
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

theorem same_move (h : 2^(q+(d+d)) ≤ z) (a : 0 < x) (l : z ≤ p) :
    Same q d (move z p x) x := by
  rcases l.eq_or_lt with rfl|u
  · rw [move_self];exact fun _ _ => Iff.rfl
  exact fun _ e => base_move u ((pow_lt (by omega)).trans_le h) a

theorem Range.recurring (h : Range q d n) (H : Leveled)
    (l : 2^(q+(d+d)) ≤ z) (s : Slice q d z x) (N : ℕ) :
    ∃ t > N, ∃ y, Low q d t y ∧ Same q d x y := by
  let b := max N z
  have vb := l.trans (le_max_right N z)
  have k := h.inside.trans_le vb
  have at_b := s.transport (h.inside.trans_le l) (le_max_right N z)
  have keep := same_move l s.1 (le_max_right N z)
  obtain ⟨p,w⟩ := h.before_any H vb at_b
  let m := max p b + 1
  have u : b < m := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨v,r,e,a⟩ := w m (Nat.lt_succ_of_le (le_max_left _ _))
  obtain ⟨t,d,g,y,o,c,rfl⟩ := r.retract k u.le
  have gt : b < t := d.lt_of_ne (by
    rintro rfl
    have := pow_le g
    unfold move at e
    omega)
  have final := same_move (vb.trans d) o.1 g
  exact ⟨_,(le_max_left _ _).trans_lt gt,y,⟨o,c.resolve_left gt.ne'⟩,
    fun j r => (keep j r).symm.trans ((a j r).trans (final j r))⟩

theorem Range.tight_recurs (h : Range q d n) (H : Leveled) (N : ℕ) :
    ∃ t > N, ∃ x, Low q d t x ∧ ∀ i < d, Base q d i x := by
  obtain ⟨_,a,b⟩ := h.tight_row H le_rfl
  obtain ⟨_,e,_,g,r⟩ := h.recurring H le_rfl a N
  exact ⟨_,e,_,g,fun i l => (r i l).mp (b i l)⟩

theorem Range.break_recurs (h : Range q d n) (H : Leveled) (a : 2 ≤ i) (b : i < d) (N : ℕ) :
    ∃ t > N, ∃ x, Low q d t x ∧ BreakAt q d i x := by
  let z := 2^(q+(d+d))
  obtain ⟨m,e⟩ := triple_above H (h.toFrame.below b)
  have u : z < max m z + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨_,s,_,w,_⟩ := h.split H le_rfl u a b (e _ (Nat.lt_succ_of_le (le_max_left _ _)))
  obtain ⟨_,l,_,g,r⟩ := h.recurring H u.le s N
  exact ⟨_,l,_,g,fun j v => (r j (v.trans b)).mp (w.1 _ v),fun v => w.2 ((r i b).mpr v)⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.recurring
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.break_recurs
