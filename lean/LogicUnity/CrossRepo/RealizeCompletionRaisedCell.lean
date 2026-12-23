import LogicUnity.CrossRepo.RealizeCompletionRaisedResidue

/-!
# Characterizing the complete five-pin test by one table cell

A single prescribed residue forces the first two images and the
critical point. The final image is one cell of the raw Laver table.
This describes all solutions of the row, with no solver in the
numerical predicate.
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

theorem cell (h : b ≤ p) :
    actN (p+1) w b = p ↔
      value (2^(p+1)) (evalL (p+1) w) (2^b) = 2^p := by
  refine ⟨fun a => ?_,RealizeTapePointwise.power_image (h.trans (Nat.le_succ _))
    (Nat.lt_succ_self _)⟩
  let v := LTerm.dot w (dyadic b)
  have e : sigN (p+1) v = p := a
  have d := (sigN_at_table v (Nat.le_succ p)).mp e.ge
  have m : evalL (p+1) v ≠ 2^(p+1) :=
    mt (sigN_zero v le_rfl).mp (by omega)
  obtain ⟨l,u⟩ := evalL_range (p+1) v
  have eq : evalL (p+1) v = 2^p := by
    obtain ⟨k,r⟩ := d
    rw [r] at l u m ⊢
    rw [pow_succ] at u m
    have s := Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos _)
    have t : k ≠ 0 := by rintro rfl;simp at l
    have j : k ≠ 2 := fun x => m (by rw [x])
    rw [show k = 1 by omega,Nat.mul_one]
  change value (2^(p+1)) (evalL (p+1) w) (evalL (p+1) (dyadic b)) = _ at eq
  rwa [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
    (pow_le (h.trans (Nat.le_succ _)))] at eq

theorem same_image (H : Leveled) {v : LTerm} (g : evalL N w = evalL N v)
    (m : a ≤ N) (l : b < N)
    (e : (initial H).act (term (initial H) (root H) v) a = b) :
    (initial H).act (term (initial H) (root H) w) a = b :=
  (finite_image H m l).mp (((RoadWitnessRigid.same_residue g).2 a).trans
    ((finite_image H m l).mpr e))

theorem Range.lower (h : Range q d n) : 2^(q+d) < 2^(q+n) :=
  pow_lt (by have := h.bottom;have := h.room;omega)

theorem Range.word (h : Range q d n) (H : Leveled) :
    Holds H q d n (term (initial H) (root H) w) ↔
      AtBase w q d 1 ∧ actN (2^(q+n)+1) w (2^(q+d)) = 2^(q+n) := by
  have v := finite_image H (w:=w) (h.lower.le.trans (Nat.le_succ _))
    (Nat.lt_succ_self (2^(q+n)))
  constructor
  · intro r
    exact ⟨r.residue h.toFrame (r.2 1 (by simp [pins])),v.mpr r.endpt⟩
  rintro ⟨a,t⟩
  have f := h.floor.winner_ok H
  have s := f.twice h.toFrame (by omega)
  have e := f.residue h.toFrame (s 1 h.room)
  have eq := Nat.add_right_cancel (a.trans e.symm)
  have g : 2^q < 2^(q+d+1)+1 := Nat.lt_succ_of_le (pow_le (by omega))
  have c := ((finite_critical H (w:=w) g).mp
    ((RoadWitnessRigid.same_residue eq).1.trans
      ((finite_critical H g (w:=selected q d (d+d))).mpr f.1.choose_spec)))
  refine ⟨⟨by simp [pins],c⟩,?_⟩
  intro i l
  change i+2 < 5 at l
  have : i ≤ 2 := by omega
  interval_cases i
  · exact same_image H eq g.le (Nat.lt_succ_of_le (pow_le (Nat.le_succ _))) f.first
  · exact same_image H eq ((pow_le (show q+1 ≤ q+d+1 by omega)).trans (Nat.le_succ _))
      (Nat.lt_succ_self _) (s 1 h.room)
  · exact v.mp t

def Base (q d i x : ℕ) :=
  PositiveResidue (2^(2^(q+d+i)+1)) x + 2^(2^q) = 2^(2^(q+d))

def Fits (q d n x : ℕ) :=
  0 < x ∧ x < 2^(2^(q+n)) ∧ Base q d 1 x ∧
    value (2^(2^(q+n)+1)) x (2^(2^(q+d))) = 2^(2^(q+n))

theorem Range.base_iff (h : Range q d n) (l : i ≤ d) :
    Base q d i (evalL (2^(q+n)+1) w) ↔ AtBase w q d i := by
  have t := h.bottom
  rw [Base,AppMovingObserver.evalL_residue
    (Nat.succ_le_succ (pow_le (show q+d+i ≤ q+n by omega))),AtBase]

theorem Range.fits (h : Range q d n) (H : Leveled) :
    Holds H q d n (term (initial H) (root H) w) ↔
      Fits q d n (evalL (2^(q+n)+1) w) := by
  rw [Fits,h.word H,h.base_iff (by have := h.room;omega),←cell h.lower.le]
  exact ⟨fun e => ⟨(evalL_range _ _).1,
    RoadWitnessRigid.bit_clear (Nat.lt_succ_self _) e.2 h.lower,e⟩,fun e => e.2.2⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.fits
