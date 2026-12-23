import LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic
import LogicUnity.CrossRepo.RealizeCompletionForcedSplit

/-!
# An early numeral attaining all the minima

A split at a point strictly after the last interior power still
beats every direct translation, but need not sacrifice any of
the requested dyadic values.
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

theorem actual_scaling (H : Leveled) (h : ∃ j : ℕ, d = 2^j) :
    ∃ w, let f := term (initial H) (root H) w
      (initial H).crit f = 1 ∧ ∀ i ≤ d, (initial H).act f (2^i) = 2^(d+i) := by
  let N := 2^(d+d)+1
  have top : 2^(d+d) < N := Nat.lt_succ_self _
  obtain ⟨w,c,a⟩ := scaling h top
  refine ⟨w,(finite_critical H (Nat.lt_succ_of_le (Nat.two_pow_pos _))).mp c,?_⟩
  intro i e
  have l := (pow_le (Nat.add_le_add_left e d)).trans_lt top
  exact (finite_image H ((pow_le (Nat.le_add_left i d)).trans l.le) l).mp (a i e)

theorem Range.early (h : Range q d n) (H : Leveled) (w : LTerm)
    (c : (initial H).crit (term (initial H) (root H) w) = 2^q)
    (v : Tight H q d (term (initial H) (root H) w))
    (y : (initial H).act (term (initial H) (root H) w) (2^(q+d)) = z)
    (m : (initial H).act (term (initial H) (root H) w) x = t)
    (l : x < 2^(q+d)) (r : ∀ i < d, 2^(q+d+i) < t)
    (u : z < 2^(q+n)) (b : Triple t z (2^(q+n))) :
    ∃ a, Fits q d n a ∧ a + 2^z < 2^(2^(q+n)) ∧ ∀ i < d, Base q d i a := by
  let A := initial H
  let f := term A (root H) w
  let M := 2^(q+n)+1
  have top : 2^(q+n) < M := Nat.lt_succ_self _
  have zm := u.trans top
  have tz := m.symm.trans_lt ((A.act_strictMono f l).trans_eq y)
  have bt : 2^(q+d) < t := r 0 (by have := h.room;omega)
  have ab := pow_lt (show q < q+d by have := h.room;omega)
  obtain ⟨g,sg,gm,gy⟩ := (triple_iff (tz.trans zm) zm top).mp b
  let G := term A (root H) g
  have critG : A.crit G = t := (finite_critical H (tz.trans zm)).mp sg
  have fixB : 2^(q+d) < A.crit G := bt.trans_eq critG.symm
  have gc : A.crit (A.app G f) = 2^q := by
    rw [A.crit_app,c];exact A.crit_fix G _ (ab.trans fixB)
  have tight : Tight H q d (A.app G f) := by
    intro i a
    rw [app_fixed ((pow_lt (Nat.add_lt_add_left a q)).trans fixB) f,v i a]
    exact A.crit_fix G _ ((r _ a).trans_eq critG.symm)
  have roof : A.act (A.app G f) (2^(q+d)) = 2^(q+n) := by
    rw [app_fixed fixB f,y]
    exact (finite_image H zm.le top).mp gy
  have acts : Holds H q d n (term A (root H) (.dot g w)) :=
    h.toFrame.of_images gc tight roof
  have k := (finite_image H (w:=w) (l.trans (bt.trans (tz.trans zm))).le (tz.trans zm)).mpr m
  have j := (finite_image H (w:=w) (bt.trans (tz.trans zm)).le zm).mpr y
  have e := (RealizeRowSolver.split_order k j sg gm gy (l.trans bt) (bt.trans tz) tz top).1
  exact ⟨_,(h.fits H).mp acts,e,fun i a =>
    (h.base_iff a.le).mpr (acts.residue h.toFrame (tight i a))⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.early
