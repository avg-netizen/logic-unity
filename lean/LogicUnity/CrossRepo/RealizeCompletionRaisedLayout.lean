import LogicUnity.CrossRepo.RealizeCompletionRaisedRecurring
import LogicUnity.CrossRepo.RealizeCompletionRaisedScale

/-!
# Testing each matching numeral on the actual tape

A single numeral suffices to separate two layouts. It gives a
minimal completion for every request strictly below its first
departure, and a dominated completion as soon as that departure
is requested. These claims concern that numeral, even when it
is different from the solver's first one.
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

noncomputable def issue (H : Leveled) (x : ℕ) :=
  term (initial H) (root H) (shiftWord (x-1))

noncomputable def answers (H : Leveled) (q d n : ℕ) (L : List ℕ) (x : ℕ) :=
  answerAt H (whole q d n L) (index q d) (input q d n) (issue H x)

noncomputable def result (H : Leveled) (q d n : ℕ) (L : List ℕ) (x : ℕ) :=
  splice (whole q d n L) (index q d) (input q d n) (answers H q d n L x)

def Good (H : Leveled) (q d n : ℕ) (L : List ℕ) (x : ℕ) :=
  result H q d n L x ∈ RoadmapFront.front H (target (whole q d n L) (index q d))

theorem Range.issued (h : Range q d n) (H : Leveled) (a : Fits q d n x) :
    Holds H q d n (issue H x) ∧
    ∀ i < d, (initial H).act (issue H x) (2^(q+i)) = 2^(q+d+i) ↔ Base q d i x := by
  let w := shiftWord (x-1)
  have u : evalL (2^(q+n)+1) w = x :=
    numeral_at a.1 (a.2.1.le.trans (pow_le (Nat.le_succ _)))
  have v := (h.fits H (w:=w)).mpr (by rw [u];exact a)
  refine ⟨v,fun i l => ?_⟩
  have t := h.bottom
  have m := h.image_iff H l (Nat.lt_succ_of_le (pow_le (show q+d+i ≤ q+n by omega)))
    (v.residue h.toFrame (i:=1) (v.2 1 (by simp [pins])))
  rw [u,finite_image H ((pow_le (show q+i ≤ q+n by omega)).trans (Nat.le_succ _))
    (Nat.lt_succ_of_le (pow_le (show q+d+i ≤ q+n by omega)))] at m
  exact m.symm

theorem Range.accepted (h : Range q d n) (H : Leveled) (a : Fits q d n x)
    (s : Step (whole q d n L) (index q d)) :
    s.Feasible H (input q d n) (answers H q d n L x) :=
  ⟨_,(h.matches s).mpr (h.issued H a).1,rfl⟩

theorem Range.good (h : Range q d n) (H : Leveled) (a : Fits q d n x)
    (p : Picks d L) (z : L ≠ []) :
    Admitted (target (whole q d n L) (index q d)) (result H q d n L x) ∧
    (Good H q d n L x ↔ ∀ i ∈ L, Base q d i x) := by
  have s := h.step H p z
  have f := h.accepted H a s
  have least := h.least_target s H
  have ideal := h.ideal s H
  refine ⟨s.lift (h.admitted H L) f,?_⟩
  have cmp : Good H q d n L x ↔ answers H q d n L x =
      (ask (whole q d n L) (index q d)).map s.dyadic := by
    constructor
    · intro b
      have c := (exact_front H).mp b
      have e := congrArg (replies (whole q d n L) (index q d))
        (c.2 _ least.1 (least.2 _ c.1))
      unfold result at e
      rwa [s.replies_splice _ ideal.len,s.replies_splice _ f.len,eq_comm] at e
    intro e
    rw [Good,result,e]
    exact (exact_front H).mpr ⟨least.1,fun _ g v => antisymm v (least.2 _ g)⟩
  rw [cmp,answers,answerAt,List.map_map,List.map_inj_left]
  have eq (i : ℕ) (e : i ∈ L) :
      ((initial H).act (issue H x) ∘ read (input q d n)) (addr q i) =
        s.dyadic (addr q i) ↔ Base q d i x := by
    obtain ⟨u,v⟩ := p.2 i e
    rw [Function.comp_apply,h.ideal_at s u,addr,h.get (by unfold index;omega)]
    exact (h.issued H a).2 _ v
  constructor
  · exact fun t i e => (eq i e).mp (t _ ((h.membership p z).mpr ⟨i,e,rfl⟩))
  intro t j b
  obtain ⟨i,e,rfl⟩ := (h.membership p z).mp b
  exact (eq i e).mpr (t _ e)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.good
