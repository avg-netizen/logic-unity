import LogicUnity.CrossRepo.RealizeCompletionReverseStretch
import LogicUnity.CrossRepo.RealizeCompletionDyadicVerdict
import LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice

/-!
# A dyadic interval with an independently adjustable roof

Use powers q and d with q at least 2d. The action at exponents
q through q+d-1 can be the shift by d, while the final image at
exponent q+d is any prescribed power from exponent q+2d up.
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

structure Frame (q d : ℕ) : Prop where
  room : 2 ≤ d
  wide : d+d ≤ q
  base : ∃ i : ℕ, q = 2^i
  gap : ∃ i : ℕ, d = 2^i

theorem Frame.half (h : Frame q d) : ∃ b, Band q b ∧ d ≤ b := by
  obtain ⟨i,e⟩ := h.base
  have := h.wide
  have := h.room
  cases i with
  | zero => simp at e;omega
  | succ i =>
    rw [pow_succ] at e
    exact ⟨_,⟨show 2 ≤ 2^i by omega,by omega,⟨i,rfl⟩⟩,by omega⟩

def pins (q d n : ℕ) := [2^q,2^(q+1),2^(q+d),2^(q+d+1),2^(q+n)]

def Holds (H : Leveled) (q d n : ℕ) (f : (initial H).A) :=
  RowActs (initial H) f (pins q d n) 2

def Tight (H : Leveled) (q d : ℕ) (f : (initial H).A) :=
  ∀ i < d, (initial H).act f (2^(q+i)) = 2^(q+d+i)

theorem Frame.action (h : Frame q d) (H : Leveled) :
    ∃ f, (initial H).crit f = 2^q ∧
      ∀ i ≤ d, (initial H).act f (2^(q+i)) = 2^(q+d+i) := by
  let N := 2^(q+q)+1
  have t := h.wide
  have b (j) (l : j ≤ q+q) : 2^j < N := Nat.lt_succ_of_le (pow_le l)
  obtain ⟨v,_,r⟩ := scaling h.base (b _ le_rfl)
  obtain ⟨w,c,m⟩ := scaling h.gap (b _ (by omega))
  have u : actN N v 1 = 2^q := r 0 (Nat.zero_le _)
  refine ⟨term (initial H) (root H) (.dot v w),
    (finite_critical H (b q (by omega))).mp (by rw [sigN_app,c,u]),?_⟩
  intro i l
  apply (finite_image H (b (q+i) (by omega)).le (b (q+d+i) (by omega))).mp
  rw [←r i (by omega),actN_app,m i l,r (d+i) (by omega),Nat.add_assoc]

theorem Frame.of_images (h : Frame q d)
    (c : (initial H).crit f = 2^q) (p : Tight H q d f)
    (e : (initial H).act f (2^(q+d)) = 2^(q+n)) : Holds H q d n f := by
  have t := h.room
  refine ⟨⟨by simp [pins],c⟩,?_⟩
  intro i l
  change i+2 < 5 at l
  have : i ≤ 2 := by omega
  interval_cases i
  · exact p 0 (by omega)
  · exact p 1 (by omega)
  · exact e

theorem Frame.supply (h : Frame q d) (H : Leveled) (l : d+d ≤ n) :
    ∃ f, Holds H q d n f ∧ Tight H q d f := by
  let A := initial H
  obtain ⟨f,c,t⟩ := h.action H
  have u : Tight H q d f := fun i w => t i w.le
  have roof : A.act f (2^(q+d)) = 2^(q+(d+d)) := by rw [←Nat.add_assoc];exact t _ le_rfl
  rcases l.eq_or_lt with rfl|z
  · exact ⟨_,h.of_images c u roof,u⟩
  obtain ⟨v,w,b⟩ := jump H (roof.trans_lt (pow_lt (Nat.add_lt_add_left z q)))
  let g := term A (root H) v
  have r : 2^(q+d) < A.crit g := (pow_lt (by have := h.room;omega : q+d < q+(d+d))).trans_eq
    (roof.symm.trans w.symm)
  have a : A.crit (A.app g f) = 2^q := by
    rw [A.crit_app,c]
    exact A.crit_fix _ _ ((pow_lt (by have := h.room;omega)).trans r)
  have s : Tight H q d (A.app g f) := by
    intro i t'
    have e := pow_lt (Nat.add_lt_add_left t' q)
    exact (app_fixed (e.trans r) f).trans
      ((A.crit_fix g _ ((A.act_strictMono f e).trans_eq w.symm)).trans (u _ t'))
  exact ⟨_,h.of_images a s ((app_fixed r f).trans b),s⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.supply
