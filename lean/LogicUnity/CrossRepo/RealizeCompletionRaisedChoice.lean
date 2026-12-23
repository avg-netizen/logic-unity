import LogicUnity.CrossRepo.RealizeCompletionRaisedVerdict
import LogicUnity.CrossRepo.RealizeCompletionJointMinimum
import LogicUnity.CrossRepo.RealizeCompletionSplitOrder

/-!
# Reading the actual winning word on a raised input

Only one image has to be tested, at the largest requested offset.
The word is independent of the positions of the requests. A singleton
test at the last interior power controls every layout with these pins.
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


def selected (q d n : ℕ) := (witness (pins q d n) 2).getD .gen

noncomputable def winner (H : Leveled) (q d n : ℕ) :=
  term (initial H) (root H) (selected q d n)

def Pass (H : Leveled) (q d n : ℕ) (L : List ℕ) :=
  forward H (whole q d n L) (index q d) (input q d n) ∈
    RoadmapFront.front H (target (whole q d n L) (index q d))

def Hit (H : Leveled) (q d n i : ℕ) :=
  (initial H).act (winner H q d n) (2^(q+i)) = 2^(q+d+i)

theorem Range.selection (h : Range q d n) (H : Leveled) (L : List ℕ) :
    choice (whole q d n L) (index q d) (input q d n) = selected q d n ∧
    Holds H q d n (winner H q d n) := by
  have b : index q d < (whole q d n L).length := by rw [h.count];omega
  have t := choice_at (h.admitted H L) b
  rw [h.at_row] at t
  have g := tested_word H t
  rw [h.row_map] at g
  unfold RealizeTapeRecognition.test at t
  rw [h.row_map] at t
  change witness (pins q d n) 2 = _ at t
  rw [winner,selected,t,Option.getD_some]
  exact ⟨rfl,g⟩

theorem Range.winner_ok (h : Range q d n) (H : Leveled) :
    Holds H q d n (winner H q d n) := (h.selection H []).2

theorem Range.membership (h : Range q d n) (p : Picks d L) (z : L ≠ []) :
    i ∈ ask (whole q d n L) (index q d) ↔ ∃ j ∈ L, addr q j = i := by
  rw [ask,whole,(h.toFrame.active p z).requests_eq
    (List.prefix_append (tape q d L) [post q d n]),h.toFrame.request p,
    List.mem_insertionSort,List.mem_map]

theorem Range.all_hits (h : Range q d n) (H : Leveled) (p : Picks d L) (z : L ≠ []) :
    Pass H q d n L ↔ ∀ i ∈ L, Hit H q d n i := by
  have s := h.step H p z
  rw [Pass,h.test s H,chosen,(h.selection H L).1,List.map_map,List.map_inj_left]
  have eq (i : ℕ) (a : i ∈ L) :
      ((image H (RealizeQiComparison.pure (selected q d n))) ∘ read (input q d n)) (addr q i) =
        s.dyadic (addr q i) ↔ Hit H q d n i := by
    obtain ⟨u,v⟩ := p.2 i a
    rw [Function.comp_apply,h.ideal_at s u,addr,h.get (by unfold index;omega),
      ←image_eq,build,eval_pure]
    rfl
  constructor
  · intro t i a
    exact (eq i a).mp (t _ ((h.membership p z).mpr ⟨i,a,rfl⟩))
  intro t j b
  obtain ⟨i,a,rfl⟩ := (h.membership p z).mp b
  exact (eq i a).mpr (t i a)

theorem Range.down (h : Range q d n) (a : Hit H q d n i) (u : j ≤ i) :
    Hit H q d n j := by
  have b := h.winner_ok H
  exact fill b.zero b.first a u

theorem Range.head (h : Range q d n) (H : Leveled) (p : Picks d (i::L)) :
    Pass H q d n (i::L) ↔ Hit H q d n i := by
  rw [h.all_hits H p (by simp)]
  constructor
  · exact fun a => a _ (by simp)
  intro a j m
  rcases List.mem_cons.mp m with rfl|b
  · exact a
  exact h.down a ((List.pairwise_cons.mp p.1).1 _ b).le

theorem Range.near (h : Range q d n) (H : Leveled) (p : Picks d (i::L))
    (u : n < d+d+2^(j+1)) (t : i+2^j ≤ d) : Pass H q d n (i::L) :=
  (h.head H p).mpr ((h.winner_ok H).protected h.toFrame u t)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.head
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.near
