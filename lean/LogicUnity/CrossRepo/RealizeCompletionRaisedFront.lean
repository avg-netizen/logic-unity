import LogicUnity.CrossRepo.RealizeCompletionRaisedPost

/-!
# The raised input is least on a tape one row longer

The last row cannot lower the prescribed roof even if the competing
chart begins above zero. Apply the doubling estimate to the image
of the entire chart, whose first point is fixed by this row.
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

theorem stretch_from_one (a : Admitted P xs) (z : (initial H).act f (read xs 0) = read xs 0)
    (e : (initial H).act f (read xs 1) = read xs (q+1)) (v : q+1 < xs.length)
    (w : n+1 < xs.length) :
    2^(q+n) ≤ (initial H).act f (read xs (n+1)) := by
  have t := RealizeTapePointwise.factor (i:=1) (n:=n) (map_admitted a f) (by decide)
    (by rw [List.length_map];omega)
  rw [Nat.add_comm 1 n,read_map w,read_map (by omega : 0 < xs.length),
    read_map (by omega : 1 < xs.length),e,z] at t
  have g := minimum_position a v
  have d := Nat.mul_le_mul_left (2^n) (show 2^q ≤ read xs (q+1)-read xs 0 by omega)
  rw [Nat.mul_comm,←pow_add] at d
  exact (d.trans t).trans (Nat.sub_le _ _)

theorem Range.forced (h : Range q d n) (H : Leveled)
    (a : Admitted (whole q d n L) xs) :
    2^(q+n) ≤ read xs (index q d+2) ∧ 2^(q+n+1) ≤ read xs (index q d+3) := by
  obtain ⟨f,w⟩ := ((supported_iff H).mp a).2.2.2 (post q d n) (by simp [whole])
  let A := initial H
  have c : A.crit f = read xs 1 := w.1.choose_spec
  have e : A.act f (read xs 1) = read xs (q+1) := w.2 0 (by simp [post])
  have g : A.act f (read xs (n+1)) = read xs (index q d+2) := w.2 1 (by simp [post])
  have t : A.act f (read xs (n+2)) = read xs (index q d+3) := w.2 2 (by simp [post])
  have v := a.length
  rw [h.count] at v
  have z := A.crit_fix f _ ((read_lt a.sorted (show 0 < 1 by decide) (by omega)).trans_eq c.symm)
  have u : q+1 < xs.length := by unfold index at v;omega
  have r := h.top
  exact ⟨(stretch_from_one a z e u (by omega : n+1 < xs.length)).trans_eq g,
    (stretch_from_one a z e u (by omega : n+1+1 < xs.length)).trans_eq t⟩

theorem Range.least (h : Range q d n) (H : Leveled) (L : List ℕ) :
    Least (whole q d n L) (input q d n) := by
  have a := h.admitted H L
  refine ⟨a,fun xs b => (pointwise_iff (a.length.trans b.length.symm)).mpr ?_⟩
  intro i t
  have u := b.length
  rw [h.count] at u
  rw [a.length,h.count] at t
  rcases Nat.eq_zero_or_pos i with rfl|d₀
  · have r : read (input q d n) 0 = 0 :=
      (read_attach (by rw [h.length];omega : 0 < (chart q d n).length) _).trans
        ((read_attach (by rw [h.toFrame.values_size];omega : 0 < (entries (index q d)).length) _).trans
          (entries_zero _))
    rw [r];exact Nat.zero_le _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₀.ne'
  rcases le_or_gt i (index q d) with l|l
  · rw [h.get l]
    exact (Nat.le_add_left _ _).trans (minimum_position b (by omega))
  obtain ⟨m,w⟩ := h.forced H b
  rcases show i+1 = index q d+2 ∨ i+1 = index q d+3 by omega with z|z
  · rwa [Nat.succ_eq_add_one,z,h.endpt]
  rwa [Nat.succ_eq_add_one,z,h.last]

theorem Range.front (h : Range q d n) (H : Leveled) (L : List ℕ) :
    input q d n ∈ RoadmapFront.front H (whole q d n L) := by
  have a := h.least H L
  exact (exact_front H).mpr ⟨a.1,fun _ b l => antisymm l (a.2 _ b)⟩

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.least
