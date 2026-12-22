import LogicUnity.CrossRepo.RealizeCompletionDyadicStep
import LogicUnity.CrossRepo.RealizeTapePointwisePredCut

/-!
# Both directions on an unbounded family of active completions

Every nonempty subset of the interior positions in this family is
possible. For each such subset the old chart is least, the actual
forward output is least, and every minimal completion projects to
a minimal input. The last earlier pair has no positive crossing.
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

namespace DyadicRows
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}

open RealizeTapePointwise (PosCross Window)

def answers (d : ℕ) (is' : List ℕ) := is'.map (fun i => 2^(d-1+i))

theorem Band.chosen_eq (h : Band q d) (H : Leveled)
    (s : Step (tape q d L) (index q d)) :
    chosen H (tape q d L) (index q d) (input q d) =
      answers d (ask (tape q d L) (index q d)) := by
  have a := h.at_floor s
  rw [a.reply (s.chosen_ok H a.1)]
  apply List.map_congr_left
  intro i m
  have w : s.lo < i := (s.gap.2 _ m).1
  have x : s.lo = q+2 := by unfold Step.lo;rw [h.row_at];rfl
  have r := h.room
  unfold Step.dyadic
  rw [x]
  exact congrArg (fun n : ℕ => (2:ℕ)^n) (by rw [x] at w;unfold index;omega)

theorem Band.blocked (h : Band q d) (L : List ℕ) :
    ¬PosCross (read (input q d) (addr q d)) (read (input q d) (addr q d+1)) := by
  have e := h.twice
  have t := h.room
  have g := (h.realized L).length
  rw [input,h.size,List.length_append,List.length_singleton] at g
  have v : 2 ≤ index q d := by unfold index;omega
  have u (i) (b : i ≤ index q d) : read (input q d) (i+1) = 2^i :=
    (read_attach (by omega) _).trans (entries_read v b)
  change ¬PosCross (read (input q d) (q+d+1)) (read (input q d) (index q d+1))
  rw [u (q+d) (by unfold index;omega),u _ le_rfl]
  apply Window.no_cross
  obtain ⟨n,b⟩ := h.power
  cases n with
  | zero => rw [b] at t;omega
  | succ n =>
    refine ⟨q,n,?_,by rw [b],pow_lt ?_⟩
    · rw [pow_succ _ (n+1),←b,Nat.mul_two,←e]
    unfold index
    rw [pow_succ _ (n+1),←b]
    omega

theorem Band.both (h : Band q d) (H : Leveled) (p : Picks d L) (w : L ≠ []) :
    Step (tape q d L) (index q d) ∧
    requests (tape q d L) (index q d) = L.map (addr q) ∧
    Least (tape q d L) (input q d) ∧
    Least (target (tape q d L) (index q d))
      (forward H (tape q d L) (index q d) (input q d)) ∧
    (∀ ys ∈ front H (tape q d L), forward H (tape q d L) (index q d) ys ∈
      front H (target (tape q d L) (index q d))) ∧
    Descends H (tape q d L) (index q d) :=
  ⟨h.active p w,h.requests_eq p,(h.at_floor (h.active p w)).verdict H (h.size L)⟩

def offsets : ℕ → List ℕ
  | 0 => []
  | m+1 => (m+2)::offsets m

theorem offsets_length (m) : (offsets m).length = m := by
  induction m <;> simp [offsets, *]

theorem offsets_picks (v : m+2 ≤ d) : Picks d (offsets m) := by
  induction m generalizing d with
  | zero => simp [Picks,offsets]
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (d:=m+2) le_rfl
    rw [offsets]
    refine ⟨List.pairwise_cons.mpr ⟨fun i t => (b _ t).2,a⟩,?_⟩
    intro i t
    rcases List.mem_cons.mp t with rfl|u
    · omega
    have := b i u
    omega

theorem any_count (H : Leveled) (v : 0 < m) :
    ∃ P k xs, Step P k ∧ (ask P k).length = m ∧ Least P xs ∧
      Least (target P k) (forward H P k xs) ∧
      (∀ ys ∈ front H P, forward H P k ys ∈ front H (target P k)) ∧ Descends H P k := by
  let d := 2^(m+2)
  have g : m+2 ≤ d := (Nat.lt_two_pow_self (n:=m+2)).le
  have h : Band (d+d) d := ⟨by omega,rfl,m+2,rfl⟩
  have n : offsets m ≠ [] := by
    intro t
    have b := offsets_length m
    rw [t,List.length_nil] at b
    omega
  obtain ⟨s,t,w⟩ := h.both H (offsets_picks g) n
  exact ⟨_,_,_,s,by rw [ask,List.length_insertionSort,t,List.length_map,offsets_length],w⟩

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.both
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.any_count
