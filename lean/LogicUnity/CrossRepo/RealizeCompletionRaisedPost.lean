import LogicUnity.CrossRepo.RealizeCompletionRaisedPrefix

/-!
# One final row for an arbitrary dyadic roof

The stride-three row takes 1 to 2^q. Its second and third
sources have exponents n and n+1 and force the prescribed
last two entries, without a tower test.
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

structure Range (q d n : ℕ) : Prop extends Frame q d where
  bottom : d+d ≤ n
  top : n+1 < q

def post (q d n : ℕ) : Row × ℕ :=
  ([1,n+1,n+2,q+1,index q d+2,index q d+3],3)

def whole (q d n : ℕ) (L : List ℕ) := tape q d L ++ [post q d n]
def input (q d n : ℕ) := chart q d n ++ [2^(q+n+1)]

theorem Range.post_valid (h : Range q d n) (L : List ℕ) :
    RowAt ((tape q d L).length+1) (post q d n) := by
  rw [h.toFrame.size]
  refine ⟨?_,(by decide : 3 ≤ 6),rfl,rfl,(by unfold StepAllowed;decide : StepAllowed 6 3)⟩
  change List.Pairwise (· < ·) [1,n+1,n+2,q+1,index q d+2,index q d+3]
  have := h.bottom
  have := h.room
  have := h.top
  simp [index];omega

theorem Range.count (h : Range q d n) (L : List ℕ) :
    (whole q d n L).length = index q d+2 := by
  rw [whole,List.length_append,h.toFrame.size];rfl

theorem Range.length (h : Range q d n) : (chart q d n).length = index q d+3 := by
  rw [chart,List.length_append,h.toFrame.values_size];rfl

theorem Range.get (h : Range q d n) (b : i ≤ index q d) :
    read (input q d n) (i+1) = 2^i :=
  (read_attach (by rw [h.length];omega) _).trans (h.toFrame.get n b)

theorem Range.endpt (h : Range q d n) :
    read (input q d n) (index q d+2) = 2^(q+n) :=
  (read_attach (by rw [h.length];omega) _).trans (h.toFrame.endpt n)

theorem Range.last (h : Range q d n) :
    read (input q d n) (index q d+3) = 2^(q+n+1) := by
  rw [←h.length,input,read_end]

theorem Range.post_test (h : Range q d n) :
    (test (input q d n) (post q d n)).isSome = true := by
  let N := 2^(q+q)+1
  have t := h.top
  have g : n+1 ≤ index q d := by unfold index;omega
  have u := h.get (i:=0) (Nat.zero_le _)
  simp only [Nat.zero_add,pow_zero] at u
  simp only [test,post,List.map_cons,List.map_nil,h.last,h.endpt,u,
    h.get (show n ≤ index q d by omega),h.get g,h.get (show q ≤ index q d by unfold index;omega)]
  have b (i) (l : i ≤ q+q) : 2^i < N := Nat.lt_succ_of_le (pow_le l)
  obtain ⟨f,c,r⟩ := scaling h.base (b _ le_rfl)
  have w : ∀ x ∈ [1,2^n,2^(n+1),2^q,2^(q+n),2^(q+n+1)], x < N := by
    intro x l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl
    · exact b 0 (Nat.zero_le _)
    all_goals exact b _ (by omega)
  refine (witness_at w 3).mpr ⟨f,⟨by simp,c⟩,?_⟩
  intro i l
  change i+3 < 6 at l
  have : i ≤ 2 := by omega
  interval_cases i
  · exact r 0 (Nat.zero_le _)
  · exact r n (by omega)
  · exact r (n+1) t.le

theorem Range.admitted (h : Range q d n) (H : Leveled) (L : List ℕ) :
    Admitted (whole q d n L) (input q d n) := by
  refine admitted_snoc (h.toFrame.admitted H L h.bottom) (h.post_valid _) ?_ h.post_test
  rw [chart,last_attach]
  exact pow_lt (Nat.lt_succ_self _)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.admitted
