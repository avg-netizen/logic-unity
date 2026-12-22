import LogicUnity.CrossRepo.RealizeCompletionCommonLevels
import LogicUnity.CrossRepo.RealizeCompletionFloorFront

/-!
# Two explicit word actions for the sharp terminal family

The larger jump acts by addition of q on dyadic exponents through q.
It supplies all earlier wide rows. Applying it to a jump of half
this size gives the active row, including the prescribed last pin.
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

structure Band (q d : ℕ) : Prop where
  room : 2 ≤ d
  twice : q = d+d
  power : ∃ n : ℕ, d = 2^n

theorem Band.aligned (h : Band q d) : ∃ n : ℕ, q = 2^n := by
  obtain ⟨n,e⟩ := h.power
  exact ⟨n+1,by rw [pow_succ,←e,h.twice];omega⟩

theorem scaling (s : ∃ n : ℕ, q = 2^n) (b : 2^(q+q) < N) :
    ∃ w, sigN N w = 1 ∧ ∀ i ≤ q, actN N w (2^i) = 2^(q+i) := by
  obtain ⟨n,rfl⟩ := s
  have h := jump_tower n
  unfold tower at h
  rw [pow_succ _ n,Nat.mul_two] at h
  have v := Nat.two_pow_pos n
  have t := pow_lt (show 2^n < 2^n+2^n by omega)
  have e : 1 < 2^(2^n) := pow_lt v
  obtain ⟨w,c,l,u⟩ := (triple_iff (e.trans (t.trans b)) (t.trans b) b).mp h
  exact ⟨w,c,fun i z => full_growth (actN_fix (by omega)) l (u.trans_lt b) u z⟩

theorem Band.four (h : Band q d) (v : i < j) (u : j ≤ d) :
    (witness [1,2^i,2^j,2^(j+1),2^q,2^(q+i),2^(q+j),2^(q+j+1)] 4).isSome = true := by
  have w := h.twice
  have r := h.room
  let N := 2^(q+q)+1
  have b : 2^(q+q) < N := Nat.lt_succ_self _
  have cap (e : ℕ) (l : e ≤ q+q) : 2^e < N := (pow_le l).trans_lt b
  obtain ⟨f,c,t⟩ := scaling h.aligned b
  apply (witness_at (N:=N) _ 4).mpr
  · refine ⟨f,⟨by simp,c⟩,?_⟩
    intro k z
    change k+4 < 8 at z
    have kz : k ≤ 3 := by omega
    interval_cases k
    · exact t 0 (Nat.zero_le _)
    · exact t _ (by omega)
    · exact t _ (by omega)
    · exact t (j+1) (by omega)
  intro x e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cap 0 (Nat.zero_le _)
  all_goals exact cap _ (by omega)

theorem Band.two (h : Band q d) :
    (witness [2^q,2^(q+1),2^(q+d),2^(q+d+1),2^(q+q)] 2).isSome = true := by
  have w := h.twice
  have r := h.room
  let N := 2^(q+q)+1
  have b : 2^(q+q) < N := Nat.lt_succ_self _
  have cap (e : ℕ) (l : e ≤ q+q) : 2^e < N := (pow_le l).trans_lt b
  obtain ⟨f,c,t⟩ := scaling h.aligned b
  obtain ⟨g,s,y⟩ := scaling h.power (cap _ (by omega))
  have l : actN N f 1 = 2^q := by simpa using t 0 (Nat.zero_le _)
  have e (i : ℕ) (v : i ≤ d) : actN N (.dot f g) (2^(q+i)) = 2^(q+(d+i)) := by
    rw [←t i (by omega),actN_app,y i v,t (d+i) (by omega)]
  apply (witness_at (N:=N) _ 2).mpr
  · refine ⟨.dot f g,⟨by simp,?_⟩,?_⟩
    · change sigN N (.dot f g) = 2^q
      rw [sigN_app,s,l]
    intro k z
    change k+2 < 5 at z
    have kz : k ≤ 2 := by omega
    interval_cases k
    · exact e 0 (Nat.zero_le _)
    · exact e 1 (by omega)
    · have u := e d le_rfl
      rw [←w] at u
      exact u
  intro x l'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l'
  rcases l' with rfl|rfl|rfl|rfl|rfl <;> exact cap _ (by omega)

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.four
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.two
