import LogicUnity.CrossRepo.RealizeCompletionDyadicPrefix

/-!
# Arbitrary request subsets in the common dyadic chart

Choose offsets strictly between 1 and d in decreasing order. Each
earlier wide row sets the predecessor to the next smaller offset.
When the list is exhausted a triple sets it to zero. The formula
is for the actual raw chain before the completion sorts it.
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

def prev : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, j => if x < j then x else prev xs j

def Picks (j : ℕ) (L : List ℕ) : Prop :=
  L.Pairwise (· > ·) ∧ ∀ x ∈ L, 2 ≤ x ∧ x < j

theorem initial_at (v : 2 ≤ q) (F : ℕ → ℕ) (u : j < n) :
    (initialRows q F n)[q+j]'(by rw [prefix_size v];omega) = supply q F j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [initialRows]
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|l
    · rw [List.getElem_append_right (by rw [prefix_size v])]
      simp only [prefix_size v,Nat.sub_self,List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [prefix_size v];omega)]
    exact ih l

theorem Band.previous (h : Band q d) (F : ℕ → ℕ) (u : j ≤ d) :
    predecessor (initialRows q F (d+1)) (addr q j) =
      if 0 < F j ∧ F j < j then addr q (F j) else 0 := by
  have e := h.twice
  have r := h.room
  have v : 2 ≤ q := by omega
  unfold predecessor
  rw [show addr q j-1 = q+j by unfold addr;omega,List.getD_eq_getElem _ _
    (by rw [prefix_size v];omega),initial_at v F (Nat.lt_succ_of_le u)]
  unfold supply
  split <;> rfl

theorem Band.chain (h : Band q d) (p : Picks j L) (l : 2 ≤ j) (u : j ≤ d)
    (f : j ≤ n) (e : ∀ i ≤ j, F i = prev L i) :
    chainXs (initialRows q F (d+1)) (q+2) n (addr q j) =
      addr q j :: (L.map (addr q) ++ [0]) := by
  induction L generalizing j n with
  | nil =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have z : chainXs (initialRows q F (d+1)) (q+2) n 0 = [0] := by
      cases n <;> simp [chainXs]
    rw [chainXs,if_pos (by unfold addr;omega)]
    change _ :: chainXs _ _ n (predecessor _ (addr q j)) = _
    rw [h.previous F u,e _ le_rfl,prev,if_neg (by omega),z]
    rfl
  | cons i is' ih =>
    obtain ⟨a,b⟩ := p.2 i (by simp)
    obtain ⟨w,t⟩ := List.pairwise_cons.mp p.1
    have pp : Picks i is' := ⟨t,fun x m =>
      ⟨(p.2 _ (List.mem_cons_of_mem i m)).1,w _ m⟩⟩
    have eq (x) (l' : x ≤ i) : F x = prev is' x := by
      rw [e _ (by omega),prev,if_neg (by omega)]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have r := ih pp a (b.le.trans u) (show i ≤ n by omega) eq
    rw [chainXs,if_pos (by unfold addr;omega)]
    change _ :: chainXs _ _ n (predecessor _ (addr q j)) = _
    rw [h.previous F u,e _ le_rfl,prev,if_pos b,if_pos (by omega),r]
    rfl

theorem Band.inserted_eq (h : Band q d) (p : Picks d L) :
    inserted (initialRows q (prev L) (d+1)) (q+2) (addr q d) = L.map (addr q) := by
  rw [inserted,h.chain p h.room le_rfl (show d ≤ addr q d by unfold addr;omega)
    (fun _ _ => rfl)]
  simp

end DyadicRows
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicRows.Band.inserted_eq
