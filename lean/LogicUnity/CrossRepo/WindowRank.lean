import LogicUnity.CrossRepo.WindowAtlas
import LogicUnity.CrossRepo.WindowMachine

/-!
# Relocation in finite windows computes the entire signed core

On reflection samples expansion enlarges the width and completion
selects the greatest available point strictly below the cut. The raw
machine implements these operations by moving a slot and decrementing
its new index. Rank is derived from the five recursion clauses.
-/
namespace LogicUnity.CrossRepo.Window
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA
open scoped Classical
noncomputable section
private abbrev O := Ordinal.{0}
variable {R : Rows} {n m : ℕ} {a b : O}

def machine (R : Rows) : Machine := ⟨relocate R⟩

def atCut (R : Rows) (n : ℕ) (x : O) := State.cut n (slot R n x)

/-- The reflection operation uses the unordered set of coordinates.
It makes no reference to slots, enumerations or machine ranks. -/
def before (R : Rows) (n : ℕ) (x : O) := (pool R n).filter (· < x)

def previous (R : Rows) (n : ℕ) (x : O) : Option O :=
  if h : (before R n x).Nonempty then some ((before R n x).max' h) else none

def completion (R : Rows) (n : ℕ) : Option O → State
  | none => .raw Raw.base
  | some y => .tick n (slot R n y)

def cost : Option O → O
  | none => 0
  | some y => y+1

theorem previous_mem (h : previous R n a = some b) : b ∈ pool R n ∧ b < a := by
  unfold previous at h
  split at h
  · cases Option.some.inj h
    rename_i pos
    have mem := Finset.max'_mem _ pos
    simpa only [before,Finset.mem_filter] using mem
  contradiction

theorem previous_max (hb : b ∈ pool R n) (lt : b < a) :
    ∃ y, previous R n a = some y ∧ b ≤ y := by
  have u : b ∈ before R n a := Finset.mem_filter.mpr ⟨hb,lt⟩
  have h : (before R n a).Nonempty := ⟨b,u⟩
  exact ⟨_,dif_pos h,Finset.le_max' _ _ u⟩

theorem resolve_eq (ha : a ∈ pool R n) :
    Machine.resolve n (slot R n a) = completion R n (previous R n a) := by
  cases e : previous R n a with
  | none =>
    suffices slot R n a = 0 by rw [this]; rfl
    by_contra! nz
    let i : Fin (pool R n).card := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (slot_ok ha)⟩
    have mem : read R n i ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
    have lt := (slot_lt mem ha).mp ((slot_read i).trans_lt (Nat.pos_of_ne_zero nz))
    obtain ⟨y,h,_⟩ := previous_max mem lt
    rw [e] at h
    contradiction
  | some b =>
    obtain ⟨hb,lt⟩ := previous_mem e
    have l := (slot_lt hb ha).mpr lt
    suffices slot R n a = slot R n b + 1 by rw [this]; rfl
    by_contra! ne
    have gap : slot R n b + 1 < slot R n a := by omega
    let i : Fin (pool R n).card := ⟨_,gap.trans (slot_ok ha)⟩
    have mem : read R n i ∈ pool R n := Finset.orderEmbOfFin_mem _ _ _
    have low := (slot_lt hb mem).mp ((Nat.lt_succ_self _).trans_eq (slot_read i).symm)
    have high := (slot_lt mem ha).mp ((slot_read i).trans_lt gap)
    obtain ⟨y,h,le⟩ := previous_max mem high
    cases Option.some.inj (h.symm.trans e)
    exact low.not_ge le

theorem expand_complete (ha : a ∈ pool R n) (m : ℕ) :
    (machine R).E (atCut R n a) m = some (.scan n (slot R n a) m) ∧
    (machine R).M (.scan n (slot R n a) m) =
      some (completion R (n+m) (previous R (n+m) a)) := by
  refine ⟨rfl,?_⟩
  change some (Machine.resolve _ (relocate R n (slot R n a) m)) = _
  rw [relocate_slot ha,resolve_eq (pool_mono (Nat.le_add_right _ _) ha)]

theorem cost_le (R : Rows) (n : ℕ) (a : O) : cost (previous R n a) ≤ a := by
  cases h : previous R n a with
  | none => exact zero_le
  | some b => exact Order.add_one_le_of_lt (previous_mem h).2

theorem cofinal (hR : presents (· ≤ 1) true R) (ha : a ∈ pool R n) (lt : b < a) :
    ∃ N, ∀ m ≥ N, b < cost (previous R (n+(m+1)) a) := by
  obtain ⟨k,hk⟩ := (pool_cover hR b).mpr
    (lt.trans ((pool_cover hR a).mp ⟨n,ha⟩))
  refine ⟨k,fun m hm => ?_⟩
  obtain ⟨y,eq,le⟩ := previous_max (pool_mono (show k ≤ n+(m+1) by omega) hk) lt
  rw [eq]
  exact le.trans_lt (lt_add_one _)

theorem sup_cost (hR : presents (· ≤ 1) true R) (ha : a ∈ pool R n) :
    (⨆ m : ℕ, cost (previous R (n+(m+1)) a)) = a := by
  refine le_antisymm (Ordinal.iSup_le fun _ => cost_le _ _ _) (le_of_not_gt fun lt => ?_)
  obtain ⟨N,h⟩ := cofinal hR ha lt
  exact (h N le_rfl).not_ge (Ordinal.le_iSup _ N)

theorem rank_cut (hR : presents (· ≤ 1) true R) (ha : a ∈ pool R n) :
    (machine R).Rank (atCut R n a) a := by
  induction a using WellFoundedLT.induction generalizing n with
  | ind a ih =>
    apply (sup_cost hR ha) ▸ (show (machine R).Rank (atCut R n a)
      (⨆ m : ℕ, cost (previous R (n+(m+1)) a)) from ?_)
    refine .lim _ (fun m => .scan n (slot R n a) (m+1)) rfl
      (fun m => (expand_complete ha _).1) ?_
    intro m
    refine .trans rfl (expand_complete ha _).2 ?_
    cases h : previous R (n+(m+1)) a with
    | none => exact Machine.rank_base _
    | some b =>
      obtain ⟨hb,l⟩ := previous_mem h
      exact .succ rfl (ih b l hb)

end
end LogicUnity.CrossRepo.Window
