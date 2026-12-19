import LogicUnity.CrossRepo.JointPinsBlockIndex

/-!
# Simultaneous evaluations on arbitrary finite blocks

Every set of measure one in the sequence filter contains all sequences
whose initial segment of a suitable length increases in a common
measure-one set. Normality lets us use the same ground successor
function for an entire family of tests indexed by the base.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}

theorem large_box {T : Set (ℕ → Ω)} (h : AE M T) :
    ∃ H ∈ M.U, ∃ n : ℕ, ∀ x : ℕ → Ω, (∀ i < n, x i ∈ H) →
      (∀ i j, i < j → j < n → x i < x j) → x ∈ T := by
  obtain ⟨n,z⟩ := h
  let A := {a : Fin n → Ω | ∀ x : ℕ → Ω, (∀ i : Fin n, x i = a i) → x ∈ T}
  obtain ⟨H,u,k⟩ := M.rowbottom n (fun l => ∃ a ∈ A, List.ofFn a = l)
  obtain ⟨b,mem,inc,sub⟩ := prodMem_nonempty M (prodMem_inter M (show prodMem M n A from z)
    (prodMem_inter M (prodMem_strictMono M n) (prodMem_all_mem u n)))
  refine ⟨H,u,n,fun x hx mx => ?_⟩
  let a (i : Fin n) := x i
  have w := k (List.ofFn a) (List.ofFn b) (List.length_ofFn) (List.length_ofFn)
    (List.pairwise_ofFn.mpr (fun i j h => mx i j h j.2)) (List.pairwise_ofFn.mpr inc)
    (by rintro _ m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m; exact hx _ i.2)
    (by rintro _ m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m; exact sub i)
  obtain ⟨c,hc,e⟩ := w.mpr ⟨b,mem,rfl⟩
  exact hc x (congrFun (List.ofFn_injective e).symm)

namespace Blocks

def ClosedAt (u : Ω → Ω) (x : Ω) := ∀ a < x, u a < x

theorem upper {u : Ω → Ω} {x y : Ω} (c : ClosedAt u y) (l : x < y) (m : ℕ) :
    u^[m] x < y := by
  induction m with
  | zero => exact l
  | succ m w => rw [Function.iterate_succ_apply']; exact c _ w

theorem from_base {u : Ω → Ω} (w : ∀ a, a < u a)
    (x : Ω) : StrictMono fun n : ℕ => u^[n] x := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact w _

theorem good_fill (h : Blocks p) {u : Ω → Ω} (w : ∀ a, a < u a)
    {x : ℕ → Ω} {n : ℕ} (c : ∀ i < n, ClosedAt u (x i))
    (v : ∀ i j, i < j → j < n → x i < x j)
    (i j : ℕ) (ij : i < j) (l : j < n) : fill p u x i < fill p u x j := by
  have a := (h.interval i).1
  have b := (h.interval j).2
  have m := h.mono.lt_iff_lt.mp (a.trans_lt (ij.trans b))
  have r := (short p j).trans_lt l
  rcases (Nat.le_of_lt_succ m).eq_or_lt with e|e
  · unfold fill col
    have wj : p (floor p j) ≤ i := (congrArg p e).symm.trans_le a
    rw [e]
    exact from_base w _ (show i - p (floor p j) < j - p (floor p j) by omega)
  · have q := upper (c _ r) (v _ _ e r) (col p i)
    exact q.trans_le ((from_base w _).monotone (Nat.zero_le (col p j)))

theorem pull (h : Blocks p) {ι : Type v} (e : ι ↪ Ω) (T : ι → Set (ℕ → Ω))
    (good : ∀ i, AE M (T i)) :
    ∃ u : Ω → Ω, ∀ i, AE M {x | fill p u x ∈ T i} := by
  classical
  rcases isEmpty_or_nonempty ι with E|ne
  · exact ⟨id,fun i => (E.false i).elim⟩
  choose H B N V using fun i => large_box (good i)
  let D := {x : Ω | ∀ a < x, x ∈ H (Function.invFun e a)}
  have d : D ∈ M.U := M.diag _ fun _ => B _
  choose u U lt using fun a => M.above d a
  have c : {y | ClosedAt u y} ∈ M.U := M.diag (fun a => Set.Ioi (u a)) (fun _ => M.tail _)
  refine ⟨u, fun i => ?_⟩
  let W := D ∩ (Set.Ioi (e i) ∩ {y | ClosedAt u y})
  have z : W ∈ M.U := M.U.inter_mem d (M.U.inter_mem (M.tail _) c)
  refine ⟨N i,prodMem_mono M ?_ (prodMem_inter M (prodMem_all_mem z (N i))
    (prodMem_strictMono M (N i)))⟩
  rintro a ⟨w,t⟩ x r
  have mem (j : ℕ) (l : j < N i) : x j ∈ W := by rw [r ⟨j,l⟩]; exact w _
  have inc (j k) (l : j < k) (q : k < N i) : x j < x k := by
    rw [r ⟨j,l.trans q⟩,r ⟨k,q⟩]
    exact t (show (⟨j,l.trans q⟩ : Fin (N i)) < ⟨k,q⟩ from l)
  refine V i _ ?_ (h.good_fill lt (fun j l => (mem j l).2.2) inc)
  intro j l
  have q := mem _ ((short p j).trans_lt l)
  have high : e i < fill p u x j :=
    lt_of_lt_of_le q.2.1 ((from_base lt _).monotone (Nat.zero_le (col p j)))
  have rD : fill p u x j ∈ D := by
    unfold fill
    cases col p j with
    | zero => exact q.1
    | succ => rw [Function.iterate_succ_apply']; exact U _
  simpa only [Function.leftInverse_invFun e.injective i] using rD _ high
end Blocks


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.large_box
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.good_fill
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.pull
