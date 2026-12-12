import LogicUnity.CrossRepo.WindowOrder
import Proofs.N61.CoreExtraction
import Proofs.N61.StrictRows

/-! Both inclusion and dilation preserve all signed data on the same sequence
of minimal finite charts. Their rank behavior already differs at slot one. -/
namespace LogicUnity.CrossRepo.Window.Machine

open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

def dyadicSize (n : ℕ) : ℕ := 2^n + 1

noncomputable def dyadicChart (n : ℕ) (i : Fin (dyadicSize n)) : O := i.val

theorem inclusion_coherent : Coherent inclusion dyadicSize where
  valid n i m hi := lt_of_lt_of_le hi
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n m)) 1)
  mono _ _ _ _ _ h := h
  self _ _ _ := rfl
  comp _ _ _ _ _ := rfl

theorem dilation_coherent : Coherent dilation dyadicSize where
  valid n i m hi := by
    change 2^m * i < 2^(n+m) + 1
    rw [Nat.add_comm n m, pow_add]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hi))
  mono _ _ _ m _ h := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^m)
  self n i _ := by simp [dilation]
  comp n i m k _ := by simp [dilation, Nat.add_comm m k, pow_add, Nat.mul_assoc]

private theorem chart_closed (n : ℕ) : AddClosed (Set.range (dyadicChart n)) := by
  rintro _ ⟨i,rfl⟩ ⟨a,b,ha,hb,e⟩
  have mem {x : O} (h : x < dyadicChart n i) : x ∈ Set.range (dyadicChart n) := by
    obtain ⟨j,rfl⟩ := lt_omega0.mp (h.trans (natCast_lt_omega0 i.val))
    exact ⟨⟨j,(Nat.cast_lt.mp h).trans i.isLt⟩,rfl⟩
  exact ⟨a,mem ha,b,mem hb,ha,hb,e⟩

/-- No strictly increasing enumeration can lower even a single coordinate. -/
theorem dyadic_minimal (R : Rows) (n : ℕ) :
    SignedMinimal R 1 true (signedDiagram R 1 true (dyadicChart n)) (dyadicChart n) := by
  refine ⟨⟨fun _ _ h => Nat.cast_lt.mpr h, fun _ => chart_closed n,rfl⟩,?_⟩
  intro g hg le
  refine le_antisymm le ?_
  intro i
  induction i using Fin.induction with
  | zero => simp [dyadicChart]
  | succ i ih =>
    change ((i.val+1 : ℕ) : O) ≤ g i.succ
    rw [Nat.cast_succ]
    exact Order.add_one_le_of_lt (ih.trans_lt (hg.1 Fin.castSucc_lt_succ))

private theorem row_one_nat (hR : presents (· ≤ 1) true R) (a b : ℕ) :
    R 1 a b ↔ a = b := by
  have hb : (b : O) ≤ ω^ω :=
    (natCast_lt_omega0 b).le.trans (right_le_opow _ one_lt_omega0)
  rw [additive_rows_diagonal_at_omegaPower hR le_rfl Nat.one_pos le_rfl hb, Nat.cast_inj]

/-- Every positive natural dilation preserves the complete signed natural chart. -/
theorem scale_exact (hR : presents (· ≤ 1) true R) (n r : ℕ) (hr : 0 < r) :
    signedDiagram R 1 true (dyadicChart n) =
    signedDiagram R 1 true (fun i : Fin (dyadicSize n) => ((r * i.val : ℕ) : O)) := by
  apply signedDiagram_exact.mpr
  refine ⟨?_, fun _ => ⟨?_,?_⟩⟩
  · intro k i j
    fin_cases k
    · change R 0 i.val j.val ↔ R 0 (↑(r * i.val)) (↑(r * j.val))
      rw [hR.1,hR.1,Nat.cast_le,Nat.cast_le,Nat.mul_le_mul_left_iff hr]
    · change R 1 i.val j.val ↔ R 1 (↑(r * i.val)) (↑(r * j.val))
      rw [row_one_nat hR,row_one_nat hR,Nat.mul_left_cancel_iff hr]
  · intro i
    simp [dyadicChart, hr.ne']
  · intro i j l
    unfold dyadicChart
    rw [←Nat.cast_add,←Nat.cast_add,Nat.cast_inj,Nat.cast_inj,
      ←Nat.mul_add,Nat.mul_left_cancel_iff hr]

/-- Read the larger chart on the relocated slots. Only this restriction
is compared to the original diagram, so intermediate slots may be skipped. -/
def ExactCharts {D : Machine} (R : Rows) (h : Coherent D dyadicSize) : Prop :=
  ∀ n m, signedDiagram R 1 true (dyadicChart n) =
    signedDiagram R 1 true (fun i : Fin (dyadicSize n) =>
      dyadicChart (n+m) ⟨D.lift n i m,h.valid _ _ _ i.isLt⟩)

theorem inclusion_exact (R : Rows) :
    ExactCharts R inclusion_coherent := by
  intro n m
  rfl

theorem dilation_exact (hR : presents (· ≤ 1) true R) :
    ExactCharts R dilation_coherent := by
  intro n m
  exact scale_exact hR n (2^m) (by positivity)

/-- Even coherent exact maps between individually minimal charts do not
determine whether every valid cut has a rank. -/
theorem dyadic_separation (hR : presents (· ≤ 1) true R) :
    (∀ n, SignedMinimal R 1 true (signedDiagram R 1 true (dyadicChart n)) (dyadicChart n)) ∧
    ExactCharts R inclusion_coherent ∧ ExactCharts R dilation_coherent ∧
    inclusion.Ranked dyadicSize ∧ ¬ dilation.Ranked dyadicSize := by
  refine ⟨dyadic_minimal R,inclusion_exact R,dilation_exact hR,
    fun n i _ => ⟨_,inclusion_rank n i⟩,?_⟩
  exact fun h => dilation_no_rank 0 (h 0 1 (by decide))

end LogicUnity.CrossRepo.Window.Machine
