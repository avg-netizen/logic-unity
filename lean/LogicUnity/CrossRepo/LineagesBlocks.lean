import LogicUnity.CrossRepo.LineagesTranslate

/-!
# From a complete block to its omega repetition and open subintervals
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

def Filled (d : Ord) := ∀ x ≤ d, Pin d x
def Before (d : Ord) := ∀ x < d, ∃ y < d, Pin y x

theorem Pin.shift (P : Pin x x) (W : ShiftWall Q x) (U : Pin d u) :
    Pin (x+d) (x+u) :=
  (P.weaken le_self_add).translate le_rfl U (fun i l _ => W.shift hQ i l)
    (fun _ _ p r => far_shift W p r)

theorem Pin.inside (P : Pin d x) (S : Band x) (B : x+coreBound ≤ d) (h : u < coreBound) :
    Pin d (x+u) := by
  obtain ⟨v,b,U⟩ := compact_pin h
  exact P.translate (((add_le_add_iff_left x).mpr b.le).trans B) U
    (fun i l t => S i l (t.trans_lt b)) (fun _ l _ r => (low_not_far (l.trans_lt b) r).elim)

theorem Filled.add (A : Filled x) (W : ShiftWall Q x) (B : Filled d) : Filled (x+d) := by
  intro z s
  rcases le_total z x with l|l
  · exact (A z l).weaken le_self_add
  have v := Ordinal.add_sub_cancel_of_le l
  have u : z-x ≤ d := (add_le_add_iff_left x).mp (v.trans_le s)
  have L := (A _ le_rfl).shift W (B _ u)
  rwa [v] at L

theorem Filled.nat (A : Filled x) (W : ShiftWall Q x) (n : ℕ) : Filled (x*(n:Ord)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    intro u h
    rw [le_antisymm h zero_le]
    exact pin_zero _
  | succ n ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact ih.add (W.mul_nat hQ n) A

theorem Filled.omega (A : Filled x) (p : 0 < x) (W : ShiftWall Q x) : Before (x*ω) := by
  intro y s
  obtain ⟨n,l⟩ := exists_mul_nat_lt_of_lt_mul_omega s
  exact ⟨_,mul_nat_lt_mul_omega p n,A.nat W n _ l.le⟩

theorem Pin.succ (P : Pin d x) (b : x+1 ≤ d) : Pin d (x+1) := by
  obtain ⟨F,i,B,E⟩ := P
  refine ⟨insert (x+1) F,Finset.mem_insert_self _ _,?_,?_⟩
  · intro y h
    rcases Finset.mem_insert.mp h with rfl|r
    · exact b
    exact B _ r
  intro g T
  have e := E g (T.sub (Finset.subset_insert _ _))
  have l := T.mono _ (Finset.mem_insert_of_mem i) _ (Finset.mem_insert_self _ _) (lt_add_one _)
  rw [e] at l
  exact le_antisymm (T.down _ (Finset.mem_insert_self _ _)) (Order.add_one_le_iff.mpr l)

#print axioms Filled.add
#print axioms Filled.nat
#print axioms Filled.omega
#print axioms Pin.succ

end
end LogicUnity.CrossRepo.Lineages
