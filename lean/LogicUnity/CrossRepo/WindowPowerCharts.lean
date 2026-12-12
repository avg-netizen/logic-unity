import LogicUnity.CrossRepo.WindowOrder
import Proofs.N61.CoreExtraction
import Proofs.N61.StrictRows

/-! Consecutive finite powers of omega are individually signed-minimal.
Nevertheless every increasing embedding of their index chains preserves
all signed atoms on the source. Hence this local requirement does not
restrict the coherent limit order at all. -/
namespace LogicUnity.CrossRepo.Window.Machine
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows} {D : Machine} {size : ℕ → ℕ}

/-- All points are positive, additively principal and below omega^omega. -/
noncomputable def powerChart (s : ℕ) (i : Fin s) : O := (ω : O) ^ (i.val : O)

theorem powerChart_pos {s : ℕ} (i : Fin s) : 0 < powerChart s i :=
  opow_pos _ omega0_pos

theorem powerChart_principal {s : ℕ} (i : Fin s) : IsPrincipal (· + ·) (powerChart s i) :=
  isPrincipal_add_omega0_opow _

theorem powerChart_strict (s : ℕ) : StrictMono (powerChart s) :=
  fun _ _ h => (isNormal_opow one_lt_omega0).strictMono (Nat.cast_lt.mpr h)

theorem powerChart_low {s : ℕ} (i : Fin s) : powerChart s i < (ω : O)^ω :=
  (isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 _)

theorem powerChart_closed (s : ℕ) : AddClosed (Set.range (powerChart s)) := by
  rintro _ ⟨i,rfl⟩ ⟨a,b,ha,hb,e⟩
  exact ((powerChart_principal i) ha hb).ne e |>.elim

/-- The only addition equalities on these positive charts are absorption
by a strictly larger right summand. -/
theorem powerChart_add {s : ℕ} (i j l : Fin s) :
    powerChart s i + powerChart s j = powerChart s l ↔ i < j ∧ j = l := by
  by_cases hj : i < j
  · rw [(powerChart_principal j).add_eq_right (powerChart_strict _ hj),
      (powerChart_strict _).injective.eq_iff]
    simp [hj]
  simp only [hj,false_and,iff_false]
  intro e
  have hji : j ≤ i := le_of_not_gt hj
  have lt : powerChart s i < powerChart s l :=
    e ▸ lt_add_of_pos_right _ (powerChart_pos j)
  have il : i < l := (powerChart_strict _).lt_iff_lt.mp lt
  let b : O := (ω : O) ^ ((i.val + 1 : ℕ) : O)
  have ib : powerChart s i < b :=
    (isNormal_opow one_lt_omega0).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have jb : powerChart s j < b := ((powerChart_strict _).monotone hji).trans_lt ib
  have lb : b ≤ powerChart s l :=
    (isNormal_opow one_lt_omega0).monotone (Nat.cast_le.mpr (Nat.succ_le_of_lt il))
  have h := (isPrincipal_add_omega0_opow (↑(i.val+1) : O)) ib jb
  exact (h.trans_le lb).ne e

/-- A lowering with the same closed signed diagram still has principal,
positive coordinates, and cannot fit closer finite powers of omega. -/
theorem powerChart_minimal (R : Rows) (s : ℕ) :
    SignedMinimal R 1 true (signedDiagram R 1 true (powerChart s)) (powerChart s) := by
  refine ⟨⟨powerChart_strict s,fun _ => powerChart_closed s,rfl⟩,?_⟩
  intro g hg le
  have atoms := (signedDiagram_exact.mp hg.2.2).2 rfl
  have positive (i : Fin s) : 0 < g i := by
    exact pos_iff_ne_zero.mpr (fun h => (powerChart_pos i).ne' ((atoms.1 i).mp h))
  have principal (i : Fin s) : IsPrincipal (· + ·) (g i) := by
    rw [isPrincipal_add_iff_add_lt_ne_self]
    intro a ha b hb e
    obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,hj,hk,e'⟩ :=
      (hg.2.1 rfl) _ ⟨i,rfl⟩ ⟨a,b,ha,hb,e⟩
    exact ((powerChart_principal i) (powerChart_strict _ (hg.1.lt_iff_lt.mp hj))
      (powerChart_strict _ (hg.1.lt_iff_lt.mp hk))).ne ((atoms.2 j k i).mp e')
  have exp (i : Fin s) : ∃ x : O, g i = (ω : O)^x := by
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp (principal i) with h | h
    · exact ((positive i).ne' h).elim
    · obtain ⟨x,e⟩ := h
      exact ⟨x,e.symm⟩
  apply le_antisymm le
  intro i
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    induction i using Fin.induction with
    | zero =>
      obtain ⟨x,hx⟩ := exp 0
      rw [hx]
      exact (isNormal_opow one_lt_omega0).monotone zero_le
    | succ i ih =>
      obtain ⟨x,hx⟩ := exp i.succ
      have gt := ih.trans_lt (hg.1 Fin.castSucc_lt_succ)
      rw [hx] at gt ⊢
      have ilt : (i.val : O) < x := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp gt
      apply (isNormal_opow one_lt_omega0).monotone
      change (↑(i.val+1) : O) ≤ x
      rw [Nat.cast_succ]
      exact Order.add_one_le_of_lt ilt

/-- The chart at each width is fixed independently of the relocation. -/
def PowerExact (D : Machine) (R : Rows) (C : D.Coherent size) : Prop :=
  ∀ n m, signedDiagram R 1 true (powerChart (size n)) =
    signedDiagram R 1 true (fun i : Fin (size n) =>
      powerChart (size (n+m)) ⟨D.lift n i m,C.valid _ _ _ i.isLt⟩)

/-- This ordinarily strong exactness requirement imposes no restriction
on the increasing relocation when the finite charts are these powers. -/
theorem Coherent.power_exact (C : D.Coherent size) (hR : presents (· ≤ 1) true R) :
    PowerExact D R C := by
  intro n m
  let f (i : Fin (size n)) : Fin (size (n+m)) :=
    ⟨D.lift n i m,C.valid _ _ _ i.isLt⟩
  have strict : StrictMono f := fun _ j h => C.mono _ _ _ _ j.isLt h
  apply signedDiagram_exact.mpr
  refine ⟨?_,fun _ => ⟨?_,?_⟩⟩
  · intro k i j
    fin_cases k
    · change R 0 (powerChart _ i) (powerChart _ j) ↔
        R 0 (powerChart _ (f i)) (powerChart _ (f j))
      rw [hR.1,hR.1,(powerChart_strict _).le_iff_le,(powerChart_strict _).le_iff_le,strict.le_iff_le]
    · change R 1 (powerChart _ i) (powerChart _ j) ↔
        R 1 (powerChart _ (f i)) (powerChart _ (f j))
      rw [additive_rows_diagonal_at_omegaPower hR le_rfl Nat.one_pos le_rfl (powerChart_low j).le,
        additive_rows_diagonal_at_omegaPower hR le_rfl Nat.one_pos le_rfl (powerChart_low (f j)).le,
        (powerChart_strict _).injective.eq_iff,(powerChart_strict _).injective.eq_iff,
        strict.injective.eq_iff]
  · intro i
    exact ⟨fun h => ((powerChart_pos i).ne' h).elim,
      fun h => ((powerChart_pos (f i)).ne' h).elim⟩
  · intro i j l
    change powerChart _ i + powerChart _ j = powerChart _ l ↔
      powerChart _ (f i) + powerChart _ (f j) = powerChart _ (f l)
    rw [powerChart_add,powerChart_add,strict.lt_iff_lt,strict.injective.eq_iff]

end LogicUnity.CrossRepo.Window.Machine
