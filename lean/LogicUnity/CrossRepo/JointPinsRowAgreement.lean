import LogicUnity.CrossRepo.JointPinsDiagonalInsert

/-!
# Evaluating signed joint-pin rows at a sequence

The same evaluation is used for rows and for the first-order
language of the image system. Neither sign needs to be discarded.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

def rowTest (n : ℕ) (x y : ℕ → IterUlt M) : Set (ℕ → Ω) :=
  {s | E n x y ↔ E n (vals x s) (vals y s)}

theorem ae_row (n : ℕ) (x y : ℕ → IterUlt M) : AE M (rowTest n x y) := by
  classical
  let A := ((List.range (n+1)).map x ++ (List.range (n+1)).map y).toFinset
  have hx (i) (h : i ≤ n) : x i ∈ A :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_range.mpr (Nat.lt_succ_of_le h))))
  have hy (i) (h : i ≤ n) : y i ∈ A :=
    List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_range.mpr (Nat.lt_succ_of_le h))))
  obtain ⟨N,_,R,H⟩ := common A 0
  let T : Set (Fin N → Ω) := {a | E n (fun i => R (x i) a) (fun i => R (y i) a)}
  have eq : E n x y ↔ prodMem M N T := by
    rw [JointPins.los]
    exact ⟨fun h => h.at (fun i w => H _ (hx i w)) (fun i w => H _ (hy i w)),
      fun h => ⟨N,R ∘ x,R ∘ y,fun i w => H _ (hx i w),fun i w => H _ (hy i w),h⟩⟩
  have tr : prodMem M N {a | E n x y ↔ a ∈ T} := by
    by_cases b : E n x y
    · exact prodMem_mono M (fun _ h => ⟨fun _ => h,fun _ => b⟩) (eq.mp b)
    exact prodMem_mono M (fun _ h => iff_of_false b h)
      ((prodMem_compl_iff M).mpr (mt eq.mpr b))
  have base : AE M {s | E n x y ↔ (fun i : Fin N => s i) ∈ T} := by
    refine ⟨N,prodMem_mono M (fun a h s e => ?_) tr⟩
    change E n x y ↔ (fun i : Fin N => s i) ∈ T
    rwa [show (fun i : Fin N => s i) = a from funext e]
  have good := AE.list (M:=M) A.toList
    (fun p => {s | val p s = R p fun i => s i}) (fun p hp => by
      have e := H p (Finset.mem_toList.mp hp)
      exact (val_cls (R p)).mono fun s w => (congrArg (fun b => val b s) e).trans w)
  apply (base.inter good).mono
  rintro s ⟨b,g⟩
  have X (i) (w : i ≤ n) : vals x s i = R (x i) fun j => s j :=
    g _ (Finset.mem_toList.mpr (hx i w))
  have Y (i) (w : i ≤ n) : vals y s i = R (y i) fun j => s j :=
    g _ (Finset.mem_toList.mpr (hy i w))
  exact b.trans ⟨fun r => E.congr r (fun i w => (X i w).symm) (fun i w => (Y i w).symm),
    fun r => E.congr r X Y⟩

def fmTest (φ : Fm) (x : ℕ → IterUlt M) : Set (ℕ → Ω) :=
  {s | Sat φ x ↔ Sat φ (vals x s)}

theorem ae_fm (φ : Fm) (x : ℕ → IterUlt M) : AE M (fmTest φ x) := by
  rcases supp_dich (M:=M) (sat_supp φ x) with h|h
  · exact h.mono fun _ r => ⟨fun _ => r,fun _ => (los_fm φ x).mpr h⟩
  exact h.mono fun _ r => iff_of_false (fun v => ((los_fm φ x).mp v).not_compl h) r

theorem ae_coord {f : IterUlt M → IterUlt M} {g : (ℕ → Ω) → ℕ → Ω}
    {x : ℕ → IterUlt M} {n : ℕ}
    (h : ∀ i < n, AE M {s | val (f (x i)) s = val (x i) (g s)}) :
    AE M {s | ∀ i < n, vals (f ∘ x) s i = vals x (g s) i} :=
  (AE.list (List.range n) (fun i => {s | val (f (x i)) s = val (x i) (g s)})
    (fun i l => h i (List.mem_range.mp l))).mono fun _ w i l => w i (List.mem_range.mpr l)

theorem eval_row {f : IterUlt M → IterUlt M} {g : (ℕ → Ω) → ℕ → Ω}
    {x y : ℕ → IterUlt M} {n : ℕ}
    (h : AE M {s | g s ∈ rowTest n x y})
    (u : ∀ i ≤ n, AE M {s | val (f (x i)) s = val (x i) (g s)})
    (v : ∀ i ≤ n, AE M {s | val (f (y i)) s = val (y i) (g s)}) :
    E n x y ↔ E n (f ∘ x) (f ∘ y) := by
  have U := ae_coord (f:=f) (g:=g) (x:=x) (n:=n+1) fun i l => u i (Nat.le_of_lt_succ l)
  have V := ae_coord (f:=f) (g:=g) (x:=y) (n:=n+1) fun i l => v i (Nat.le_of_lt_succ l)
  obtain ⟨s,⟨a,b⟩,c,d⟩ :=
    ((h.inter (ae_row n (f ∘ x) (f ∘ y))).inter (U.inter V)).nonempty
  exact a.trans (Iff.trans ⟨fun r => E.congr r (fun i w => (c i (Nat.lt_succ_of_le w)).symm)
      (fun i w => (d i (Nat.lt_succ_of_le w)).symm),
    fun r => E.congr r (fun i w => c i (Nat.lt_succ_of_le w))
      (fun i w => d i (Nat.lt_succ_of_le w))⟩ b.symm)

theorem eval_fm {f : IterUlt M → IterUlt M} {g : (ℕ → Ω) → ℕ → Ω}
    {x : ℕ → IterUlt M} {φ : Fm}
    (h : AE M {s | g s ∈ fmTest φ x})
    (u : ∀ i < bd φ, AE M {s | val (f (x i)) s = val (x i) (g s)}) :
    Sat φ x ↔ Sat φ (f ∘ x) := by
  obtain ⟨_,⟨a,b⟩,c⟩ :=
    ((h.inter (ae_fm φ (f ∘ x))).inter (ae_coord (f:=f) (g:=g) (x:=x) u)).nonempty
  exact a.trans ((sat_congr φ c).symm.trans b.symm)

theorem shift_rows {σ : ℕ → ℕ} (hσ : StrictMono σ) (n : ℕ) (x y : ℕ → IterUlt M) :
    E n x y ↔ E n (shift M σ hσ ∘ x) (shift M σ hσ ∘ y) :=
  eval_row (g:=fun s => s ∘ σ) (ae_comp hσ (ae_row n x y))
    (fun _ _ => val_shift hσ _) (fun _ _ => val_shift hσ _)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.ae_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.ae_fm
#print axioms LogicUnity.CrossRepo.JointPinsRoom.eval_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.eval_fm
#print axioms LogicUnity.CrossRepo.JointPinsRoom.shift_rows
