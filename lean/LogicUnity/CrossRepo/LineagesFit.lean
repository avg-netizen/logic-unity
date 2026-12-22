import LogicUnity.CrossRepo.LineagesSplit

/-!
# Primitive recursive gluing of tests at a bounded cut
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
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

def cutBool (left right : ℕ → Bool) (c : ℕ) : Bool :=
  existsB (size c+1) fun s =>
    safeCutBool c s && ((s == 0) || left (intervalCode 3 c 0 s)) &&
      ((s == size c) || right (suffixCode 3 c s))

theorem primrec_cutBool {left right : ℕ → Bool} (p : Primrec left) (q : Primrec right) :
    Primrec (cutBool left right) := by
  unfold cutBool
  apply primrec_existsB (Primrec.succ.comp primrec_size)
  have l : Primrec (fun z : ℕ × ℕ => intervalCode 3 z.1 0 z.2) :=
    (primrec_intervalCode 3).comp (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))
  exact (Primrec.and.comp (Primrec.and.comp primrec_safeCutBool
      (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0)) (p.comp l)))
    (Primrec.or.comp (Primrec.beq.comp Primrec.snd (primrec_size.comp Primrec.fst))
      (q.comp (primrec_suffixCode 3)))).to₂

theorem cut_spec (H : presents (· ≤ 3) false R) (l : Cut R t)
    {left right : ℕ → Bool}
    (p : ∀ c, pattern 3 c → (left c = true ↔ canonicalValue 3 c < t))
    (q : FirstFitSpec (tailRows R t) δ right)
    (P : pattern 3 c) :
    cutBool left right c = true ↔ canonicalValue 3 c ≤ t+δ := by
  rw [cutBool,existsB_spec,split_at_cut H l P]
  apply exists_congr
  intro s
  by_cases z : s ≤ size c
  · simp only [Nat.lt_succ_iff,z,true_and,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      safeCutBool_spec]
    constructor
    · rintro ⟨⟨a,h⟩,u⟩
      exact ⟨a,fun b => (p _ (intervalCode_pattern P b (by omega : 0+s ≤ size c))).mp
        (h.resolve_left b.ne'),fun w => (q _ (suffixCode_pattern P w)).mp (u.resolve_left w.ne)⟩
    · rintro ⟨a,h,u⟩
      refine ⟨⟨a,?_⟩,?_⟩
      · rcases Nat.eq_zero_or_pos s with r|r
        · exact Or.inl r
        exact Or.inr ((p _ (intervalCode_pattern P r (by omega : 0+s ≤ size c))).mpr (h r))
      rcases z.eq_or_lt with e|e
      · exact Or.inl e
      exact Or.inr ((q _ (suffixCode_pattern P e)).mpr (u e))
  · simp [z]

theorem zero_fit (H : presents (· ≤ 3) false R) (t : Ord) :
    FirstFitSpec (tailRows R t) 0 (fun c => size c == 1) := by
  intro c P
  rw [beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun _ => 0,⟨?_,?_⟩,fun _ => le_rfl⟩
    · intro i j e
      have := i.isLt; have := j.isLt
      omega
    · intro k s i j _
      unfold tailRows
      rcases Nat.eq_zero_or_pos k with rfl|p
      · exact (H.1 _ _).mpr le_rfl
      exact row_reflexive H p s _
  · rintro ⟨f,F,g⟩
    have l := P.1
    by_contra e
    let i : Fin (size c) := ⟨0,l⟩
    let j : Fin (size c) := ⟨1,by omega⟩
    exact (F.1 (show i < j from Nat.zero_lt_one)).not_ge ((g j).trans zero_le)

def widthBool := cutBool firstArenaBool (fun c => size c == 1)

theorem width_primrec : Primrec widthBool :=
  primrec_cutBool primrec_firstArenaBool (Primrec.beq.comp primrec_size (Primrec.const 1))

theorem width_fit (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    FirstFitSpec R (restartWidth b) widthBool := by
  have L : Cut R (restartWidth b) := fun _ s => no_rowOne_cross_first_target H
    (by decide) le_rfl A.1 A.2.1 (fun _ _ l e => (A.2.2 _ _ l e).2)
      (Order.lt_succ_iff.mp s) (Order.lt_succ b)
  have T (c) (P : pattern 3 c) : firstArenaBool c = true ↔ canonicalValue 3 c < restartWidth b :=
    (firstArenaBool_spec H A (firstStrictPair_horizon H A) P).trans
      ((firstArenaFit_iff_value_le H P b).trans Order.lt_succ_iff.symm)
  intro c P
  rw [widthBool,cut_spec H L T (zero_fit H _) P,add_zero,firstArenaFit_iff_value_le H P]

#print axioms primrec_cutBool
#print axioms cut_spec
#print axioms width_fit
#print axioms width_primrec

end
end LogicUnity.CrossRepo.Lineages
