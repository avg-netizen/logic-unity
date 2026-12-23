import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreRows
import LogicUnity.CrossRepo.RoadCrossRootOpsCountFour
import LogicUnity.CrossRepo.RoadCrossRootMainOrder

/-!
# CROSS-ROOT: `gap_rows` tree orders on valid tapes — decidable WQO and rank-monotonicity failures

Resolves Item #18 of `BLOCKED-OPUS56.md` (queue target `CROSS-ROOT`):
1. **General `gap_rows` decidable WQO on all valid tapes**:
   For any preorder depth assignment `e : Pat → ℕ → ℕ` satisfying `Nest.Gr (e P) P.length`
   on tapes of length `≥ 2`, edge labels `l` in a decidable well-order `Λ`, and row marks `d`
   in a decidable WQO `D`, `GapRel e l d D` is a decidable well-quasi-order on all valid tapes
   (`gapRel_wqo_valid`, `gapRel_decidable`).
   We construct the canonical stack-based preorder depth `stackDep P` from `goal P`, prove
   `Nest.Gr (stackDep P) P.length` for every tape with `2 ≤ P.length` (`stackDep_gr`), and
   instantiate concrete decidable WQOs `StackGapRel` (edge labels `(kind, level)` in `ℕ ×ₗ ℕ`)
   and `StackGapRowRel` (adding `rowLe` row marks).
2. **Failure on the recursive class (`TreeBase`)**:
   - First, raw `goal`-depths do not form a preorder tree on `TreeBase` (`goal_not_preorder_on_treeBase`),
     so `gap_rows` cannot be applied directly to `goal`-depths on `TreeBase`.
   - Second, the 12-row vs 13-row `TreeBase` pair `P_cap` (`capL1`) and `Q_cls` (`clsL1`)
     satisfies `StackGapRel P_cap Q_cls`, `StackGapRowRel P_cap Q_cls`, and `NoV P_cap ∧ NoV Q_cls`,
     yet `rank P_cap > rank Q_cls` (`treeBase_stackGap_not_rank_monotone`).
3. **Failure on `OrdZ` (hence `OrdP` and `OrdW`) at 4 rows**:
   - **Pair A (`P2` vs `P3`, ranks `ω^ω > ω`)**: both in `OrdZ` (hence `OrdP`, `OrdW`),
     `NoV P2 ∧ NoV P3`, identical `goal`-tree (`= stackDep`) and identical column
     lists at every row, with `Embeds P2 P3`, `StackGapRel P2 P3`, `StackGapRowRel P2 P3`,
     and even `GapRel` with exact column-list equality (`ordZ_pairA_fails`).
   - **Pair B (`E4` vs `F4`, finite ranks `2 > 1`)**: both in `OrdZ` (hence `OrdP`, `OrdW`),
     `NoV E4 ∧ NoV F4`, identical `goal`-tree (`= stackDep`) and identical `(goal, pointer,
     kind, level)` at every row, with **two-way** `Embeds` and `StackGapRel`,
     **forward** `StackGapRowRel E4 F4` (`rowLe` / column sublist), and a universal failure
     theorem (`ordZ_pairB_universal_fails`) for every `gap_rows` relation whose tree and labels
     agree on `E4, F4` and whose mark relation holds row-wise from `E4` to `F4`.
-/
set_option autoImplicit false

namespace LogicUnity.CrossRepo.GeminiCrossRootRowOrder

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. General `gap_rows` relation: decidability and WQO on all valid tapes -/

/-- The `gap_rows` tree-embedding relation induced by depths `e`, edge labels `l`, and marks `d, D`. -/
def GapRel {Λ β : Type} [LE Λ] (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β)
    (D : β → β → Prop) (P Q : Pat) : Prop :=
  2 ≤ P.length ∧ 2 ≤ Q.length ∧
    ∃ f, WqoGord.BMap D (e P) (l P) (d P) P.length (e Q) (l Q) (d Q) Q.length f

/-- **WQO on all tapes of length `≥ 2`** (in particular on all valid tapes), directly from `gap_rows`. -/
theorem gapRel_wqo {Λ β : Type} [LinearOrder Λ] [WellFoundedLT Λ]
    (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β) (D : β → β → Prop)
    (hD : WqoGap.Wq D) (hGr : ∀ P, 2 ≤ P.length → Nest.Gr (e P) P.length) :
    ∀ S : ℕ → Pat, (∀ i, 2 ≤ (S i).length) → ∃ i j, i < j ∧ GapRel e l d D (S i) (S j) := by
  intro S hS
  obtain ⟨i, j, f, hij, hB⟩ :=
    WqoGord.gap_rows hD (fun k => e (S k)) (fun k => l (S k)) (fun k => d (S k))
      (fun k => (S k).length) (fun k => hGr (S k) (hS k))
  exact ⟨i, j, hij, hS i, hS j, f, hB⟩

/-- **WQO on all valid tapes.** -/
theorem gapRel_wqo_valid {Λ β : Type} [LinearOrder Λ] [WellFoundedLT Λ]
    (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β) (D : β → β → Prop)
    (hD : WqoGap.Wq D) (hGr : ∀ P, 2 ≤ P.length → Nest.Gr (e P) P.length) :
    ∀ S : ℕ → Pat, (∀ i, Valid (S i)) → ∃ i j, i < j ∧ GapRel e l d D (S i) (S j) :=
  fun S hV => gapRel_wqo e l d D hD hGr S (fun i => (hV i).base_len)

/-! ### Decidability of `GapRel` -/

private def decAllFin : ∀ {n : ℕ} (p : Fin n → Prop), (∀ i, Decidable (p i)) → Decidable (∀ i : Fin n, p i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, p, hp =>
    match decAllFin (fun i : Fin n => p i.castSucc) (fun i => hp i.castSucc), hp (Fin.last n) with
    | isTrue h1, isTrue h2 => isTrue (Fin.lastCases h2 h1)
    | isFalse h1, _ => isFalse (fun h => h1 (fun i => h i.castSucc))
    | _, isFalse h2 => isFalse (fun h => h2 (h (Fin.last n)))

private def decExFin : ∀ {n : ℕ} (p : Fin n → Prop), (∀ i, Decidable (p i)) → Decidable (∃ i : Fin n, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, p, hp =>
    match hp (Fin.last n) with
    | isTrue h => isTrue ⟨Fin.last n, h⟩
    | isFalse h2 =>
      match decExFin (fun i : Fin n => p i.castSucc) (fun i => hp i.castSucc) with
      | isTrue h => isTrue (by obtain ⟨i, hi⟩ := h; exact ⟨i.castSucc, hi⟩)
      | isFalse h1 => isFalse (fun ⟨i, hi⟩ => by
          refine Fin.lastCases (fun hl => h2 hl) (fun j hj => h1 ⟨j, hj⟩) i hi)

private instance decRangeGt (e : ℕ → ℕ) (z i : ℕ) :
    Decidable (∀ r : ℕ, z < r → r ≤ i → e z < e r) :=
  letI : Decidable (∀ r : Fin (i + 1), z < r.1 → e z < e r.1) :=
    decAllFin _ (fun _ => inferInstance)
  decidable_of_iff (∀ r : Fin (i + 1), z < r.1 → e z < e r.1)
    ⟨fun h r h1 h2 => h ⟨r, Nat.lt_succ_of_le h2⟩ h1,
     fun h r h1 => h r.1 h1 (Nat.le_of_lt_succ r.2)⟩

private instance decPar (e : ℕ → ℕ) (z i : ℕ) : Decidable (Nest.Par e z i) := by
  unfold Nest.Par
  infer_instance

private instance decUp (e : ℕ → ℕ) (r x : ℕ) : Decidable (Nest.Up e r x) := by
  unfold Nest.Up
  infer_instance

private instance decUpE (e : ℕ → ℕ) (x y : ℕ) : Decidable (WqoGord.UpE e x y) := by
  unfold WqoGord.UpE
  infer_instance

/-- Extend a finite map `g : Fin (n + 1) → Fin (m + 1)` to `ℕ → ℕ`. -/
def extFin {n m : ℕ} (g : Fin (n + 1) → Fin (m + 1)) (k : ℕ) : ℕ :=
  if h : k ≤ n then (g ⟨k, Nat.lt_succ_of_le h⟩).1 else 0

/-- Bounded formulation of `BMap` for a finite map `g : Fin (n + 1) → Fin (m + 1)`. -/
def BMapFin {Λ β : Type} [LE Λ] (D : β → β → Prop)
    (e : ℕ → ℕ) (l : ℕ → Λ) (d : ℕ → β) (n : ℕ)
    (e' : ℕ → ℕ) (l' : ℕ → Λ) (d' : ℕ → β) (m : ℕ)
    (g : Fin (n + 1) → Fin (m + 1)) : Prop :=
  (extFin g 2 = 2) ∧
  (∀ i : Fin (n + 1), ∀ j : Fin (n + 1), 2 ≤ i.1 → i.1 < j.1 → extFin g i.1 < extFin g j.1) ∧
  (∀ i : Fin (n + 1), 3 ≤ i.1 → l i.1 ≤ l' (extFin g i.1)) ∧
  (∀ z : Fin (n + 1), ∀ i : Fin (n + 1), 2 ≤ z.1 → Nest.Par e z.1 i.1 →
    Nest.Up e' (extFin g z.1) (extFin g i.1)) ∧
  (∀ z : Fin (n + 1), ∀ i : Fin (n + 1), 2 ≤ z.1 → Nest.Par e z.1 i.1 →
    ∀ r : Fin (m + 1), extFin g z.1 < r.1 → Nest.Up e' r.1 (extFin g i.1) → l i.1 ≤ l' r.1) ∧
  (∀ i : Fin (n + 1), 2 ≤ i.1 → D (d i.1) (d' (extFin g i.1))) ∧
  (∀ i : Fin (n + 1), ∀ j : Fin (n + 1), ∀ x : Fin (m + 1),
    2 ≤ i.1 → 2 ≤ j.1 → 2 ≤ x.1 →
    WqoGord.UpE e' x.1 (extFin g i.1) → WqoGord.UpE e' x.1 (extFin g j.1) →
    ∃ c : Fin (n + 1), 2 ≤ c.1 ∧ WqoGord.UpE e c.1 i.1 ∧ WqoGord.UpE e c.1 j.1 ∧
      WqoGord.UpE e' x.1 (extFin g c.1))

private instance decBMapFin {Λ β : Type} [LE Λ] [hL : DecidableLE Λ]
    (D : β → β → Prop) [hD : DecidableRel D]
    (e : ℕ → ℕ) (l : ℕ → Λ) (d : ℕ → β) (n : ℕ)
    (e' : ℕ → ℕ) (l' : ℕ → Λ) (d' : ℕ → β) (m : ℕ)
    (g : Fin (n + 1) → Fin (m + 1)) : Decidable (BMapFin D e l d n e' l' d' m g) := by
  unfold BMapFin
  refine @instDecidableAnd _ _ inferInstance ?_
  refine @instDecidableAnd _ _ (decAllFin _ fun _ => decAllFin _ fun _ => inferInstance) ?_
  refine @instDecidableAnd _ _ (decAllFin _ fun i =>
    letI := hL (l i.1) (l' (extFin g i.1)); inferInstance) ?_
  refine @instDecidableAnd _ _ (decAllFin _ fun _ => decAllFin _ fun _ => inferInstance) ?_
  refine @instDecidableAnd _ _ (decAllFin _ fun z => decAllFin _ fun i =>
    letI : Decidable (∀ r : Fin (m + 1), extFin g z.1 < r.1 → Nest.Up e' r.1 (extFin g i.1) → l i.1 ≤ l' r.1) :=
      decAllFin _ fun r => letI := hL (l i.1) (l' r.1); inferInstance
    inferInstance) ?_
  refine @instDecidableAnd _ _ (decAllFin _ fun i =>
    letI := hD (d i.1) (d' (extFin g i.1)); inferInstance) ?_
  exact decAllFin _ fun i => decAllFin _ fun j => decAllFin _ fun x =>
    letI : Decidable (∃ c : Fin (n + 1), 2 ≤ c.1 ∧ WqoGord.UpE e c.1 i.1 ∧
        WqoGord.UpE e c.1 j.1 ∧ WqoGord.UpE e' x.1 (extFin g c.1)) :=
      decExFin _ fun _ => inferInstance
    inferInstance

theorem exists_bmap_iff_fin {Λ β : Type} [LE Λ] (D : β → β → Prop)
    (e : ℕ → ℕ) (l : ℕ → Λ) (d : ℕ → β) (n : ℕ)
    (e' : ℕ → ℕ) (l' : ℕ → Λ) (d' : ℕ → β) (m : ℕ) (hn : 2 ≤ n) :
    (∃ f, WqoGord.BMap D e l d n e' l' d' m f) ↔
    (∃ g : Fin (n + 1) → Fin (m + 1), BMapFin D e l d n e' l' d' m g) := by
  constructor
  · rintro ⟨f, hB⟩
    let g : Fin (n + 1) → Fin (m + 1) := fun k =>
      if hk : 2 ≤ k.1 then ⟨f k.1, Nat.lt_succ_of_le (hB.le k.1 hk (Nat.le_of_lt_succ k.2))⟩
      else ⟨0, Nat.zero_lt_succ m⟩
    have hf : ∀ k, 2 ≤ k → k ≤ n → extFin g k = f k := by
      intro k hk1 hk2
      simp [extFin, g, hk1, hk2]
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf 2 le_rfl hn]; exact hB.two
    · intro i j hi hij
      rw [hf i.1 hi (Nat.le_of_lt_succ i.2), hf j.1 (by omega) (Nat.le_of_lt_succ j.2)]
      exact hB.mono i.1 j.1 hi hij (Nat.le_of_lt_succ j.2)
    · intro i hi
      rw [hf i.1 (by omega) (Nat.le_of_lt_succ i.2)]
      exact hB.num i.1 hi (Nat.le_of_lt_succ i.2)
    · intro z i hz hp
      rw [hf z.1 hz (Nat.le_of_lt_succ z.2), hf i.1 (by have := hp.1; omega) (Nat.le_of_lt_succ i.2)]
      exact hB.anc z.1 i.1 hz (Nat.le_of_lt_succ i.2) hp
    · intro z i hz hp r hr hu
      rw [hf z.1 hz (Nat.le_of_lt_succ z.2)] at hr
      rw [hf i.1 (by have := hp.1; omega) (Nat.le_of_lt_succ i.2)] at hu
      exact hB.gap z.1 i.1 hz (Nat.le_of_lt_succ i.2) hp r.1 hr hu
    · intro i hi
      rw [hf i.1 hi (Nat.le_of_lt_succ i.2)]
      exact hB.mark i.1 hi (Nat.le_of_lt_succ i.2)
    · intro i j x hi hj hx hxi hxj
      rw [hf i.1 hi (Nat.le_of_lt_succ i.2)] at hxi
      rw [hf j.1 hj (Nat.le_of_lt_succ j.2)] at hxj
      obtain ⟨c, hc, hci, hcj, hxc⟩ :=
        hB.mt i.1 j.1 x.1 hi (Nat.le_of_lt_succ i.2) hj (Nat.le_of_lt_succ j.2) hx hxi hxj
      have hcn : c ≤ n := le_trans hci.le (Nat.le_of_lt_succ i.2)
      exact ⟨⟨c, Nat.lt_succ_of_le hcn⟩, hc, hci, hcj, by rw [hf c hc hcn]; exact hxc⟩
  · rintro ⟨g, h2, hmono, hnum, hanc, hgap, hmark, hmt⟩
    have hle : ∀ i, 2 ≤ i → i ≤ n → extFin g i ≤ m := fun i _ hi => by
      simp only [extFin, hi, dite_true]
      exact Nat.le_of_lt_succ (g ⟨i, Nat.lt_succ_of_le hi⟩).2
    refine ⟨extFin g, ⟨⟨h2, ?_, hle, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro i j hi hij hj
      exact hmono ⟨i, by omega⟩ ⟨j, Nat.lt_succ_of_le hj⟩ hi hij
    · intro i hi hin
      exact hnum ⟨i, Nat.lt_succ_of_le hin⟩ hi
    · intro z i hz hin hp
      exact hanc ⟨z, by have := hp.1; omega⟩ ⟨i, Nat.lt_succ_of_le hin⟩ hz hp
    · intro z i hz hin hp r hr hu
      have hrm : r ≤ m := le_trans hu.1.le (hle i (by have := hp.1; omega) hin)
      exact hgap ⟨z, by have := hp.1; omega⟩ ⟨i, Nat.lt_succ_of_le hin⟩ hz hp
        ⟨r, Nat.lt_succ_of_le hrm⟩ hr hu
    · intro i hi hin
      exact hmark ⟨i, Nat.lt_succ_of_le hin⟩ hi
    · intro i j x hi hin hj hjn hx hxi hxj
      have hxm : x ≤ m := le_trans hxi.le (hle i hi hin)
      obtain ⟨c, hc, hci, hcj, hxc⟩ :=
        hmt ⟨i, Nat.lt_succ_of_le hin⟩ ⟨j, Nat.lt_succ_of_le hjn⟩ ⟨x, Nat.lt_succ_of_le hxm⟩
          hi hj hx hxi hxj
      exact ⟨c.1, hc, hci, hcj, hxc⟩

/-- **Every `gap_rows` relation with decidable labels and marks is decidable.** -/
@[implicit_reducible]
def gapRel_decidable {Λ β : Type} [LE Λ] [DecidableLE Λ]
    (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β)
    (D : β → β → Prop) [DecidableRel D] :
    DecidableRel (GapRel e l d D) := by
  intro P Q
  unfold GapRel
  by_cases hP : 2 ≤ P.length
  · by_cases hQ : 2 ≤ Q.length
    · refine decidable_of_iff
        (∃ g : Fin (P.length + 1) → Fin (Q.length + 1),
          BMapFin D (e P) (l P) (d P) P.length (e Q) (l Q) (d Q) Q.length g) ?_
      rw [← exists_bmap_iff_fin D (e P) (l P) (d P) P.length (e Q) (l Q) (d Q) Q.length hP]
      simp [hP, hQ]
    · exact isFalse (fun h => hQ h.2.1)
  · exact isFalse (fun h => hP h.1)

/-! ## 2. The canonical stack-based preorder tree `stackDep` on all valid tapes -/

/-- Pop stack entries strictly above `g`, keeping the root `2` at the bottom. -/
def popAbove (g : ℕ) : List ℕ → List ℕ
  | [] => [2]
  | [x] => [x]
  | x :: xs => if g < x then popAbove g xs else x :: xs

theorem popAbove_nonempty (g : ℕ) : ∀ s : List ℕ, popAbove g s ≠ []
  | [] => by simp [popAbove]
  | [_] => by simp [popAbove]
  | x :: y :: xs => by
    unfold popAbove
    split
    · exact popAbove_nonempty g (y :: xs)
    · simp

theorem popAbove_len_le (g : ℕ) : ∀ s : List ℕ, s ≠ [] → (popAbove g s).length ≤ s.length
  | [], h => absurd rfl h
  | [_], _ => by simp [popAbove]
  | x :: y :: xs, _ => by
    unfold popAbove
    split
    · have ih := popAbove_len_le g (y :: xs) (by simp)
      simp only [List.length_cons] at ih ⊢
      omega
    · exact le_rfl

/-- Stack state after reading rows `2, ..., r` of `P`. -/
def rowStack (P : Pat) : ℕ → List ℕ
  | 0 => [2]
  | 1 => [2]
  | 2 => [2]
  | r + 1 => (r + 1) :: popAbove (goal P (r + 1)) (rowStack P r)

/-- Preorder tree depth of row `r` in the stack tree of `P`: `stackDep P 2 = 0`,
and `stackDep P r = (rowStack P r).length - 1` for `r ≥ 2`. -/
def stackDep (P : Pat) (r : ℕ) : ℕ :=
  (rowStack P r).length - 1

theorem rowStack_len_ge_two (P : Pat) : ∀ r, 3 ≤ r → 2 ≤ (rowStack P r).length
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | n + 3, _ => by
    have hstep : rowStack P (n + 3) = (n + 3) :: popAbove (goal P (n + 3)) (rowStack P (n + 2)) := rfl
    rw [hstep, List.length_cons]
    have hne := popAbove_nonempty (goal P (n + 3)) (rowStack P (n + 2))
    have hpos : 1 ≤ (popAbove (goal P (n + 3)) (rowStack P (n + 2))).length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    omega

theorem rowStack_nonempty (P : Pat) : ∀ r, rowStack P r ≠ []
  | 0 => by simp [rowStack]
  | 1 => by simp [rowStack]
  | 2 => by simp [rowStack]
  | n + 3 => by
    have hstep : rowStack P (n + 3) = (n + 3) :: popAbove (goal P (n + 3)) (rowStack P (n + 2)) := rfl
    rw [hstep]
    simp

/-- **`stackDep` satisfies `Nest.Gr` for EVERY tape `P` of length `≥ 2`.** -/
theorem stackDep_gr (P : Pat) (_ : 2 ≤ P.length) : Nest.Gr (stackDep P) P.length where
  root := by
    intro i hi _
    have h2 : stackDep P 2 = 0 := rfl
    have hi2 := rowStack_len_ge_two P i hi
    rw [h2]
    unfold stackDep
    omega
  one := by
    intro i hi _
    unfold stackDep
    have hstep : rowStack P (i + 1) = (i + 1) :: popAbove (goal P (i + 1)) (rowStack P i) := by
      rcases i with _ | _ | i'
      · omega
      · omega
      · rfl
    rw [hstep, List.length_cons]
    have hle := popAbove_len_le (goal P (i + 1)) (rowStack P i) (rowStack_nonempty P i)
    have hpos : 1 ≤ (rowStack P i).length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (rowStack_nonempty P i))
    omega

/-! ### Concrete decidable WQOs on all valid tapes -/

/-- Lexicographic pair `(kind, level)` with kernel-reducible decidable order and `WellFoundedLT`. -/
structure FormKey where
  k : ℕ
  lv : ℕ
deriving DecidableEq

instance : LE FormKey where
  le a b := a.k < b.k ∨ (a.k = b.k ∧ a.lv ≤ b.lv)

instance : LT FormKey where
  lt a b := a.k < b.k ∨ (a.k = b.k ∧ a.lv < b.lv)

instance : DecidableLE FormKey := fun a b => by
  change Decidable (a.k < b.k ∨ (a.k = b.k ∧ a.lv ≤ b.lv))
  infer_instance

instance : DecidableLT FormKey := fun a b => by
  change Decidable (a.k < b.k ∨ (a.k = b.k ∧ a.lv < b.lv))
  infer_instance

instance : LinearOrder FormKey where
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans h1 h2⟩
  le_antisymm a b h1 h2 := by
    cases a; cases b
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · omega
    · omega
    · omega
    · congr; exact le_antisymm h1 h2
  le_total a b := by
    rcases lt_trichotomy a.k b.k with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.lv b.lv with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    change (a.k < b.k ∨ (a.k = b.k ∧ a.lv < b.lv)) ↔
      (a.k < b.k ∨ (a.k = b.k ∧ a.lv ≤ b.lv)) ∧ ¬ (b.k < a.k ∨ (b.k = a.k ∧ b.lv ≤ a.lv))
    omega
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

instance : WellFoundedLT FormKey :=
  ⟨Subrelation.wf (r := InvImage (· < ·) (fun a : FormKey => toLex (a.k, a.lv)))
    (fun {a b} h => by
      dsimp only [InvImage]
      rcases h with h | ⟨e, h⟩
      · exact Prod.Lex.left _ _ h
      · rw [e]; exact Prod.Lex.right _ h)
    (InvImage.wf _ wellFounded_lt)⟩

/-- Edge label `(kind, level)` in the well-order `FormKey`, matching `PlainMore.FormLe`. -/
def formLbl (P : Pat) (r : ℕ) : FormKey :=
  ⟨kind P r, level P r⟩

/-- Row at 1-based index `r` (default `([], 0)` out of bounds). -/
def rowAt (P : Pat) (r : ℕ) : Row × ℕ :=
  P.getD (r - 1) ([], 0)

/-- `gap_rows` relation with `stackDep` and `(kind, level)` edge labels (no extra marks). -/
def StackGapRel (P Q : Pat) : Prop :=
  GapRel stackDep formLbl (fun _ _ => ()) (fun _ _ => True) P Q

/-- `gap_rows` relation with `stackDep`, `(kind, level)` edge labels, and `rowLe` row marks. -/
def StackGapRowRel (P Q : Pat) : Prop :=
  GapRel stackDep formLbl rowAt (fun a b => rowLe a b = true) P Q

theorem stackGapRel_wqo :
    ∀ S : ℕ → Pat, (∀ i, Valid (S i)) → ∃ i j, i < j ∧ StackGapRel (S i) (S j) :=
  gapRel_wqo_valid stackDep formLbl (fun _ _ => ()) (fun _ _ => True)
    (fun _ => ⟨0, 1, Nat.zero_lt_one, trivial⟩) stackDep_gr

theorem stackGapRowRel_wqo :
    ∀ S : ℕ → Pat, (∀ i, Valid (S i)) → ∃ i j, i < j ∧ StackGapRowRel (S i) (S j) :=
  gapRel_wqo_valid stackDep formLbl rowAt (fun a b => rowLe a b = true)
    (fun f => rowLe_wqo f) stackDep_gr

@[implicit_reducible]
def stackGapRel_decidable : DecidableRel StackGapRel :=
  gapRel_decidable stackDep formLbl (fun _ _ => ()) (fun _ _ => True)

@[implicit_reducible]
def stackGapRowRel_decidable : DecidableRel StackGapRowRel :=
  gapRel_decidable stackDep formLbl rowAt (fun a b => rowLe a b = true)

/-! ## 3. Failure on the recursive class (`TreeBase`) -/

/-- Smallest `Tr.leaf` block in `TreeBase` (rank `ε₀`, 3 rows after `stem`). -/
def L1 : Tr := .leaf (Product.advance [([0, 1, 2, 3, 4, 5], 3)]) 0

/-- 12-row `TreeBase` tape: one closed row with a `.cap` over two `.eps` steps. -/
def capL1 : Tr := .row .cls L1 .eps (.cap .eps (.cat (.one .eps) (.one .eps)))

/-- 13-row `TreeBase` tape: one closed row with three `.eps` steps. -/
def clsL1 : Tr := .row .cls L1 .eps (.cat (.one .eps) (.cat (.one .eps) (.one .eps)))

def P_cap : Pat := stem ++ capL1.rows
def Q_cls : Pat := stem ++ clsL1.rows

/-- Raw `goal`-depth of row `r` (computed recursively with fuel `r`). -/
def goalDepAux (P : Pat) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r => if r ≤ 2 then 0 else goalDepAux P fuel (goal P r) + 1

def goalDep (P : Pat) (r : ℕ) : ℕ := goalDepAux P r r

/-- **The raw `goal` pointer graph on `TreeBase` is not a preorder tree**:
in `P_cap`, row 7 and row 9 both have `goal = 4` (depth 3), and row 11 jumps back to `goal = 7`
(depth 4), so `goalDep P_cap` does not even have `Nest.Up (goalDep P_cap) 7 11`. -/
theorem goal_not_preorder_on_treeBase :
    goal P_cap 7 = 4 ∧ goal P_cap 9 = 4 ∧ goal P_cap 11 = 7 ∧
    goalDep P_cap 7 = 3 ∧ goalDep P_cap 9 = 3 ∧ goalDep P_cap 11 = 4 ∧
    ¬ Nest.Up (goalDep P_cap) 7 11 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have h9 := h.2 9 (by omega) (by omega)
  have e7 : goalDep P_cap 7 = 3 := by decide +kernel
  have e9 : goalDep P_cap 9 = 3 := by decide +kernel
  omega

/-- Both `capL1` and `clsL1` belong to `TreeBase`, and both `P_cap` and `Q_cls` have no `V` rows. -/
theorem treeBase_cap_cls_in :
    TreeBase capL1.rows ∧ TreeBase clsL1.rows ∧ NoV P_cap ∧ NoV Q_cls := by
  have h1 : capL1.desc.isSome = true := by decide +kernel
  have h2 : clsL1.desc.isSome = true := by decide +kernel
  have hlenP : P_cap.length = 12 := by decide +kernel
  have hlenQ : Q_cls.length = 13 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp h1
    exact (descT_class capL1.rows).mp (by rw [desc_reads hD]; rfl)
  · obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp h2
    exact (descT_class clsL1.rows).mp (by rw [desc_reads hE]; rfl)
  · intro i hi hlen
    have hlen' : i ≤ 12 := hlenP ▸ hlen
    have hdec : ∀ k ∈ List.range 13, 3 ≤ k → kind P_cap k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi
  · intro i hi hlen
    have hlen' : i ≤ 13 := hlenQ ▸ hlen
    have hdec : ∀ k ∈ List.range 14, 3 ≤ k → kind Q_cls k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi

/-- **`rank P_cap > rank Q_cls`**: proved from their descriptions via `cmpG_gt`. -/
theorem treeBase_cap_gt_cls :
    ∃ x y : O, HasRankRaw P_cap x ∧ HasRankRaw Q_cls y ∧ y < x := by
  have h1 : capL1.desc.isSome = true := by decide +kernel
  have h2 : clsL1.desc.isSome = true := by decide +kernel
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp h2
  have sD := descT_sound (desc_reads hD)
  have sE := descT_sound (desc_reads hE)
  have hcmp : cmpG D E = .gt := by
    have h : (capL1.desc.bind fun d => clsL1.desc.map fun e => cmpG d e) = some .gt := by
      decide +kernel
    rw [hD, hE] at h
    exact Option.some.inj h
  refine ⟨D.rank, E.rank, sD.block.rank, sE.block.rank, ?_⟩
  exact (cmpG_gt ⟨D, sD.ok⟩ ⟨E, sE.ok⟩).mp hcmp

/-- Explicit witness map `g_cap : Fin 13 → Fin 14` sending `2..10 ↦ 2..10`, `11 ↦ 12`, `12 ↦ 13`. -/
def g_cap : Fin (P_cap.length + 1) → Fin (Q_cls.length + 1) := fun k =>
  if h : k.1 ≤ 10 then
    ⟨k.1, by
      have hq : Q_cls.length = 13 := by decide +kernel
      omega⟩
  else
    ⟨k.1 + 1, by
      have hp : P_cap.length = 12 := by decide +kernel
      have hq : Q_cls.length = 13 := by decide +kernel
      have hk := k.2
      omega⟩

/-- **`StackGapRowRel P_cap Q_cls` and `StackGapRel P_cap Q_cls` both hold.** -/
theorem treeBase_stackGap_holds :
    StackGapRowRel P_cap Q_cls ∧ StackGapRel P_cap Q_cls := by
  have hP : 2 ≤ P_cap.length := by decide +kernel
  have hQ : 2 ≤ Q_cls.length := by decide +kernel
  have hfin : BMapFin (fun a b => rowLe a b = true)
      (stackDep P_cap) (formLbl P_cap) (rowAt P_cap) P_cap.length
      (stackDep Q_cls) (formLbl Q_cls) (rowAt Q_cls) Q_cls.length g_cap := by
    decide +kernel
  have hB : ∃ f, WqoGord.BMap (fun a b => rowLe a b = true)
      (stackDep P_cap) (formLbl P_cap) (rowAt P_cap) P_cap.length
      (stackDep Q_cls) (formLbl Q_cls) (rowAt Q_cls) Q_cls.length f :=
    (exists_bmap_iff_fin _ _ _ _ _ _ _ _ _ hP).mpr ⟨g_cap, hfin⟩
  refine ⟨⟨hP, hQ, hB⟩, ⟨hP, hQ, ?_⟩⟩
  obtain ⟨f, hf⟩ := hB
  exact ⟨f, ⟨hf.toUMap, fun _ _ _ => trivial, hf.mt⟩⟩

/-- **Combined counterexample on `TreeBase`**: `StackGapRowRel` (and `StackGapRel`) is a decidable
WQO on all valid tapes, yet fails rank monotonicity on `TreeBase` (with `NoV`, at 12 vs 13 rows). -/
theorem treeBase_stackGap_not_rank_monotone :
    TreeBase capL1.rows ∧ TreeBase clsL1.rows ∧ NoV P_cap ∧ NoV Q_cls ∧
    StackGapRowRel P_cap Q_cls ∧ StackGapRel P_cap Q_cls ∧
    ∃ x y : O, HasRankRaw P_cap x ∧ HasRankRaw Q_cls y ∧ y < x :=
  ⟨treeBase_cap_cls_in.1, treeBase_cap_cls_in.2.1, treeBase_cap_cls_in.2.2.1,
   treeBase_cap_cls_in.2.2.2, treeBase_stackGap_holds.1, treeBase_stackGap_holds.2,
   treeBase_cap_gt_cls⟩

/-! ## 4. Failure on `OrdZ`, `OrdP`, and `OrdW` at 4 rows -/

theorem ordZ_to_ordP {P : Pat} (h : OrdZ P) : OrdP P :=
  (Main.classes_map .ordZ .ordP).mpr (by decide +kernel) P h

theorem ordZ_to_ordW {P : Pat} (h : OrdZ P) : Wide.OrdW P :=
  Wide.ordP_ordW (ordZ_to_ordP h)

/-! ### Pair A: `P2` (rank `ω^ω`) vs `P3` (rank `ω`), identical column lists -/

def P2 : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 2)]
def P3 : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3)]

private def ot_one : Ot := .pw .z .z
private def ot_two : Ot := .pw .z ot_one
private def ot_omega : Ot := .pw ot_one .z
private def ot_omega_omega : Ot := .pw ot_omega .z

theorem P2_in_ordZ_and_rank : OrdZ P2 ∧ HasRankRaw P2 (ω ^ ω) := by
  have hw : Tool.wide 5 P2 = some (some ot_omega_omega) := rfl
  have ⟨hZ, hR⟩ := Tool.wide_yes hw
  refine ⟨hZ, ?_⟩
  have hv : ot_omega_omega.val = ω ^ ω := by
    simp [ot_omega_omega, ot_omega, ot_one, Ot.val]
  simpa [hv] using hR.rank

theorem P3_in_ordZ_and_rank : OrdZ P3 ∧ HasRankRaw P3 ω := by
  have hw : Tool.wide 5 P3 = some (some ot_omega) := rfl
  have ⟨hZ, hR⟩ := Tool.wide_yes hw
  refine ⟨hZ, ?_⟩
  have hv : ot_omega.val = ω := by
    simp [ot_omega, ot_one, Ot.val]
  simpa [hv] using hR.rank

/-- Even with exact column-list equality as the mark relation, `BMap` holds from `P2` to `P3`
with `f = id`, and `PlainMore.Embeds P2 P3` also holds. -/
theorem ordZ_pairA_fails :
    OrdZ P2 ∧ OrdZ P3 ∧ OrdP P2 ∧ OrdP P3 ∧ Wide.OrdW P2 ∧ Wide.OrdW P3 ∧
    NoV P2 ∧ NoV P3 ∧
    HasRankRaw P2 (ω ^ ω) ∧ HasRankRaw P3 ω ∧ (ω : O) < ω ^ ω ∧
    Embeds P2 P3 ∧
    StackGapRel P2 P3 ∧ StackGapRowRel P2 P3 ∧
    GapRel stackDep formLbl rowAt (fun a b => a.1 = b.1) P2 P3 := by
  have hP2 := P2_in_ordZ_and_rank
  have hP3 := P3_in_ordZ_and_rank
  have hlt : (ω : O) < ω ^ ω := by
    have hmono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0
    simpa [Ordinal.opow_one] using hmono
  have hNoV2 : NoV P2 := by
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [P2, base] using hlen
    have hdec : ∀ k ∈ List.range 5, 3 ≤ k → kind P2 k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi
  have hNoV3 : NoV P3 := by
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [P3, base] using hlen
    have hdec : ∀ k ∈ List.range 5, 3 ≤ k → kind P3 k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi
  have hEmb : Embeds P2 P3 := by
    refine ⟨id, rfl, fun _ _ _ hij _ => hij, fun _ _ h => h, ?_⟩
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [P2, base] using hlen
    refine ⟨?_, 1, le_rfl, ?_, fun j hj1 hj2 => by omega⟩
    · have hdec : ∀ k ∈ List.range 5, 3 ≤ k →
          kind P2 k < kind P3 k ∨ (kind P2 k = kind P3 k ∧ level P2 k ≤ level P3 k) := by
        decide +kernel
      exact hdec i (List.mem_range.mpr (by omega)) hi
    · have hdec : ∀ k ∈ List.range 5, 3 ≤ k → goal P2 k = goal P3 k := by decide +kernel
      exact (hdec i (List.mem_range.mpr (by omega)) hi).symm
  have hEqCol : GapRel stackDep formLbl rowAt (fun a b => a.1 = b.1) P2 P3 := by
    have h2 : 2 ≤ P2.length := by decide +kernel
    have h3 : 2 ≤ P3.length := by decide +kernel
    refine ⟨h2, h3, (exists_bmap_iff_fin _ _ _ _ _ _ _ _ _ h2).mpr ⟨id, by decide +kernel⟩⟩
  have hRow : StackGapRowRel P2 P3 := by
    have h2 : 2 ≤ P2.length := by decide +kernel
    have h3 : 2 ≤ P3.length := by decide +kernel
    refine ⟨h2, h3, (exists_bmap_iff_fin _ _ _ _ _ _ _ _ _ h2).mpr ⟨id, by decide +kernel⟩⟩
  have hStk : StackGapRel P2 P3 := by
    obtain ⟨h2, h3, f, hf⟩ := hRow
    exact ⟨h2, h3, f, ⟨hf.toUMap, fun _ _ _ => trivial, hf.mt⟩⟩
  exact ⟨hP2.1, hP3.1, ordZ_to_ordP hP2.1, ordZ_to_ordP hP3.1,
    ordZ_to_ordW hP2.1, ordZ_to_ordW hP3.1, hNoV2, hNoV3,
    hP2.2, hP3.2, hlt, hEmb, hStk, hRow, hEqCol⟩

/-! ### Pair B: `E4` (rank `2`) vs `F4` (rank `1`), identical `(goal, pointer, kind, level)` -/

def E4 : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([3, 4, 5], 1)]
def F4 : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 3, 4, 5], 1)]

theorem E4_in_ordZ_and_rank : OrdZ E4 ∧ HasRankRaw E4 2 := by
  have hw : Tool.wide 5 E4 = some (some ot_two) := rfl
  have ⟨hZ, hR⟩ := Tool.wide_yes hw
  refine ⟨hZ, ?_⟩
  have hv : ot_two.val = 2 := by
    simp [ot_two, ot_one, Ot.val, one_add_one_eq_two]
  simpa [hv] using hR.rank

theorem F4_in_ordZ_and_rank : OrdZ F4 ∧ HasRankRaw F4 1 := by
  have hw : Tool.wide 5 F4 = some (some ot_one) := rfl
  have ⟨hZ, hR⟩ := Tool.wide_yes hw
  refine ⟨hZ, ?_⟩
  have hv : ot_one.val = 1 := by
    simp [ot_one, Ot.val]
  simpa [hv] using hR.rank

/-- `E4` and `F4` have identical length, `goal`, `stackDep`, `kind`, `level`, and pointer at every row. -/
theorem E4_F4_same_local_shape :
    E4.length = 4 ∧ F4.length = 4 ∧
    (∀ i, i ≤ 4 → goal E4 i = goal F4 i) ∧
    (∀ i, i ≤ 4 → stackDep E4 i = stackDep F4 i) ∧
    (∀ i, i ≤ 4 → kind E4 i = kind F4 i) ∧
    (∀ i, i ≤ 4 → level E4 i = level F4 i) ∧
    (∀ i, i ≤ 4 → (rowAt E4 i).2 = (rowAt F4 i).2) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h : ∀ k ∈ List.range 5, goal E4 k = goal F4 k := by decide +kernel
    exact h i (List.mem_range.mpr (by omega))
  · intro i hi
    have h : ∀ k ∈ List.range 5, stackDep E4 k = stackDep F4 k := by decide +kernel
    exact h i (List.mem_range.mpr (by omega))
  · intro i hi
    have h : ∀ k ∈ List.range 5, kind E4 k = kind F4 k := by decide +kernel
    exact h i (List.mem_range.mpr (by omega))
  · intro i hi
    have h : ∀ k ∈ List.range 5, level E4 k = level F4 k := by decide +kernel
    exact h i (List.mem_range.mpr (by omega))
  · intro i hi
    have h : ∀ k ∈ List.range 5, (rowAt E4 k).2 = (rowAt F4 k).2 := by decide +kernel
    exact h i (List.mem_range.mpr (by omega))

/-- **Concrete failure on `E4` vs `F4`**: two-way `Embeds` and `StackGapRel`, forward `StackGapRowRel`,
while `rank E4 = 2 > 1 = rank F4`. -/
theorem ordZ_pairB_fails :
    OrdZ E4 ∧ OrdZ F4 ∧ OrdP E4 ∧ OrdP F4 ∧ Wide.OrdW E4 ∧ Wide.OrdW F4 ∧
    NoV E4 ∧ NoV F4 ∧
    HasRankRaw E4 2 ∧ HasRankRaw F4 1 ∧ (1 : O) < 2 ∧
    Embeds E4 F4 ∧ Embeds F4 E4 ∧
    StackGapRel E4 F4 ∧ StackGapRel F4 E4 ∧
    StackGapRowRel E4 F4 := by
  have hE := E4_in_ordZ_and_rank
  have hF := F4_in_ordZ_and_rank
  have hlt : (1 : O) < 2 := by norm_num
  have hNoVE : NoV E4 := by
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [E4, base] using hlen
    have hdec : ∀ k ∈ List.range 5, 3 ≤ k → kind E4 k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi
  have hNoVF : NoV F4 := by
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [F4, base] using hlen
    have hdec : ∀ k ∈ List.range 5, 3 ≤ k → kind F4 k ≠ 2 := by decide +kernel
    exact hdec i (List.mem_range.mpr (by omega)) hi
  have hEmbEF : Embeds E4 F4 := by
    refine ⟨id, rfl, fun _ _ _ hij _ => hij, fun _ _ h => h, ?_⟩
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [E4, base] using hlen
    refine ⟨Or.inr ⟨E4_F4_same_local_shape.2.2.2.2.1 i hlen',
      le_of_eq (E4_F4_same_local_shape.2.2.2.2.2.1 i hlen')⟩,
      1, le_rfl, (E4_F4_same_local_shape.2.2.1 i hlen').symm, fun j hj1 hj2 => by omega⟩
  have hEmbFE : Embeds F4 E4 := by
    refine ⟨id, rfl, fun _ _ _ hij _ => hij, fun _ _ h => h, ?_⟩
    intro i hi hlen
    have hlen' : i ≤ 4 := by simpa [F4, base] using hlen
    refine ⟨Or.inr ⟨(E4_F4_same_local_shape.2.2.2.2.1 i hlen').symm,
      le_of_eq (E4_F4_same_local_shape.2.2.2.2.2.1 i hlen').symm⟩,
      1, le_rfl, E4_F4_same_local_shape.2.2.1 i hlen', fun j hj1 hj2 => by omega⟩
  have hRowEF : StackGapRowRel E4 F4 := by
    have h2 : 2 ≤ E4.length := by decide +kernel
    have h3 : 2 ≤ F4.length := by decide +kernel
    refine ⟨h2, h3, (exists_bmap_iff_fin _ _ _ _ _ _ _ _ _ h2).mpr ⟨id, by decide +kernel⟩⟩
  have hStkEF : StackGapRel E4 F4 := by
    obtain ⟨h2, h3, f, hf⟩ := hRowEF
    exact ⟨h2, h3, f, ⟨hf.toUMap, fun _ _ _ => trivial, hf.mt⟩⟩
  have hStkFE : StackGapRel F4 E4 := by
    have h2 : 2 ≤ F4.length := by decide +kernel
    have h3 : 2 ≤ E4.length := by decide +kernel
    refine ⟨h2, h3, (exists_bmap_iff_fin _ _ _ _ _ _ _ _ _ h2).mpr ⟨id, by decide +kernel⟩⟩
  exact ⟨hE.1, hF.1, ordZ_to_ordP hE.1, ordZ_to_ordP hF.1,
    ordZ_to_ordW hE.1, ordZ_to_ordW hF.1, hNoVE, hNoVF,
    hE.2, hF.2, hlt, hEmbEF, hEmbFE, hStkEF, hStkFE, hRowEF⟩

/-- **Universal failure on `OrdZ`, `OrdP`, `OrdW`**: ANY `gap_rows` relation `(e, l, d, D)` whose
tree depths agree on `E4` and `F4`, whose edge labels satisfy `l E4 i ≤ l F4 i` (`i = 3, 4`), and
whose row marks satisfy `D (d E4 i) (d F4 i)` (`i = 2, 3, 4`) holds from `E4` to `F4` (via `f = id`),
and therefore fails rank monotonicity on `OrdZ`, `OrdP`, and `OrdW`. -/
theorem ordZ_pairB_universal_fails {Λ β : Type} [Preorder Λ]
    (e : Pat → ℕ → ℕ) (l : Pat → ℕ → Λ) (d : Pat → ℕ → β) (D : β → β → Prop)
    (he : ∀ i, 2 ≤ i → i ≤ 4 → e E4 i = e F4 i)
    (hl : ∀ i, 3 ≤ i → i ≤ 4 → l E4 i ≤ l F4 i)
    (hd : ∀ i, 2 ≤ i → i ≤ 4 → D (d E4 i) (d F4 i)) :
    GapRel e l d D E4 F4 ∧ OrdZ E4 ∧ OrdZ F4 ∧
    HasRankRaw E4 2 ∧ HasRankRaw F4 1 ∧ (1 : O) < 2 := by
  have hlenE : E4.length = 4 := rfl
  have hUp : ∀ x y, 2 ≤ x → y ≤ 4 → (Nest.Up (e E4) x y ↔ Nest.Up (e F4) x y) := by
    intro x y hx hy
    constructor <;> rintro ⟨hxy, h⟩ <;> refine ⟨hxy, fun r hr1 hr2 => ?_⟩
    · rw [← he x hx (by omega), ← he r (by omega) (by omega)]; exact h r hr1 hr2
    · rw [he x hx (by omega), he r (by omega) (by omega)]; exact h r hr1 hr2
  have hUpE : ∀ x y, 2 ≤ x → y ≤ 4 → (WqoGord.UpE (e E4) x y ↔ WqoGord.UpE (e F4) x y) := by
    intro x y hx hy
    unfold WqoGord.UpE
    rw [hUp x y hx hy]
  refine ⟨⟨by decide +kernel, by decide +kernel, id, ⟨⟨rfl, fun _ _ _ hij _ => hij,
    fun _ _ hi => hi, fun i hi1 hi2 => hl i hi1 (hlenE ▸ hi2), ?_, ?_⟩,
    fun i hi1 hi2 => hd i hi1 (hlenE ▸ hi2), ?_⟩⟩,
    E4_in_ordZ_and_rank.1, F4_in_ordZ_and_rank.1,
    E4_in_ordZ_and_rank.2, F4_in_ordZ_and_rank.2, by norm_num⟩
  · intro z i hz hi hp
    exact (hUp z i hz (hlenE ▸ hi)).mp ⟨hp.1, hp.2.2⟩
  · intro z i hz hi hp r hr hu
    exfalso
    have hi4' : i ≤ 4 := hlenE ▸ hi
    have hp' := (hUp z i hz hi4').mp ⟨hp.1, hp.2.2⟩
    have hzr : z < r := hr
    have hri : r < i := hu.1
    have hz2 : z = 2 := by omega
    have hr3 : r = 3 := by omega
    have hi4 : i = 4 := by omega
    subst hz2; subst hr3; subst hi4
    have h23 : e F4 2 < e F4 3 := hp'.2 3 (by omega) (by omega)
    have h34 : e F4 3 < e F4 4 := hu.2 4 (by omega) le_rfl
    have he2 : e E4 2 = e F4 2 := he 2 le_rfl (by omega)
    have he4 : e E4 4 = e F4 4 := he 4 (by omega) le_rfl
    have := hp.2.1
    omega
  · intro i j x hi hin hj hjn hx hxi hxj
    exact ⟨x, hx, (hUpE x i hx (hlenE ▸ hin)).mpr hxi,
      (hUpE x j hx (hlenE ▸ hjn)).mpr hxj, Or.inl rfl⟩

end LogicUnity.CrossRepo.GeminiCrossRootRowOrder

#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.gapRel_wqo_valid
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.gapRel_decidable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackDep_gr
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRel_wqo
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_wqo
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRel_decidable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_decidable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.goal_not_preorder_on_treeBase
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.treeBase_stackGap_not_rank_monotone
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairA_fails
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairB_fails
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairB_universal_fails
