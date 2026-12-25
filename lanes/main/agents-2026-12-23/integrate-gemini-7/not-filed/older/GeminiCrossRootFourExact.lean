import LogicUnity.CrossRepo.RoadCrossRootMainOpen

/-!
# CROSS-ROOT: `FourExact`, `JointEps0`, `LeastEps0`, and the 14 remaining 4-row tapes

This file resolves the 6 tapes of `Count.long4` unconditionally, establishes the `Good5`
structural invariant covering all 8 tapes of `Count.open4` (after at most 2 unary steps),
and deduces:

1. **Unconditional (`Count.long4`)**: every tape in `Count.long4` is in `OrdZ` (hence
   `Wide.OrdA`), with exact ranks `0` for `long4[0..4]` and `1` for `long4[5]`.
2. **Unconditional (`JointEps0` and `Wide.OrdA`)**: `Open.JointEps0` (`Least OrdZ ε₀ 5`)
   and `Open.Least Wide.OrdA ε₀ 5` hold unconditionally.
3. **Unconditional (`LeastEps0` reduction)**: `Open.LeastEps0 ↔ ∀ P ∈ Count.out4, ¬ HasRankRaw P ε₀`.
   Every ranked valid tape with at most 4 rows outside `Count.out4` has rank `< ε₀`
   (in fact `≤ ω^ω`, and `< ω` outside `Count.leaf4`).
4. **Unconditional (`FourExact` reduction)**:
   - `Open.FourExact ↔ ∀ P ∈ Count.open4, Wide.OrdA P` (cutting the 14 open tapes to 8),
   - `Open.FourExact ↔ ∀ P ∈ open4Reps, Wide.OrdA P` (further cutting to 5 representatives),
   - `Open.FourExact ↔ ∀ P ∈ Count.open4, Ranked P`,
   - `Open.AllRanked → Open.FourExact`,
   - `SubtleOmega.NormalMeasure Ω → Open.FourExact`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootFourExact

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. The `Good5` structural invariant -/

/-- A tape satisfies `Good5` if every row has length at most 5, every length-5 row `j`
ends with `[j-2, j-1, j, j+1]`, and neither `j` nor `j-1` appears in any later row `k > j`. -/
def Good5 (P : Pat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ P.length → (Plain.row P j).1.length ≤ 5) ∧
  (∀ j, 1 ≤ j → j ≤ P.length → (Plain.row P j).1.length = 5 →
    (Plain.row P j).1.drop 1 = [j - 2, j - 1, j, j + 1]) ∧
  (∀ j, 1 ≤ j → j ≤ P.length → (Plain.row P j).1.length = 5 →
    ∀ k, j < k → k ≤ P.length →
      j ∉ (Plain.row P k).1 ∧ j - 1 ∉ (Plain.row P k).1)

/-- Decidable checker for `Good5` on concrete tapes. -/
def good5B (P : Pat) : Bool :=
  (List.range' 1 P.length).all fun j =>
    let t := (Plain.row P j).1
    decide (t.length ≤ 5) &&
    (if t.length = 5 then
      decide (t.drop 1 = [j - 2, j - 1, j, j + 1]) &&
      (List.range' (j + 1) (P.length - j)).all fun k =>
        let tk := (Plain.row P k).1
        decide (j ∉ tk ∧ j - 1 ∉ tk)
    else true)

theorem good5_of_good5B {P : Pat} (h : good5B P = true) : Good5 P := by
  have hall := List.all_eq_true.mp h
  refine ⟨?_, ?_, ?_⟩
  · intro j h1 h2
    have hj := hall j (List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.1
  · intro j h1 h2 h5
    have hj := hall j (List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, h5, ↓reduceIte] at hj
    exact hj.2.1
  · intro j h1 h2 h5 k hjk hk
    have hj := hall j (List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, h5, ↓reduceIte] at hj
    have hk' := List.all_eq_true.mp hj.2.2 k (List.mem_range'.mpr ⟨k - (j + 1), by omega, by omega⟩)
    simpa [decide_eq_true_eq] using hk'

theorem good5_dropLast {P : Pat} (g : Good5 P) : Good5 P.dropLast := by
  have row_dl : ∀ j, 1 ≤ j → j ≤ P.dropLast.length → Plain.row P.dropLast j = Plain.row P j := by
    intro j h1 h2
    have hlen : P.dropLast.length = P.length - 1 := List.length_dropLast
    rw [Plain.row, Plain.row, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]
  have hlen : P.dropLast.length ≤ P.length := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro j h1 h2
    rw [row_dl j h1 h2]
    exact g.1 j h1 (h2.trans hlen)
  · intro j h1 h2 h5
    rw [row_dl j h1 h2] at h5 ⊢
    exact g.2.1 j h1 (h2.trans hlen) h5
  · intro j h1 h2 h5 k hjk hk
    rw [row_dl j h1 h2] at h5
    rw [row_dl k (by omega) hk]
    exact g.2.2 j h1 (h2.trans hlen) h5 k hjk (hk.trans hlen)

private theorem pairwise_lt_getElem_lt {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) : l[i] < l[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private theorem pairwise_lt_getElem_le {l : List ℕ} (hp : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem_lt hp hi hj hlt).le

private theorem headD_le_of_mem {l : List ℕ} (hp : l.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ l) :
    l.headD 0 ≤ x := by
  cases l with
  | nil => cases hx
  | cons a as =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hp).1 x hmem).le

private theorem idxOf_lt_of_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·))
    {x : ℕ} (hx : x ∈ l) {k : ℕ} (hk : k < l.length) (hlt : x < l[k]) :
    l.idxOf x < k := by
  have hi : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hget : l[l.idxOf x] = x := List.getElem_idxOf hi
  by_contra hge
  have hle : k ≤ l.idxOf x := Nat.le_of_not_lt hge
  have := pairwise_lt_getElem_le hp hk hi hle
  omega

private theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp [hx, hxs] at h
        subst h
        simp [mapM_option_length hxs]

private theorem mapM_option_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
      (i : ℕ) (hi : i < xs.length), f xs[i] = some (ys[i]'(by rw [mapM_option_length h]; exact hi))
  | [], _, _, i, hi => by simp at hi
  | x :: xs, ys, h, i, hi => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp [hx, hxs] at h
        subst h
        cases i with
        | zero => simpa using hx
        | succ i =>
          simpa using mapM_option_getElem hxs i (by simpa using hi)

private theorem mapM_option_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < xs.length := by rw [← mapM_option_length h]; exact hi
  exact ⟨xs[i], List.getElem_mem hi', mapM_option_getElem h i hi'⟩

/-- `Good5` is preserved under `Plain.copy` on any valid tape. -/
theorem good5_copy {P Q : Pat} (v : Valid P) (g : Good5 P) (hcopy : Plain.copy P = some Q) :
    Good5 Q := by
  have hlen2 : 2 ≤ P.length := v.base_len
  obtain ⟨Rlast, _⟩ := Plain.last_row v
  have hcopy' : Plain.copy P = some Q := hcopy
  unfold Plain.copy at hcopy'
  set n := P.length
  set rlast := Plain.row P n
  set t := rlast.1
  set l := rlast.2
  set a := Plain.fromEnd t (l + 2)
  set b := Plain.fromEnd t (l + 1)
  have hfit : l + 2 ≤ t.length := Rlast.step_fits
  have hpos_l : 1 ≤ l := Rlast.step_pos
  have hown : Plain.fromEnd t 2 = n := Rlast.own
  have hinc : t.Pairwise (· < ·) := Rlast.increasing
  have ha_idx : t.length - (l + 2) < t.length := by omega
  have hb_idx : t.length - (l + 1) < t.length := by omega
  have hown_idx : t.length - 2 < t.length := by omega
  have ha_get : t[t.length - (l + 2)] = a := by
    change t[t.length - (l + 2)] = t.getD (t.length - (l + 2)) 0
    rw [List.getD_eq_getElem _ _ ha_idx]
  have hb_get : t[t.length - (l + 1)] = b := by
    change t[t.length - (l + 1)] = t.getD (t.length - (l + 1)) 0
    rw [List.getD_eq_getElem _ _ hb_idx]
  have hown_get : t[t.length - 2] = n := by
    rw [← hown]
    change t[t.length - 2] = t.getD (t.length - 2) 0
    rw [List.getD_eq_getElem _ _ hown_idx]
  have ha_mem : a ∈ t := ha_get ▸ List.getElem_mem ha_idx
  have ha_lt_b : a < b := by
    rw [← ha_get, ← hb_get]
    exact pairwise_lt_getElem_lt hinc ha_idx hb_idx (by omega)
  have hb_le_n : b ≤ n := by
    rw [← hb_get, ← hown_get]
    exact pairwise_lt_getElem_le hinc hb_idx hown_idx (by omega)
  change (if a = 0 then none else
    (((List.range' a (b - a)).map (Plain.row P)).mapM (Plain.copyRow t l a)).map
      fun C => P.dropLast ++ C) = some Q at hcopy'
  have ha_ne0 : a ≠ 0 := by
    intro h0; simp [h0] at hcopy'
  rw [if_neg ha_ne0] at hcopy'
  obtain ⟨C, hC, hQ⟩ := Option.map_eq_some_iff.mp hcopy'
  subst hQ
  have hClen : C.length = b - a := by
    have := mapM_option_length hC
    simpa using this
  have hQlen : (P.dropLast ++ C).length = n - 1 + (b - a) := by
    simp [hClen, n]
  have hrow_old : ∀ j, 1 ≤ j → j < n → Plain.row (P.dropLast ++ C) j = Plain.row P j := by
    intro j h1 hlt
    rw [Plain.row, Plain.row, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_dropLast,
      List.getD_eq_getElem _ _ (by omega)]
  have hrow_new : ∀ j', n ≤ j' → j' ≤ (P.dropLast ++ C).length →
      ∃ j, a ≤ j ∧ j < b ∧ j' = j + (n - a) ∧
        Plain.copyRow t l a (Plain.row P j) = some (Plain.row (P.dropLast ++ C) j') := by
    intro j' hn hle
    have hidx : j' - n < b - a := by omega
    have hidxC : j' - n < C.length := by omega
    have hsrc := mapM_option_getElem hC (j' - n) (by simp; omega)
    simp only [List.getElem_map, List.getElem_range'] at hsrc
    have hR : Plain.row (P.dropLast ++ C) j' = C[j' - n]'hidxC := by
      rw [Plain.row, List.getD_eq_getElem _ _ (by omega),
        List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    refine ⟨a + (j' - n), by omega, by omega, by omega, ?_⟩
    rw [hR]
    simpa using hsrc
  have hcopyRow_len : ∀ r r', Plain.copyRow t l a r = some r' → r'.1.length = r.1.length := by
    intro r r' hr
    obtain ⟨s, hs, hrr⟩ := Option.map_eq_some_iff.mp hr
    subst hrr
    exact mapM_option_length hs
  -- Helper: rename on x < a lands strictly below n, and if x ∈ t then rename x ∈ t
  have hrename_lt : ∀ {x y : ℕ}, Plain.rename t l a x = some y →
      (a ≤ x ∧ y = x + (n - a)) ∨
      (x < a ∧ x < t.headD 0 ∧ y = x) ∨
      (x < a ∧ x ∈ t ∧ y ∈ t ∧ y < n) := by
    intro x y hr
    unfold Plain.rename at hr
    by_cases hax : x ≥ a
    · simp only [hax, ↓reduceIte, Option.some.injEq] at hr
      exact .inl ⟨hax, by rw [← hr, hown]⟩
    · simp only [hax, ↓reduceIte] at hr
      by_cases hhd : x < t.headD 0
      · simp only [hhd, ↓reduceIte, Option.some.injEq] at hr
        exact .inr (.inl ⟨by omega, hhd, hr.symm⟩)
      · simp only [hhd, ↓reduceIte] at hr
        by_cases hmem : x ∈ t
        · simp only [hmem, ↓reduceIte, Option.some.injEq] at hr
          have hix : t.idxOf x < t.length - (l + 2) :=
            idxOf_lt_of_lt_getElem hinc hmem ha_idx (by rw [ha_get]; omega)
          have hixl : t.idxOf x + l < t.length - 2 := by omega
          have hget : t.getD (t.idxOf x + l) 0 = t[t.idxOf x + l]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          rw [hget] at hr
          refine .inr (.inr ⟨by omega, hmem, hr ▸ List.getElem_mem (by omega), ?_⟩)
          rw [← hr, ← hown_get]
          exact pairwise_lt_getElem_lt hinc (by omega) hown_idx hixl
        · simp [hmem] at hr
  -- Condition 1: length ≤ 5
  have hc1 : ∀ j', 1 ≤ j' → j' ≤ (P.dropLast ++ C).length →
      (Plain.row (P.dropLast ++ C) j').1.length ≤ 5 := by
    intro j' h1 hle
    by_cases hlt : j' < n
    · rw [hrow_old j' h1 hlt]
      exact g.1 j' h1 (by omega)
    · obtain ⟨j, haj, hjb, _, hcr⟩ := hrow_new j' (by omega) hle
      rw [hcopyRow_len _ _ hcr]
      exact g.1 j (by omega) (by omega)
  -- Condition 2: length = 5 → drop 1 = [j'-2, j'-1, j', j'+1]
  have hc2 : ∀ j', 1 ≤ j' → j' ≤ (P.dropLast ++ C).length →
      (Plain.row (P.dropLast ++ C) j').1.length = 5 →
      (Plain.row (P.dropLast ++ C) j').1.drop 1 = [j' - 2, j' - 1, j', j' + 1] := by
    intro j' h1 hle h5
    by_cases hlt : j' < n
    · rw [hrow_old j' h1 hlt] at h5 ⊢
      exact g.2.1 j' h1 (by omega) h5
    · obtain ⟨j, haj, hjb, hj'eq, hcr⟩ := hrow_new j' (by omega) hle
      have hj5 : (Plain.row P j).1.length = 5 := by rw [← hcopyRow_len _ _ hcr]; exact h5
      have hjlt : j < n := by omega
      have hnot := g.2.2 j (by omega) (by omega) hj5 n hjlt le_rfl
      have hane_j : a ≠ j := fun h => hnot.1 (h ▸ ha_mem)
      have hane_jm1 : a ≠ j - 1 := fun h => hnot.2 (h ▸ ha_mem)
      have hj2 : a + 2 ≤ j := by omega
      have hdropP := g.2.1 j (by omega) (by omega) hj5
      obtain ⟨s, hs, hrr⟩ := Option.map_eq_some_iff.mp hcr
      have hs_eq : (Plain.row (P.dropLast ++ C) j').1 = s := by
        have := congrArg Prod.fst hrr; exact this.symm
      rw [hs_eq]
      -- Show each of the 4 entries s[1..4] equals j'-2, j'-1, j', j'+1
      have hslen : s.length = 5 := by rw [← hs_eq]; exact h5
      have hgetP : ∀ (idx : ℕ) (hidx : idx < 4),
          (Plain.row P j).1[idx + 1]'(by omega) = [j - 2, j - 1, j, j + 1][idx]'(by simp; omega) := by
        intro idx hidx
        have := congrArg (fun u => u[idx]?) hdropP
        simp only [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 1 + idx < (Plain.row P j).1.length),
          List.getElem?_eq_getElem (by simpa using hidx : idx < [j - 2, j - 1, j, j + 1].length),
          Option.some.injEq] at this
        simpa [Nat.add_comm] using this
      have hgetS : ∀ (idx : ℕ) (hidx : idx < 4),
          s[idx + 1]'(by omega) = [j - 2, j - 1, j, j + 1][idx]'(by simp; omega) + (n - a) := by
        intro idx hidx
        have hstep := mapM_option_getElem hs (idx + 1) (by omega)
        rw [hgetP idx hidx] at hstep
        have hge : [j - 2, j - 1, j, j + 1][idx]'(by simp; omega) ≥ a := by
          rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
            simp <;> omega
        unfold Plain.rename at hstep
        simp only [hge, ↓reduceIte, hown, Option.some.injEq] at hstep
        exact hstep.symm
      refine List.ext_getElem (by simp [hslen]) fun idx h1' h2' => ?_
      rw [List.getElem_drop]
      have hidx4 : idx < 4 := by simpa using h2'
      have h1idx : s[1 + idx]'(by omega) = s[idx + 1]'(by omega) := by congr 1; omega
      rw [h1idx, hgetS idx hidx4]
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        simp [hj'eq] <;> omega
  -- Condition 3: for len-5 row j' and k' > j', j' ∉ row k' and j'-1 ∉ row k'
  have hc3 : ∀ j', 1 ≤ j' → j' ≤ (P.dropLast ++ C).length →
      (Plain.row (P.dropLast ++ C) j').1.length = 5 →
      ∀ k', j' < k' → k' ≤ (P.dropLast ++ C).length →
        j' ∉ (Plain.row (P.dropLast ++ C) k').1 ∧ j' - 1 ∉ (Plain.row (P.dropLast ++ C) k').1 := by
    intro j' h1 hle h5 k' hjk hk
    by_cases hkn : k' < n
    · -- Case A: j' < k' < n
      rw [hrow_old j' h1 (by omega)] at h5
      rw [hrow_old k' (by omega) hkn]
      exact g.2.2 j' h1 (by omega) h5 k' hjk (by omega)
    · obtain ⟨k, hak, hkb, hk'eq, hcrk⟩ := hrow_new k' (by omega) hk
      obtain ⟨sk, hsk, hrrk⟩ := Option.map_eq_some_iff.mp hcrk
      have hsk_eq : (Plain.row (P.dropLast ++ C) k').1 = sk := (congrArg Prod.fst hrrk).symm
      rw [hsk_eq]
      by_cases hjn : j' < n
      · -- Case B: j' < n ≤ k'
        rw [hrow_old j' h1 hjn] at h5
        have hnot_t := g.2.2 j' h1 (by omega) h5 n hjn le_rfl
        have havoid : ∀ y ∈ sk, y ≠ j' ∧ y ≠ j' - 1 := by
          intro y hy
          obtain ⟨x, hx, hren⟩ := mapM_option_mem hsk hy
          rcases hrename_lt hren with ⟨hax, rfl⟩ | ⟨hxa, hxhd, rfl⟩ | ⟨_, _, hyt, _⟩
          · constructor <;> omega
          · by_cases hkj : j' < k
            · have hnotk := g.2.2 j' h1 (by omega) h5 k hkj (by omega)
              exact ⟨fun h => hnotk.1 (h ▸ hx), fun h => hnotk.2 (h ▸ hx)⟩
            · have hhd_le_a : t.headD 0 ≤ a := headD_le_of_mem hinc ha_mem
              have hane_j' : a ≠ j' := fun h => hnot_t.1 (h ▸ ha_mem)
              constructor <;> omega
          · exact ⟨fun h => hnot_t.1 (h ▸ hyt), fun h => hnot_t.2 (h ▸ hyt)⟩
        exact ⟨fun h => (havoid j' h).1 rfl, fun h => (havoid (j' - 1) h).2 rfl⟩
      · -- Case C: n ≤ j' < k'
        obtain ⟨j, haj, hjb, hj'eq, hcrj⟩ := hrow_new j' (by omega) hle
        have hj5 : (Plain.row P j).1.length = 5 := by rw [← hcopyRow_len _ _ hcrj]; exact h5
        have hjlt : j < n := by omega
        have hnot_t := g.2.2 j (by omega) (by omega) hj5 n hjlt le_rfl
        have hane_j : a ≠ j := fun h => hnot_t.1 (h ▸ ha_mem)
        have hane_jm1 : a ≠ j - 1 := fun h => hnot_t.2 (h ▸ ha_mem)
        have hj2 : a + 2 ≤ j := by omega
        have hjkP : j < k := by omega
        have hnotk := g.2.2 j (by omega) (by omega) hj5 k hjkP (by omega)
        have hhd_le_n : t.headD 0 ≤ n :=
          (headD_le_of_mem hinc ha_mem).trans (by omega)
        have havoid : ∀ y ∈ sk, y ≠ j' ∧ y ≠ j' - 1 := by
          intro y hy
          obtain ⟨x, hx, hren⟩ := mapM_option_mem hsk hy
          rcases hrename_lt hren with ⟨hax, rfl⟩ | ⟨hxa, hxhd, rfl⟩ | ⟨_, _, _, hyn⟩
          · refine ⟨fun h => hnotk.1 ?_, fun h => hnotk.2 ?_⟩
            · have : x = j := by omega
              exact this ▸ hx
            · have : x = j - 1 := by omega
              exact this ▸ hx
          · constructor <;> omega
          · constructor <;> omega
        exact ⟨fun h => (havoid j' h).1 rfl, fun h => (havoid (j' - 1) h).2 rfl⟩
  exact ⟨hc1, hc2, hc3⟩

theorem met_eq_nil_of_succ (P : Pat) (p : ℕ) : Plain.met P p (p + 1) = [] := by
  unfold Plain.met
  dsimp only
  split_ifs with h
  · omega
  · rfl

/-- On any `Good5` tape where every length-5 row has step 2, `Plain.completeAll` is the identity. -/
theorem completeAll_eq_self_of_good5 {P : Pat} (g : Good5 P)
    (hstep5 : ∀ j, 1 ≤ j → j ≤ P.length → (Plain.row P j).1.length = 5 → (Plain.row P j).2 = 2) :
    Plain.completeAll P = P := by
  have hcomp : ∀ j, 1 ≤ j → j ≤ P.length →
      (Plain.row P j).1.length % 2 = 1 → (Plain.row P j).1.length > 3 →
      Plain.complete P j = P := by
    intro j h1 h2 hodd hgt3
    have hle5 := g.1 j h1 h2
    have h5 : (Plain.row P j).1.length = 5 := by omega
    have hl2 : (Plain.row P j).2 = 2 := hstep5 j h1 h2 h5
    have hdrop := g.2.1 j h1 h2 h5
    have ht1 : (Plain.row P j).1.getD 1 0 = j - 2 := by
      have := congrArg (fun u => u[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero,
        List.getElem?_eq_getElem (by omega : 1 < (Plain.row P j).1.length),
        List.getElem?_cons_zero, Option.some.injEq] at this
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact this
    have ht2 : (Plain.row P j).1.getD 2 0 = j - 1 := by
      have := congrArg (fun u => u[1]?) hdrop
      simp only [List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : 2 < (Plain.row P j).1.length),
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact this
    have hmet : Plain.met P ((Plain.row P j).1.getD 1 0) ((Plain.row P j).1.getD 2 0) = [] := by
      rw [ht1, ht2]
      by_cases hj : 2 ≤ j
      · rw [show j - 1 = (j - 2) + 1 by omega]
        exact met_eq_nil_of_succ P (j - 2)
      · have : j = 1 := by omega
        subst this
        unfold Plain.met
        simp
    unfold Plain.complete
    dsimp only
    rw [hl2]
    change (if Plain.met P ((Plain.row P j).1.getD 1 0) ((Plain.row P j).1.getD 2 0) = [] then P else _) = P
    rw [if_pos hmet]
  unfold Plain.completeAll
  have hfold : ∀ (L : List ℕ),
      (∀ j ∈ L, 1 ≤ j ∧ j ≤ P.length ∧ (Plain.row P j).1.length % 2 = 1 ∧ (Plain.row P j).1.length > 3) →
      L.foldl Plain.complete P = P := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j js ih =>
      intro hL
      have hj := hL j (by simp)
      simp only [List.foldl_cons, hcomp j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2]
      exact ih fun k hk => hL k (by simp [hk])
  refine hfold _ fun j hj => ?_
  simp only [List.mem_filter, List.mem_reverse, List.mem_range', decide_eq_true_eq] at hj
  obtain ⟨⟨m, hm, rfl⟩, hodd, hgt⟩ := hj
  exact ⟨by omega, by omega, hodd, hgt⟩

theorem good5_copy_step5 {P Q : Pat} (v : Valid P) (hcopy : Plain.copy P = some Q) :
    ∀ j, 1 ≤ j → j ≤ Q.length → (Plain.row Q j).1.length = 5 → (Plain.row Q j).2 = 2 := by
  have hP5 : ∀ i, 1 ≤ i → i ≤ P.length → (Plain.row P i).1.length = 5 → (Plain.row P i).2 = 2 := by
    intro i h1 h2 h5
    have hv := (Plain.valid_iff.mpr v).step i h1 h2
    rw [h5] at hv
    rcases hv with ⟨l, h1', h2'⟩ | h | ⟨l, h1', _, _⟩ <;> omega
  unfold Plain.copy at hcopy
  set n := P.length
  set rlast := Plain.row P n
  set t := rlast.1
  set l := rlast.2
  set a := Plain.fromEnd t (l + 2)
  set b := Plain.fromEnd t (l + 1)
  change (if a = 0 then none else
    (((List.range' a (b - a)).map (Plain.row P)).mapM (Plain.copyRow t l a)).map
      fun C => P.dropLast ++ C) = some Q at hcopy
  by_cases ha0 : a = 0
  · rw [if_pos ha0] at hcopy; cases hcopy
  · rw [if_neg ha0] at hcopy
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hcopy
    intro j h1 h2 h5
    by_cases hlt : j < n
    · have heq : Plain.row (P.dropLast ++ C) j = Plain.row P j := by
        rw [Plain.row, Plain.row, List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by simp [n]; omega), List.getElem_dropLast,
          List.getD_eq_getElem _ _ (by omega)]
      rw [heq] at h5 ⊢
      exact hP5 j h1 (by omega) h5
    · have hClen : C.length = b - a := by simpa using mapM_option_length hC
      have hlenQ : (P.dropLast ++ C).length = n - 1 + (b - a) := by simp [hClen, n]
      have hsrc := mapM_option_getElem hC (j - n) (by simp; omega)
      simp only [List.getElem_map, List.getElem_range'] at hsrc
      have hrowj : Plain.row (P.dropLast ++ C) j = C[j - n]'(by omega) := by
        rw [Plain.row, List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_right (by simp [n]; omega)]
        have heq : j - 1 - P.dropLast.length = j - n := by simp [n]; omega
        simp [heq]
      rw [hrowj] at h5 ⊢
      obtain ⟨s, hs, hcr⟩ := Option.map_eq_some_iff.mp hsrc
      have hs1 : (C[j - n]'(by omega)).1 = s := (congrArg Prod.fst hcr).symm
      have hs2 : (C[j - n]'(by omega)).2 = (Plain.row P (a + (j - n))).2 := (congrArg Prod.snd hcr).symm
      rw [hs2]
      have hlenP : (Plain.row P (a + (j - n))).1.length = 5 := by
        rw [← mapM_option_length hs, ← hs1]; exact h5
      obtain ⟨Rlast, _⟩ := Plain.last_row v
      have hfit := Rlast.step_fits
      have hpos := Rlast.step_pos
      have hown : Plain.fromEnd t 2 = n := Rlast.own
      have hb_le_n : b ≤ n := by
        have hb_idx : t.length - (l + 1) < t.length := by omega
        have hown_idx : t.length - 2 < t.length := by omega
        have hb_get : t[t.length - (l + 1)] = b := by
          change t[t.length - (l + 1)] = t.getD (t.length - (l + 1)) 0
          rw [List.getD_eq_getElem _ _ hb_idx]
        have hown_get : t[t.length - 2] = n := by
          rw [← hown]
          change t[t.length - 2] = t.getD (t.length - 2) 0
          rw [List.getD_eq_getElem _ _ hown_idx]
        rw [← hb_get, ← hown_get]
        exact pairwise_lt_getElem_le Rlast.increasing hb_idx hown_idx (by omega)
      exact hP5 (a + (j - n)) (by omega) (by omega) hlenP

theorem good5_ne_limit {P : Pat} (v : Valid P) (g : Good5 P) : Raw.case P ≠ .limit := by
  intro hc
  have hrule : Plain.rule P = 4 := (Plain.rule_eq v).trans (by rw [hc]; rfl)
  have h6 : (Plain.row P P.length).1.length = 6 := Plain.rule4_length hrule
  have hle5 := g.1 P.length (by have := v.base_len; omega) le_rfl
  omega

/-- **Main structural theorem for `Good5`**: every ranked valid `Good5` tape belongs to `OrdZ`
(hence `Wide.OrdA`) and has finite rank (`< ω`). -/
theorem good5_of_hasRankRaw {P : Pat} {x : O} (v : Valid P) (g : Good5 P)
    (r : HasRankRaw P x) : OrdZ P ∧ ∃ n : ℕ, x = (n : O) := by
  induction r with
  | @zero P c =>
    have hlen : P.length = 2 := by
      have hr : Plain.rule P = 1 := (Plain.rule_eq v).trans (by rw [c]; rfl)
      unfold Plain.rule at hr
      split_ifs at hr with h2 <;> simp_all
    have hP : P = base := (v.starts.eq_of_length (by rw [hlen]; rfl)).symm
    subst hP
    exact ⟨Count.base_in, 0, rfl⟩
  | @del P x c _ ih =>
    have hpos := case_nonzero_size v (by simp [c])
    have ⟨hz, n, hn⟩ := ih (v.dropLast hpos) (good5_dropLast g)
    exact ⟨.back hz v (.inl ⟨c, rfl⟩), n, hn⟩
  | @succ P x c _ ih =>
    have hpos := case_nonzero_size v (by simp [c])
    have ⟨hz, n, hn⟩ := ih (v.dropLast hpos) (good5_dropLast g)
    exact ⟨.back hz v (.inr (.inr ⟨c, rfl⟩)), n + 1, by rw [hn]; simp⟩
  | @lim P f q c _ _ _ =>
    exact absurd c (good5_ne_limit v g)
  | @trans P Q x c hM _ ih =>
    have hpos := case_nonzero_size v (by simp [c])
    have hcomp := Plain.completeAll_eq v hpos
    rw [hM] at hcomp
    obtain ⟨Q₀, hcopy, hQeq⟩ := Option.map_eq_some_iff.mp hcomp
    have gQ₀ : Good5 Q₀ := good5_copy v g hcopy
    have hstep5 := good5_copy_step5 v hcopy
    have hQ : Q₀ = Q := by rw [← completeAll_eq_self_of_good5 gQ₀ hstep5]; exact hQeq
    subst hQ
    have ⟨hz, n, hn⟩ := ih (M_valid v hM) gQ₀
    exact ⟨.back hz v (.inr (.inl ⟨c, hM⟩)), n, hn⟩

theorem good5_iff_ranked {P : Pat} (v : Valid P) (g : Good5 P) : Ranked P ↔ OrdZ P :=
  ⟨fun ⟨_, r⟩ => (good5_of_hasRankRaw v g r).1,
   fun h => Open.ranked_ordA P (Wide.OrdC.toA h.toK.toC) v⟩

theorem good5_iff_ordA {P : Pat} (v : Valid P) (g : Good5 P) : Ranked P ↔ Wide.OrdA P :=
  ⟨fun h => Wide.OrdC.toA ((good5_iff_ranked v g).mp h).toK.toC,
   fun h => Open.ranked_ordA P h v⟩

theorem good5_rank_lt_omega {P : Pat} {x : O} (v : Valid P) (g : Good5 P)
    (r : HasRankRaw P x) : x < ω := by
  obtain ⟨_, n, rfl⟩ := good5_of_hasRankRaw v g r
  exact Ordinal.natCast_lt_omega0 n

/-! ## 2. Fast kernel evaluator on `Good5` tapes and resolution of `Count.long4` -/

/-- Single-pass split into `(dropLast, last)` for fast kernel reduction. -/
def splitLast : Pat → Option (Pat × (List ℕ × ℕ))
  | [] => none
  | [r] => some ([], r)
  | r :: rs => match splitLast rs with
    | none => none
    | some (init, last) => some (r :: init, last)

theorem splitLast_spec : ∀ {P : Pat} {init : Pat} {last : List ℕ × ℕ},
    splitLast P = some (init, last) → init = P.dropLast ∧ P.getLast? = some last
  | [], _, _, h => by simp [splitLast] at h
  | [r], init, last, h => by
    simp [splitLast] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | r :: r' :: rs, init, last, h => by
    unfold splitLast at h
    cases he : splitLast (r' :: rs) with
    | none => simp [he] at h
    | some p =>
      obtain ⟨init', last'⟩ := p
      simp [he] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := splitLast_spec he
      refine ⟨?_, ?_⟩
      · simp [ih.1]
      · simpa using ih.2

theorem splitLast_eq_some {P : Pat} (hne : P ≠ []) :
    ∃ init last, splitLast P = some (init, last) := by
  induction P with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
    cases rs with
    | nil => exact ⟨[], r, rfl⟩
    | cons r' rs' =>
      obtain ⟨init, last, h⟩ := ih (by simp)
      exact ⟨r :: init, last, by simp [splitLast, h]⟩

def renameF (t : List ℕ) (l a diff h0 : ℕ) (x : ℕ) : Option ℕ :=
  if Nat.ble a x then some (x + diff)
  else if Nat.blt x h0 then some x
  else
    let rec go : List ℕ → ℕ → Option ℕ
      | [], _ => none
      | y :: ys, i => if Nat.beq y x then some (t.getD (i + l) 0) else go ys (i + 1)
    go t 0

private theorem renameF_go_eq (t : List ℕ) (l x : ℕ) :
    ∀ (ys : List ℕ) (i : ℕ),
      renameF.go t l x ys i =
        if x ∈ ys then some (t.getD (i + ys.idxOf x + l) 0) else none
  | [], i => by simp [renameF.go]
  | y :: ys, i => by
    unfold renameF.go
    by_cases hyx : y = x
    · subst hyx
      simp [List.idxOf_cons_self]
    · have hbeq : Nat.beq y x = false := by
        cases h : Nat.beq y x
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hyx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Ne.symm hyx, false_or,
        List.idxOf_cons_ne _ hyx]
      rw [renameF_go_eq t l x ys (i + 1)]
      split_ifs
      · congr 2; omega
      · rfl

theorem renameF_eq (t : List ℕ) (l a x : ℕ) :
    renameF t l a (Plain.fromEnd t 2 - a) (t.headD 0) x = Plain.rename t l a x := by
  unfold renameF Plain.rename
  by_cases hax : a ≤ x
  · have hble : Nat.ble a x = true := Nat.ble_eq.mpr hax
    simp [hble, hax]
  · have hble : Nat.ble a x = false := by
      cases h : Nat.ble a x
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hax
    rw [if_neg (by simp [hble]), if_neg (by omega)]
    by_cases hlt : x < t.headD 0
    · have hblt : Nat.blt x (t.headD 0) = true := Nat.blt_eq.mpr hlt
      rw [if_pos (by simp [hblt]), if_pos hlt]
    · have hblt : Nat.blt x (t.headD 0) = false := by
        cases h : Nat.blt x (t.headD 0)
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      rw [if_neg (by simp [hblt]), if_neg hlt, renameF_go_eq]
      simp

def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x with
    | none => none
    | some y => match mapOpt f xs with
      | none => none
      | some ys => some (y :: ys)

theorem mapOpt_eq_mapM {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), mapOpt f xs = xs.mapM f
  | [] => rfl
  | x :: xs => by
    rw [mapOpt, List.mapM_cons, mapOpt_eq_mapM f xs]
    cases f x <;> cases xs.mapM f <;> rfl

def copyRowF (t : List ℕ) (l a diff h0 : ℕ) (r : List ℕ × ℕ) : Option (List ℕ × ℕ) :=
  match mapOpt (renameF t l a diff h0) r.1 with
  | none => none
  | some s => some (s, r.2)

theorem copyRowF_eq (t : List ℕ) (l a : ℕ) (r : List ℕ × ℕ) :
    copyRowF t l a (Plain.fromEnd t 2 - a) (t.headD 0) r = Plain.copyRow t l a r := by
  unfold copyRowF Plain.copyRow
  rw [mapOpt_eq_mapM]
  have hfn : renameF t l a (Plain.fromEnd t 2 - a) (t.headD 0) = Plain.rename t l a := by
    funext x; exact renameF_eq t l a x
  rw [hfn]
  cases r.1.mapM (Plain.rename t l a) <;> rfl

def isSuccRow (t : List ℕ) : Bool :=
  match t with
  | 0 :: 1 :: 2 :: _ :: _ :: [] => true
  | _ => false

theorem isSuccRow_iff (t : List ℕ) :
    isSuccRow t = true ↔ t.take 3 = [0, 1, 2] ∧ t.length = 5 := by
  cases t with
  | nil => simp [isSuccRow]
  | cons a t1 => cases t1 with
    | nil => simp [isSuccRow]
    | cons b t2 => cases t2 with
      | nil => simp [isSuccRow]
      | cons c t3 => cases t3 with
        | nil => simp [isSuccRow]
        | cons d t4 => cases t4 with
          | nil => simp [isSuccRow]
          | cons e t5 => cases t5 with
            | nil =>
              by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> by_cases hc : c = 2 <;>
                simp [isSuccRow, ha, hb, hc]
            | cons f t6 => simp [isSuccRow]

/-- Fast unary step on valid `Good5` tapes; returns `(nextTape, isRule3)`. -/
def stepF (P : Pat) : Option (Pat × Bool) :=
  match splitLast P with
  | none => none
  | some (init, (t, l)) =>
    if Nat.beq init.length 1 then none
    else
      let a := Plain.fromEnd t (l + 2)
      let b := Plain.fromEnd t (l + 1)
      if Nat.beq a 0 then some (init, false)
      else
        let diff := Plain.fromEnd t 2 - a
        let h0 := t.headD 0
        let slice := (P.drop (a - 1)).take (b - a)
        match mapOpt (copyRowF t l a diff h0) slice with
        | none => some (init, false)
        | some C =>
          if isSuccRow t then some (init, true)
          else some (init ++ C, false)

theorem stepF_sound {P Q : Pat} {b : Bool} (v : Valid P) (g : Good5 P)
    (hs : stepF P = some (Q, b)) :
    Calc.Unary P Q ∧ Valid Q ∧ Good5 Q ∧
      ∀ x : O, HasRankRaw Q x → HasRankRaw P (if b then x + 1 else x) := by
  have hne : P ≠ [] := by have := v.base_len; intro h; subst h; simp at this
  obtain ⟨init, ⟨t, l⟩, hsp⟩ := splitLast_eq_some hne
  obtain ⟨hinit, hlast⟩ := splitLast_spec hsp
  have hinit_len : init.length = P.length - 1 := by rw [hinit, List.length_dropLast]
  obtain ⟨Rlast, hlast'⟩ := Plain.last_row v
  have hrlast : Plain.row P P.length = (t, l) := by
    have := Option.some.inj (hlast'.symm.trans hlast); exact this
  unfold stepF at hs
  rw [hsp] at hs
  have hlen_gt2 : 2 < P.length := by
    by_cases h1 : Nat.beq init.length 1
    · simp [h1] at hs
    · have hne1 : init.length ≠ 1 := fun h => h1 (by simp [h])
      have := v.base_len; omega
  have hbeq1 : Nat.beq init.length 1 = false := by
    cases h : Nat.beq init.length 1
    · rfl
    · have := Nat.eq_of_beq_eq_true h; omega
  simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hs
  set a := Plain.fromEnd t (l + 2)
  set bnd := Plain.fromEnd t (l + 1)
  have hR : RowAt P.length (t, l) := hrlast ▸ Rlast
  have hfit : l + 2 ≤ t.length := hR.step_fits
  have hpos_l : 1 ≤ l := hR.step_pos
  have hown : Plain.fromEnd t 2 = P.length := hR.own
  have hinc : t.Pairwise (· < ·) := hR.increasing
  have hbnd_le : bnd ≤ P.length := by
    have hb_idx : t.length - (l + 1) < t.length := by omega
    have hown_idx : t.length - 2 < t.length := by omega
    have hb_get : t[t.length - (l + 1)] = bnd := by
      change t[t.length - (l + 1)] = t.getD (t.length - (l + 1)) 0
      rw [List.getD_eq_getElem _ _ hb_idx]
    have hown_get : t[t.length - 2] = P.length := by
      rw [← hown]
      change t[t.length - 2] = t.getD (t.length - 2) 0
      rw [List.getD_eq_getElem _ _ hown_idx]
    rw [← hb_get, ← hown_get]
    exact pairwise_lt_getElem_le hinc hb_idx hown_idx (by omega)
  -- Compare Plain.copy P with our branch
  have hcopy_eq : Plain.copy P =
      if a = 0 then none
      else (mapOpt (copyRowF t l a (Plain.fromEnd t 2 - a) (t.headD 0))
            ((P.drop (a - 1)).take (bnd - a))).map fun C => init ++ C := by
    unfold Plain.copy
    rw [hrlast]
    change (if a = 0 then none else _) = _
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte]
      rw [Plain.rows_between (by omega) hbnd_le, mapOpt_eq_mapM]
      have hfn : copyRowF t l a (Plain.fromEnd t 2 - a) (t.headD 0) = Plain.copyRow t l a := by
        funext r; exact copyRowF_eq t l a r
      rw [hfn, hinit]
  by_cases ha0 : a = 0
  · have hbeq0 : Nat.beq a 0 = true := by simp [ha0]
    simp only [hbeq0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    have hcp : Plain.copy P = none := by rw [hcopy_eq, if_pos ha0]
    have hrule : Plain.rule P = 2 := by
      unfold Plain.rule; simp [show P.length ≠ 2 by omega, hcp]
    have hcase : Raw.case P = .del := Plain.rule_case v (c := .del) hrule
    rw [hinit]
    exact ⟨.inl ⟨hcase, rfl⟩, v.dropLast (by omega), good5_dropLast g,
      fun x hx => .del hcase hx⟩
  · have hbeq0 : Nat.beq a 0 = false := by
      cases h : Nat.beq a 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) ha0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hs
    cases hmap : mapOpt (copyRowF t l a (Plain.fromEnd t 2 - a) (t.headD 0))
        ((P.drop (a - 1)).take (bnd - a)) with
    | none =>
      simp only [hmap, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      have hcp : Plain.copy P = none := by rw [hcopy_eq, if_neg ha0, hmap]; rfl
      have hrule : Plain.rule P = 2 := by
        unfold Plain.rule; simp [show P.length ≠ 2 by omega, hcp]
      have hcase : Raw.case P = .del := Plain.rule_case v (c := .del) hrule
      rw [hinit]
      exact ⟨.inl ⟨hcase, rfl⟩, v.dropLast (by omega), good5_dropLast g,
        fun x hx => .del hcase hx⟩
    | some C =>
      simp only [hmap] at hs
      have hcp : Plain.copy P = some (init ++ C) := by rw [hcopy_eq, if_neg ha0, hmap]; rfl
      by_cases hsr : isSuccRow t = true
      · simp only [hsr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        have hsr' := (isSuccRow_iff t).mp hsr
        have hrule : Plain.rule P = 3 := by
          unfold Plain.rule
          rw [hrlast]
          simp [show P.length ≠ 2 by omega, hcp, hsr'.1, hsr'.2]
        have hcase : Raw.case P = .successor := Plain.rule_case v (c := .successor) hrule
        rw [hinit]
        exact ⟨.inr (.inr ⟨hcase, rfl⟩), v.dropLast (by omega), good5_dropLast g,
          fun x hx => .succ hcase hx⟩
      · have hsrF : isSuccRow t = false := Bool.eq_false_iff.mpr hsr
        simp only [hsrF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        have hnot3 : ¬(t.take 3 = [0, 1, 2] ∧ t.length = 5) := fun h => hsr ((isSuccRow_iff t).mpr h)
        have hle5 : t.length ≤ 5 := by
          have := g.1 P.length (by omega) le_rfl; rwa [hrlast] at this
        have hrule : Plain.rule P = 5 := by
          unfold Plain.rule
          rw [hrlast]
          simp [show P.length ≠ 2 by omega, hcp, hnot3, show t.length ≠ 6 by omega]
        have hcase : Raw.case P = .M := Plain.rule_case v (c := .M) hrule
        have hcomp := Plain.completeAll_eq v (by omega)
        rw [hcp] at hcomp
        have gQ : Good5 (init ++ C) := good5_copy v g hcp
        have hst5 := good5_copy_step5 v hcp
        rw [Option.map_some, completeAll_eq_self_of_good5 gQ hst5] at hcomp
        have hM : Raw.M P = some (init ++ C) := hcomp.symm
        exact ⟨.inr (.inl ⟨hcase, hM⟩), M_valid v hM, gQ,
          fun x hx => .trans hcase hM hx⟩

/-- Iterate `stepF` for `k` steps, counting rule-3 steps. -/
def iterF : ℕ → Pat → ℕ → Option (Pat × ℕ)
  | 0, P, r => some (P, r)
  | k + 1, P, r => match stepF P with
    | none => none
    | some (R, b) => iterF k R (if b then r + 1 else r)

theorem iterF_sound : ∀ (k : ℕ) {P Q : Pat} {r r' : ℕ},
    Valid P → Good5 P → iterF k P r = some (Q, r') →
    OrdZ Q → ∀ x : O, HasRankRaw Q x →
      OrdZ P ∧ HasRankRaw P (x + ((r' - r : ℕ) : O))
  | 0, P, Q, r, r', _, _, h, hz, x, hx => by
    simp only [iterF, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using ⟨hz, hx⟩
  | k + 1, P, Q, r, r', v, g, h, hz, x, hx => by
    unfold iterF at h
    cases hs : stepF P with
    | none => simp [hs] at h
    | some p =>
      obtain ⟨R, b⟩ := p
      simp only [hs] at h
      obtain ⟨hu, vR, gR, hrR⟩ := stepF_sound v g hs
      have hmono : ∀ (m : ℕ) {A B : Pat} {a b' : ℕ},
          iterF m A a = some (B, b') → a ≤ b' := by
        intro m
        induction m with
        | zero => intro A B a b' he; simp [iterF] at he; omega
        | succ m ihm =>
          intro A B a b' he
          unfold iterF at he
          cases hs' : stepF A with
          | none => simp [hs'] at he
          | some p' =>
            simp only [hs'] at he
            have := ihm he
            split_ifs at this <;> omega
      have hle : (if b then r + 1 else r) ≤ r' := hmono k h
      obtain ⟨hzR, hrQ⟩ := iterF_sound k vR gR h hz x hx
      refine ⟨.back hzR v hu, ?_⟩
      have hstep := hrR _ hrQ
      cases b with
      | false => simpa using hstep
      | true =>
        simp only [↓reduceIte] at hle hstep ⊢
        have heq : (x + ((r' - (r + 1) : ℕ) : O)) + 1 = x + ((r' - r : ℕ) : O) := by
          rw [add_assoc, ← Nat.cast_succ, show r' - (r + 1) + 1 = r' - r by omega]
        rwa [heq] at hstep

theorem base_rank_zero : HasRankRaw base 0 :=
  .zero (by decide)

theorem iterF_to_base {k : ℕ} {P : Pat} {r : ℕ}
    (v : Valid P) (g : Good5 P) (h : iterF k P 0 = some (base, r)) :
    OrdZ P ∧ HasRankRaw P (r : O) := by
  have ⟨hz, hr⟩ := iterF_sound k v g h Count.base_in 0 base_rank_zero
  simpa using ⟨hz, hr⟩

/-! ### Exact resolution of all 6 tapes of `Count.long4` -/

private def l0 : Pat := base ++ [([0, 1, 3, 4], 1), ([0, 1, 4, 5], 1)]
private def l1 : Pat := base ++ [([0, 1, 3, 4], 1), ([3, 4, 5], 1)]
private def l2 : Pat := base ++ [([0, 1, 3, 4], 1), ([2, 3, 4, 5], 1)]
private def l3 : Pat := base ++ [([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 2)]
private def l4 : Pat := base ++ [([2, 3, 4], 1), ([0, 1, 4, 5], 1)]
private def l5 : Pat := base ++ [([0, 1, 2, 3, 4], 2), ([0, 1, 4, 5], 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem l0_iter : iterF 6075 l0 0 = some (base, 0) := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem l4_iter : iterF 6332 l4 0 = some (base, 0) := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem l5_iter : iterF 6570 l5 0 = some (base, 1) := by rfl

theorem l0_spec : OrdZ l0 ∧ HasRankRaw l0 0 :=
  iterF_to_base (valid_iff_syntax.mpr (by decide +kernel))
    (good5_of_good5B (by decide +kernel)) l0_iter

theorem l4_spec : OrdZ l4 ∧ HasRankRaw l4 0 :=
  iterF_to_base (valid_iff_syntax.mpr (by decide +kernel))
    (good5_of_good5B (by decide +kernel)) l4_iter

theorem l5_spec : OrdZ l5 ∧ HasRankRaw l5 1 := by
  simpa using iterF_to_base (valid_iff_syntax.mpr (by decide +kernel))
    (good5_of_good5B (by decide +kernel)) l5_iter

private theorem unary_rank_eq_of_M {P Q : Pat} (hM : Raw.case P = .M ∧ Raw.M P = some Q)
    {x : O} (hx : HasRankRaw Q x) : HasRankRaw P x :=
  .trans hM.1 hM.2 hx

theorem l1_spec : OrdZ l1 ∧ HasRankRaw l1 0 := by
  have v1 : Valid l1 := valid_iff_syntax.mpr (by decide +kernel)
  have h1 : Raw.case l1 = .M ∧ Raw.M l1 = some l0 := by decide +kernel
  exact ⟨.back l0_spec.1 v1 (.inr (.inl h1)), unary_rank_eq_of_M h1 l0_spec.2⟩

theorem l2_spec : OrdZ l2 ∧ HasRankRaw l2 0 := by
  have v2 : Valid l2 := valid_iff_syntax.mpr (by decide +kernel)
  have h2 : Raw.case l2 = .M ∧ Raw.M l2 = some l0 := by decide +kernel
  exact ⟨.back l0_spec.1 v2 (.inr (.inl h2)), unary_rank_eq_of_M h2 l0_spec.2⟩

theorem l3_spec : OrdZ l3 ∧ HasRankRaw l3 0 := by
  have v3 : Valid l3 := valid_iff_syntax.mpr (by decide +kernel)
  have h3a : Raw.case l3 = .M ∧ Raw.M l3 = some l1 := by decide +kernel
  exact ⟨.back l1_spec.1 v3 (.inr (.inl h3a)), unary_rank_eq_of_M h3a l1_spec.2⟩

/-- **All 6 tapes of `Count.long4` belong to `OrdZ` (and hence `Wide.OrdA`) and have rank `0` or `1`.** -/
theorem long4_spec {P : Pat} (h : P ∈ Count.long4) :
    OrdZ P ∧ Wide.OrdA P ∧ (HasRankRaw P 0 ∨ HasRankRaw P 1) := by
  simp only [Count.long4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨l0_spec.1, Wide.OrdC.toA l0_spec.1.toK.toC, .inl l0_spec.2⟩
  · exact ⟨l1_spec.1, Wide.OrdC.toA l1_spec.1.toK.toC, .inl l1_spec.2⟩
  · exact ⟨l2_spec.1, Wide.OrdC.toA l2_spec.1.toK.toC, .inl l2_spec.2⟩
  · exact ⟨l3_spec.1, Wide.OrdC.toA l3_spec.1.toK.toC, .inl l3_spec.2⟩
  · exact ⟨l4_spec.1, Wide.OrdC.toA l4_spec.1.toK.toC, .inl l4_spec.2⟩
  · exact ⟨l5_spec.1, Wide.OrdC.toA l5_spec.1.toK.toC, .inr l5_spec.2⟩

theorem long4_ordZ {P : Pat} (h : P ∈ Count.long4) : OrdZ P := (long4_spec h).1
theorem long4_ordA {P : Pat} (h : P ∈ Count.long4) : Wide.OrdA P := (long4_spec h).2.1

/-! ## 3. All 8 tapes of `Count.open4` reach `Good5` in at most 2 unary steps -/

/-- A single unary step preserves `Ranked` backwards and forwards, transfers `OrdZ` backwards,
and preserves finiteness of rank. -/
private theorem unary_transfer {P Q : Pat} (v : Valid P) (u : Calc.Unary P Q) :
    Valid Q ∧
    (Ranked P ↔ Ranked Q) ∧
    (OrdZ Q → OrdZ P) ∧
    (∀ x : O, HasRankRaw P x → ∃ y : O, HasRankRaw Q y ∧ (x = y ∨ x = y + 1)) := by
  have vQ : Valid Q := raw_call_valid v (Joint.unary_step u)
  have hback : OrdZ Q → OrdZ P := fun hq => .back hq v u
  have hfwd : ∀ x : O, HasRankRaw P x → ∃ y : O, HasRankRaw Q y ∧ (x = y ∨ x = y + 1) := by
    intro x hx
    rcases u with ⟨c, rfl⟩ | ⟨c, hM⟩ | ⟨c, rfl⟩
    · cases hx with
      | del _ hy => exact ⟨x, hy, .inl rfl⟩
      | _ => simp_all
    · cases hx with
      | trans _ hM' hy =>
        have : Q = _ := Option.some.inj (hM.symm.trans hM')
        subst this
        exact ⟨x, hy, .inl rfl⟩
      | _ => simp_all
    · cases hx with
      | succ _ hy => exact ⟨_, hy, .inr rfl⟩
      | _ => simp_all
  have hrev : Ranked Q → Ranked P := by
    rintro ⟨y, hy⟩
    rcases u with ⟨c, rfl⟩ | ⟨c, hM⟩ | ⟨c, rfl⟩
    · exact ⟨y, .del c hy⟩
    · exact ⟨y, .trans c hM hy⟩
    · exact ⟨y + 1, .succ c hy⟩
  refine ⟨vQ, ⟨fun ⟨x, hx⟩ => let ⟨y, hy, _⟩ := hfwd x hx; ⟨y, hy⟩, hrev⟩, hback, hfwd⟩

/-- Check whether `P` reaches a `Good5` tape within `k` unary `childOf` steps. -/
def reachesGood5 : ℕ → Pat → Bool
  | 0, P => good5B P
  | k + 1, P => good5B P || match childOf P with
    | some Q => reachesGood5 k Q
    | none => false

theorem reachesGood5_spec : ∀ (k : ℕ) {P : Pat}, Valid P → reachesGood5 k P = true →
    ∀ {x : O}, HasRankRaw P x → OrdZ P ∧ x < ω
  | 0, P, v, h, x, hx => by
    have g := good5_of_good5B h
    exact ⟨(good5_of_hasRankRaw v g hx).1, good5_rank_lt_omega v g hx⟩
  | k + 1, P, v, h, x, hx => by
    rw [reachesGood5, Bool.or_eq_true] at h
    rcases h with h | h
    · have g := good5_of_good5B h
      exact ⟨(good5_of_hasRankRaw v g hx).1, good5_rank_lt_omega v g hx⟩
    · cases e : childOf P with
      | none => rw [e] at h; cases h
      | some Q =>
        rw [e] at h
        have u := childOf_iff.mp e
        obtain ⟨vQ, _, hback, hfwd⟩ := unary_transfer v u
        obtain ⟨y, hy, hxy⟩ := hfwd x hx
        obtain ⟨hzQ, hy_lt⟩ := reachesGood5_spec k vQ h hy
        refine ⟨hback hzQ, ?_⟩
        rcases hxy with rfl | rfl
        · exact hy_lt
        · exact Ordinal.add_lt_omega0 hy_lt (Ordinal.natCast_lt_omega0 1)

theorem open4_reachesGood5 : Count.open4.all (reachesGood5 2) = true := by decide +kernel

/-- **For every tape `P ∈ Count.open4`**: `Ranked P`, `OrdZ P`, and `Wide.OrdA P` are equivalent,
and any rank of `P` is finite (`< ω`). -/
theorem open4_spec {P : Pat} (h : P ∈ Count.open4) :
    Valid P ∧
    (Ranked P ↔ OrdZ P) ∧
    (Ranked P ↔ Wide.OrdA P) ∧
    (∀ x : O, HasRankRaw P x → x < ω) := by
  have hv : Valid P := by
    have hall : Count.open4.all OmegaLinedSeeds.patternSyntax = true := by decide +kernel
    exact valid_iff_syntax.mpr (List.all_eq_true.mp hall P h)
  have hrg : reachesGood5 2 P = true := List.all_eq_true.mp open4_reachesGood5 P h
  have hrank : ∀ x : O, HasRankRaw P x → OrdZ P ∧ x < ω :=
    fun x hx => reachesGood5_spec 2 hv hrg hx
  refine ⟨hv, ?_, ?_, fun x hx => (hrank x hx).2⟩
  · exact ⟨fun ⟨x, hx⟩ => (hrank x hx).1,
      fun hz => Open.ranked_ordA P (Wide.OrdC.toA hz.toK.toC) hv⟩
  · exact ⟨fun ⟨x, hx⟩ => Wide.OrdC.toA (hrank x hx).1.toK.toC,
      fun ha => Open.ranked_ordA P ha hv⟩

/-- The 5 representative tapes of `Count.open4` (since `open4[6] → open4[5] → open4[3] → open4[2]`
in 3 unary steps). -/
def open4Reps : List Pat := [
  [([0, 1, 3, 4], 1), ([2, 4, 5], 1)],
  [([0, 1, 3, 4], 1), ([0, 1, 3, 4, 5], 2)],
  [([2, 3, 4], 1), ([2, 4, 5], 1)],
  [([2, 3, 4], 1), ([0, 1, 3, 4, 5], 2)],
  [([0, 1, 2, 3, 4], 2), ([2, 4, 5], 1)]].map (base ++ ·)

theorem open4_to_reps :
    Count.open4.all (fun P => open4Reps.any fun Q => Count.walk Q 3 P) = true := by decide +kernel

theorem open4_ordZ_iff_reps :
    (∀ P ∈ Count.open4, OrdZ P) ↔ ∀ P ∈ open4Reps, OrdZ P := by
  constructor
  · intro h P hp
    have hsub : open4Reps.all (fun Q => decide (Q ∈ Count.open4)) = true := by decide +kernel
    exact h P (decide_eq_true_eq.mp (List.all_eq_true.mp hsub P hp))
  · intro h P hp
    have hv := (open4_spec hp).1
    have hany := List.any_eq_true.mp (List.all_eq_true.mp open4_to_reps P hp)
    obtain ⟨Q, hQ, hwalk⟩ := hany
    exact Count.walk_in (h Q hQ) 3 hv hwalk

/-! ## 4. Rank bounds `< ε₀` for `walk`, `Count.leaf4`, and all 4-row tapes outside `Count.out4` -/

theorem walk_base_rank_lt_omega : ∀ (k : ℕ) {P : Pat}, Valid P → Count.walk base k P = true →
    ∀ {x : O}, HasRankRaw P x → x < ω
  | 0, P, _, h, x, hx => by
    rw [Count.walk, decide_eq_true_eq] at h
    subst h
    rw [hasRankRaw_unique hx base_rank_zero]
    exact Ordinal.omega0_pos
  | k + 1, P, v, h, x, hx => by
    rw [Count.walk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · rw [hasRankRaw_unique hx base_rank_zero]
      exact Ordinal.omega0_pos
    · cases e : childOf P with
      | none => rw [e] at h; cases h
      | some R =>
        rw [e] at h
        have u := childOf_iff.mp e
        obtain ⟨vR, _, _, hfwd⟩ := unary_transfer v u
        obtain ⟨y, hy, hxy⟩ := hfwd x hx
        have hy_lt := walk_base_rank_lt_omega k vR h hy
        rcases hxy with rfl | rfl
        · exact hy_lt
        · exact Ordinal.add_lt_omega0 hy_lt (Ordinal.natCast_lt_omega0 1)

/-- An `Ot` term with no `ep` (epsilon) constructors evaluates strictly below `ε₀`. -/
def noEp : Ot → Bool
  | .z => true
  | .ep _ _ => false
  | .pw a b => noEp a && noEp b

theorem eps0_pos : (0 : O) < ε₀ :=
  Ordinal.omega0_pos.trans Ordinal.omega0_lt_eps0

theorem noEp_val_lt_eps0 : ∀ {t : Ot}, noEp t = true → t.val < ε₀
  | .z, _ => eps0_pos
  | .ep _ _, h => by simp [noEp] at h
  | .pw a b, h => by
    simp only [noEp, Bool.and_eq_true] at h
    have ha := noEp_val_lt_eps0 h.1
    have hb := noEp_val_lt_eps0 h.2
    change (ω : O) ^ a.val + b.val < ε₀
    have hpow : (ω : O) ^ a.val < ε₀ := by
      have hfix : (ω : O) ^ ε₀ = ε₀ := Ordinal.opow_eps0
      rw [← hfix]
      exact Ordinal.opow_lt_opow_right Ordinal.omega0_pos ha
    exact Ordinal.principal_add_eps0 hpow hb

theorem leaf4_noEp :
    Count.leaf4.all (fun P =>
      match (Tool.wide 4 P).bind id with
      | some t => noEp t
      | none => false) = true := by decide +kernel

theorem leaf4_rank_lt_eps0 {P : Pat} (h : P ∈ Count.leaf4) {x : O} (hx : HasRankRaw P x) :
    x < ε₀ := by
  have hm := List.all_eq_true.mp leaf4_noEp P h
  cases hw : Tool.wide 4 P with
  | none => simp [hw] at hm
  | some o =>
    cases o with
    | none => simp [hw] at hm
    | some t =>
      simp only [hw, Option.bind_some, id_eq] at hm
      have hr := (Tool.wide_yes hw).2.rank
      rw [hasRankRaw_unique hx hr]
      exact noEp_val_lt_eps0 hm

/-- **Every ranked valid tape with at most 4 rows outside `Count.out4` has rank strictly below `ε₀`.** -/
theorem four_outside_out4_rank_lt_eps0 {P : Pat} (v : Valid P) (hlen : P.length ≤ 4)
    (hout : P ∉ Count.out4) {x : O} (hx : HasRankRaw P x) : x < ε₀ := by
  have h2 := v.base_len
  rcases (by omega : P.length = 2 ∨ P.length = 3 ∨ P.length = 4) with hlen2 | hlen3 | hlen4
  · have hP : P = base := (v.starts.eq_of_length (by rw [hlen2]; rfl)).symm
    subst hP
    rw [hasRankRaw_unique hx base_rank_zero]
    exact eps0_pos
  · have hw : Count.walk base 19 P = true :=
      List.all_eq_true.mp (by decide +kernel : (Count.tapes 1).all (Count.walk base 19) = true)
        P ((Count.tapes_iff 1 P).mpr ⟨v, hlen3⟩)
    exact (walk_base_rank_lt_omega 19 v hw hx).trans Ordinal.omega0_lt_eps0
  · have ha := List.all_eq_true.mp Count.split4 P ((Count.tapes_iff 2 P).mpr ⟨v, hlen4⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
    rcases ha with (((hw | hmid) | hleaf) | h4) | h14
    · exact (walk_base_rank_lt_omega 20 v hw hx).trans Ordinal.omega0_lt_eps0
    · have hw := List.all_eq_true.mp Count.mid4_walk P hmid
      exact (walk_base_rank_lt_omega 376 v hw hx).trans Ordinal.omega0_lt_eps0
    · exact leaf4_rank_lt_eps0 hleaf hx
    · exact absurd h4 hout
    · rcases List.mem_append.mp h14 with hlong | hopen
      · rcases (long4_spec hlong).2.2 with h0 | h1
        · rw [hasRankRaw_unique hx h0]; exact eps0_pos
        · rw [hasRankRaw_unique hx h1]
          exact (Ordinal.natCast_lt_omega0 1).trans Ordinal.omega0_lt_eps0
      · exact ((open4_spec hopen).2.2.2 x hx).trans Ordinal.omega0_lt_eps0

/-! ## 5. Main theorems: `JointEps0`, `LeastEps0`, and `FourExact` -/

/-- **Unconditional resolution of `Least Wide.OrdA ε₀ 5`.** -/
theorem wideOrdAEps0 : Open.Least Wide.OrdA ε₀ 5 := by
  refine ⟨⟨_, Wide.OrdC.toA seed_joint.1.toK.toC, seed_joint.2.1, seed_joint.2.2.1⟩, ?_⟩
  rintro m ⟨P, hA, hr, rfl⟩
  by_contra hlt
  have hle : P.length ≤ 4 := by omega
  have hv : Valid P := (Wide.OrdA.low hA).choose_spec.2.1
  have hout : P ∉ Count.out4 := fun hm => (Count.four_out hm).2.2 hA
  exact lt_irrefl ε₀ (four_outside_out4_rank_lt_eps0 hv hle hout hr)

/-- **Unconditional resolution of `Open.JointEps0` (`Least OrdZ ε₀ 5`).** -/
theorem jointEps0 : Open.JointEps0 := by
  refine ⟨⟨_, seed_joint.1, seed_joint.2.1, seed_joint.2.2.1⟩, ?_⟩
  rintro m ⟨P, hz, hr, rfl⟩
  exact wideOrdAEps0.2 ⟨P, Wide.OrdC.toA hz.toK.toC, hr, rfl⟩

/-- **Unconditional reduction of `Open.LeastEps0` to the 4 tapes of `Count.out4`.** -/
theorem leastEps0_iff_out4 : Open.LeastEps0 ↔ ∀ P ∈ Count.out4, ¬ HasRankRaw P ε₀ := by
  rw [Open.leastEps0_iff]
  constructor
  · intro h P hm hr
    have h4 := Count.four_out hm
    exact h P h4.1 (by omega) hr
  · intro h P v hle hr
    by_cases hm : P ∈ Count.out4
    · exact h P hm hr
    · exact lt_irrefl ε₀ (four_outside_out4_rank_lt_eps0 v hle hm hr)

/-- **`FourExact` reduces from 14 tapes to the 8 tapes of `Count.open4`.** -/
theorem fourExact_iff_open4 : Open.FourExact ↔ ∀ P ∈ Count.open4, Wide.OrdA P := by
  rw [Open.fourExact_iff]
  constructor
  · intro h P hm
    exact h P (List.mem_append_right _ hm)
  · intro h P hm
    rcases List.mem_append.mp hm with hlong | hopen
    · exact long4_ordA hlong
    · exact h P hopen

/-- **`FourExact` is equivalent to `Ranked` on the 8 tapes of `Count.open4`.** -/
theorem fourExact_iff_open4_ranked : Open.FourExact ↔ ∀ P ∈ Count.open4, Ranked P := by
  rw [fourExact_iff_open4]
  exact forall₂_congr fun P hp => (open4_spec hp).2.2.1.symm

/-- **`FourExact` reduces further to 5 representative tapes (`open4Reps`).** -/
theorem fourExact_iff_open4Reps : Open.FourExact ↔ ∀ P ∈ open4Reps, Ranked P := by
  rw [fourExact_iff_open4_ranked]
  have h1 : (∀ P ∈ Count.open4, Ranked P) ↔ (∀ P ∈ Count.open4, OrdZ P) :=
    forall₂_congr fun P hp => (open4_spec hp).2.1
  rw [h1, open4_ordZ_iff_reps]
  have hsub : open4Reps.all (fun Q => decide (Q ∈ Count.open4)) = true := by decide +kernel
  exact forall₂_congr fun P hp =>
    (open4_spec (decide_eq_true_eq.mp (List.all_eq_true.mp hsub P hp))).2.1.symm

/-- **`AllRanked` implies `FourExact`.** -/
theorem allRanked_fourExact (h : Open.AllRanked) : Open.FourExact :=
  fourExact_iff_open4_ranked.mpr fun P hp => h P trivial (open4_spec hp).1

/-- **Any `SubtleOmega.NormalMeasure` implies `FourExact`.** -/
theorem normalMeasure_fourExact {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (M : SubtleOmega.NormalMeasure Ω) : Open.FourExact :=
  allRanked_fourExact (Open.allRanked_measure M)

end LogicUnity.CrossRepo.GeminiCrossRootFourExact

open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms good5_of_hasRankRaw
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms long4_spec
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms open4_spec
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms wideOrdAEps0
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms jointEps0
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms leastEps0_iff_out4
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms fourExact_iff_open4
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms fourExact_iff_open4_ranked
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms fourExact_iff_open4Reps
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms allRanked_fourExact
open LogicUnity.CrossRepo.GeminiCrossRootFourExact in
#print axioms normalMeasure_fourExact
asure_fourExact
