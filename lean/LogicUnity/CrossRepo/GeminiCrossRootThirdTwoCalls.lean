import LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean
import LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
import LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete

/-!
# CROSS-ROOT: sharp unconditional two-call bound (`Q.length + 9 ≤ 4 * P.length`) and
# `L = 15` one-call obstruction barrier

This module advances Row 15 (`ThirdJoint` / `ThirdAll`, `BLOCKED-OPUS56.md`) on two fronts:

1. **Unconditional sharp two-call bound into `TreeIn Q`**:
   - `Grows.eq_or_add_one_of_dropLast_le_six` and `Grows.length_le_add_one_of_dropLast_le_six`:
     if `Grows a b` and every entry of `b.dropLast` is `≤ 6`, then either `b = a` or
     `b.length = a.length + 1` with `7 ≤ b.getLast!`.
   - `treeIn_call_five` (re-proved against repo imports): every valid one-call predecessor `P`
     of `TreeIn Q` satisfies `Q.length + 5 ≤ 2 * P.length` and `P.dropLast <+: Q`.
   - `treeIn_two_calls_mid_bound` and `treeIn_two_calls_four`: for EVERY valid two-call chain
     `P → P' → Q` into `TreeIn Q` (flat or non-flat, at any rank), the intermediate tape `P'`
     satisfies `∀ z ∈ P'.dropLast, z.1.length ≤ 6` and `P'.length + 2 ≤ 2 * P.length`, yielding
     the unconditional two-call bound **`Q.length + 9 ≤ 4 * P.length`**.
   - `treeIn_two_calls_four_sharp` and `treeIn_two_calls_not_factor_lt_four`: paired with
     `GeminiCrossRootLowerBound2Complete.nf_two_calls`, factor `4` is asymptotically exact
     (`4 * P.length - Q.length = 51` for `nfP m → nfM m → nfQ m`).
   - `treeIn_two_calls_linked`, `treeIn_two_calls_flat`, and `treeIn_two_calls_del_third`:
     sharper constants when `P'` is `Linked` (`+ 15`) or `FlatTape` (`+ 17`), and unconditional
     `ThirdOn` for `L ≥ 14` whenever either step of `P → P' → Q` is a deletion.

2. **Structural localization and `Shape.Lawful` barrier for the `L = 15` one-call gap**:
   - `NoHeadZero`: proves that every 6-entry row in `Src.im4`, `Mixed.rows`, `pureBlock`,
     `epsStep`, `opRows`, `atBlock`, `inscribe`, `lifted`, and `Shape.Lawful` without `Shape.Kd.S`
     has `headD 0 = 0 < 3`. Hence any 6-entry row with `headD 0 ≥ 3` in `TreeIn Q` can arise
     ONLY from a `Shape.Kd.S` row in a `pathBlock` leaf.
   - `l15_lawful_witness`: an explicit, kernel-checked 10-row `Valid` tape `l15P` and 15-row
     `Shape.Lawful`, `Linked`, `≤ 6` tape `l15Q` with `M l15P = some l15Q` and
     `l15Q.length + 5 = 2 * l15P.length`, proving that `Shape.Lawful + Linked + le_six + M`
     cannot close the `L = 15` one-call gap without rank or `famF`-reachability constraints.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawOrderedCopy
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean
open LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
open LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## Section 1: `Grows` bounds when `b.dropLast` has all entries `≤ 6` -/

theorem grows_eq_nil_of_right_nil {a : List ℕ} (g : Grows a []) : a = [] := by
  cases g; rfl

theorem grows_count_three_le {a b : List ℕ} (g : Grows a b) : a.count 3 ≤ b.count 3 := by
  induction g with
  | nil => exact le_rfl
  | keep n _ ih =>
    simp only [List.count_cons]
    omega
  | two n h5 _ _ ih =>
    have h1 : (n == 3) = false := beq_false_of_ne (by omega)
    have h2 : (n + 1 == 3) = false := beq_false_of_ne (by omega)
    have h3 : (n + 2 == 3) = false := beq_false_of_ne (by omega)
    simp only [List.count_cons, h1, h2, h3]
    omega
  | more n z c h5 hz _ ih =>
    have h1 : (n == 3) = false := beq_false_of_ne (by omega)
    have h2 : (n + 1 == 3) = false := beq_false_of_ne (by omega)
    have h3 : (z == 3) = false := beq_false_of_ne (by omega)
    simp only [List.count_cons, List.count_append, h1, h2, h3]
    omega

theorem grows_eq_or_add_one_of_dropLast_le_six {a b : List ℕ} (g : Grows a b)
    (h : ∀ x ∈ b.dropLast, x ≤ 6) :
    b = a ∨ (b.length = a.length + 1 ∧ 7 ≤ b.getLast!) := by
  induction g with
  | nil => exact .inl rfl
  | @keep n a' b' g ih =>
    cases b' with
    | nil =>
      obtain rfl := grows_eq_nil_of_right_nil g
      exact .inl rfl
    | cons y bs =>
      have h' : ∀ x ∈ (y :: bs).dropLast, x ≤ 6 := fun x hx =>
        h x (by simpa [List.dropLast_cons_of_ne_nil] using List.mem_cons_of_mem n hx)
      rcases ih h' with heq | ⟨hlen, hlast⟩
      · exact .inl (congrArg (n :: ·) heq)
      · right
        refine ⟨by simp [hlen], ?_⟩
        have hgl : (n :: y :: bs).getLast! = (y :: bs).getLast! := rfl
        rw [hgl]; exact hlast
  | @two n a' b' h5 _ g _ =>
    cases b' with
    | nil =>
      obtain rfl := grows_eq_nil_of_right_nil g
      right
      refine ⟨by simp, ?_⟩
      simp; omega
    | cons y bs =>
      exfalso
      have hmem : n + 2 ∈ ((n + 1) :: (n + 2) :: y :: bs).dropLast := by
        simp [List.dropLast_cons_of_ne_nil]
      have := h (n + 2) hmem
      omega
  | @more n z c a' b' h5 hz g _ =>
    cases hcb : c ++ b' with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hcb
      obtain rfl := grows_eq_nil_of_right_nil g
      right
      refine ⟨by simp, ?_⟩
      simp; omega
    | cons y bs =>
      exfalso
      rw [hcb] at h
      have hmem : z ∈ ((n + 1) :: z :: y :: bs).dropLast := by
        simp [List.dropLast_cons_of_ne_nil]
      have := h z hmem
      omega

theorem grows_length_le_add_one_of_dropLast_le_six {a b : List ℕ} (g : Grows a b)
    (h : ∀ x ∈ b.dropLast, x ≤ 6) : b.length ≤ a.length + 1 := by
  rcases grows_eq_or_add_one_of_dropLast_le_six g h with rfl | ⟨hlen, _⟩ <;> omega

/-! ## Section 2: Exact one-call equality and `+ 5` bound into `TreeIn Q` -/

/-- If `M P = some Q` and every row of `Q` has length `≤ 6`, then `Q = P₀` literally. -/
theorem M_eq_copied_of_le_six {P P₀ Q : Pat}
    (cp : copied P = some P₀) (m : M P = some Q) (h6 : ∀ z ∈ Q, z.1.length ≤ 6) :
    Q = P₀ := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp m
  obtain rfl := Option.some.inj (cp.symm.trans hq)
  set ks := (List.range P₀.length).reverse.filter (fun k => suitable (P₀.getD k ([], 0)).1)
  have hpw : ks.Pairwise (· > ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hmem : ∀ k ∈ ks, k < P₀.length ∧ suitable (P₀.getD k ([], 0)).1 = true := by
    intro k hk
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hk
    exact ⟨List.mem_range.mp (List.mem_reverse.mp hm), hs⟩
  rcases fold_low_eq_or_long ks P₀ P₀ hpw hmem (List.prefix_refl P₀) with heq | ⟨k, _, r, hr, h7⟩
  · exact heq
  · exfalso
    have := h6 r (List.mem_of_getElem? hr)
    omega

private theorem stem_len : stem.length = 3 := by decide

theorem linked_row_ge_four {U : Pat} (lk : Linked U) (vQ : Valid (stem ++ U))
    {q : Row × ℕ} (hq : q ∈ U) : 4 ≤ q.1.length := by
  cases lk q hq with
  | upper k =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have w := vQ.rows (stem.length + j) (by simp; omega)
    have a := w.step
    have b := w.nontrivial
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at a b
    unfold StepAllowed at a
    have := k.2
    omega
  | link k _ => simp [k]

/-- Every valid one-call predecessor `P` of a `Linked` tape `stem ++ U` of length `≥ 6` with all
rows `≤ 6` satisfies `(stem ++ U).length + 5 ≤ 2 * P.length`. -/
theorem linked_call_five {U P : Pat} (lk : Linked U) (l6 : 6 ≤ (stem ++ U).length)
    (v : Valid P) (u : Calc.Unary P (stem ++ U)) (h6 : ∀ z ∈ stem ++ U, z.1.length ≤ 6) :
    (stem ++ U).length + 5 ≤ 2 * P.length := by
  have hb := v.base_len
  obtain ⟨C, r, rfl, _⟩ := snoc_of_get (D := P) (by omega)
  have vQ : Valid (stem ++ U) := raw_call_valid v (Joint.unary_step u)
  rcases unary_cases u with hP | ⟨m, P₀, cp⟩
  · rw [hP] at l6 ⊢
    simp only [List.length_append, List.length_singleton] at l6 ⊢
    omega
  have hQeq : stem ++ U = P₀ := M_eq_copied_of_le_six cp m h6
  obtain ⟨I, hP₀, lI, pos, gI⟩ := copied_rows v cp
  rw [hP₀] at hQeq
  have wR : RowAt (C.length + 1) r := end_row v
  have ⟨cu1, cu2⟩ := cuts wR
  change cutLo r < cutHi r at cu1
  change cutHi r ≤ C.length + 1 at cu2
  have hlenQ : (stem ++ U).length = C.length + I.length := by rw [hQeq, List.length_append]
  have hlenP : (C ++ [r]).length = C.length + 1 := by simp
  have hC3 : 3 ≤ C.length := by omega
  have hstem_pre : stem <+: C := by
    have : stem <+: C ++ I := hQeq ▸ List.prefix_append stem U
    exact List.prefix_of_prefix_length_le this (List.prefix_append C I) (by rw [stem_len]; exact hC3)
  have hC0 : C[0]? = some ([0, 1, 2], 1) := pre_get hstem_pre (by decide)
  have hC1 : C[1]? = some ([0, 1, 2, 3], 1) := pre_get hstem_pre (by decide)
  have hC2 : C[2]? = some ([0, 1, 2, 3, 4], 2) := pre_get hstem_pre (by decide)
  have hI_mem_U : ∀ y ∈ I, y ∈ U := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
    have hget : (stem ++ U)[C.length + k]? = some I[k] := by
      rw [hQeq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hk
    rw [List.getElem?_append_right (by rw [stem_len]; omega)] at hget
    exact List.mem_of_getElem? hget
  have hlo2 : 2 ≤ cutLo r := by
    by_contra hlt
    have hlo1 : cutLo r = 1 := by omega
    have hIpos : 0 < I.length := by omega
    obtain ⟨x, hx, hrem⟩ := gI 0 I[0] (List.getElem?_eq_getElem hIpos)
    rw [hlo1, Nat.sub_self, Nat.add_zero, hC0] at hx
    obtain rfl := Option.some.inj hx
    have h3 : I[0].1.length = 3 := (remap_rel hrem).2.length_eq.symm
    have h4 := linked_row_ge_four lk vQ (hI_mem_U _ (List.getElem_mem hIpos))
    omega
  by_cases hlo4 : 4 ≤ cutLo r
  · omega
  by_cases hlo3 : cutLo r = 3
  · have hIpos : 0 < I.length := by omega
    obtain ⟨x, hx, hrem⟩ := gI 0 I[0] (List.getElem?_eq_getElem hIpos)
    rw [hlo3, show 3 - 1 + 0 = 2 by omega, hC2] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨_, hrel⟩ := remap_rel hrem
    generalize hI0_eq : I[0].1 = L0 at hrel
    rcases hrel with _ | ⟨ha, hrel⟩
    rcases hrel with _ | ⟨hb, hrel⟩
    rcases hrel with _ | ⟨hc, hrel⟩
    rcases hrel with _ | ⟨hd, hrel⟩
    rcases hrel with _ | ⟨he, hrel⟩
    cases hrel
    rename_i a b c d e
    have hU0 : I[0] ∈ U := hI_mem_U _ (List.getElem_mem hIpos)
    have ha3 : 3 ≤ a := by
      generalize hq0 : I[0] = q0 at hU0 hI0_eq
      cases lk q0 hU0 with
      | upper k => exact k.1 a (by rw [hI0_eq]; simp)
      | link kw _ =>
        have hlen := congrArg List.length hI0_eq
        simp [kw] at hlen
    have wI0 : RowAt (C.length + 1) I[0] := by
      have hidx : C.length < (stem ++ U).length := by omega
      have hrow := vQ.rows C.length hidx
      have hget : (stem ++ U)[C.length] = I[0] := by
        have h1 : (stem ++ U)[C.length]? = some (stem ++ U)[C.length] :=
          List.getElem?_eq_getElem hidx
        have h2 : (stem ++ U)[C.length]? = some I[0] := by
          rw [hQeq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hIpos]
        exact Option.some.inj (h1.symm.trans h2)
      rwa [hget] at hrow
    have hinc := wI0.increasing
    rw [hI0_eq] at hinc
    have hp1 := List.pairwise_cons.mp hinc
    have hp2 := List.pairwise_cons.mp hp1.2
    have hab : a < b := hp1.1 b (by simp)
    have hbc : b < c := hp2.1 c (by simp)
    have ha_up := apEntry_up wR ha
    have hb_up := apEntry_up wR hb
    have hc_up := apEntry_up wR hc
    simp only [Prod.mk.eta] at ha_up hb_up hc_up
    rcases ha_up with ⟨_, rfl⟩ | ⟨_, _, _, ha_lt, _⟩
    · omega
    rcases hb_up with ⟨_, rfl⟩ | ⟨_, _, _, hb_lt, _⟩
    · omega
    rcases hc_up with ⟨_, rfl⟩ | ⟨_, _, _, hc_lt, _⟩
    · omega
    have hlo_lt_hi : cutHi r ≤ C.length - 1 := by
      obtain ⟨_, ha_hi | ⟨_, _⟩⟩ := ha_lt (by omega)
      · obtain ⟨_, hb_hi | ⟨_, _⟩⟩ := hb_lt (by omega)
        · obtain ⟨hc_n, _⟩ := hc_lt (by omega)
          omega
        · omega
      · omega
    omega
  · have hlo2' : cutLo r = 2 := by omega
    have hIpos : 0 < I.length := by omega
    obtain ⟨x, hx, hrem⟩ := gI 0 I[0] (List.getElem?_eq_getElem hIpos)
    rw [hlo2', show 2 - 1 + 0 = 1 by omega, hC1] at hx
    obtain rfl := Option.some.inj hx
    obtain ⟨_, hrel⟩ := remap_rel hrem
    generalize hI0_eq : I[0].1 = L0 at hrel
    rcases hrel with _ | ⟨ha, hrel⟩
    rcases hrel with _ | ⟨hb, hrel⟩
    rcases hrel with _ | ⟨hc, hrel⟩
    rcases hrel with _ | ⟨hd, hrel⟩
    cases hrel
    rename_i a b c d
    have hU0 : I[0] ∈ U := hI_mem_U _ (List.getElem_mem hIpos)
    have ha3 : 3 ≤ a := by
      generalize hq0 : I[0] = q0 at hU0 hI0_eq
      cases lk q0 hU0 with
      | upper k => exact k.1 a (by rw [hI0_eq]; simp)
      | link kw _ =>
        have hlen := congrArg List.length hI0_eq
        simp [kw] at hlen
    have wI0 : RowAt (C.length + 1) I[0] := by
      have hidx : C.length < (stem ++ U).length := by omega
      have hrow := vQ.rows C.length hidx
      have hget : (stem ++ U)[C.length] = I[0] := by
        have h1 : (stem ++ U)[C.length]? = some (stem ++ U)[C.length] :=
          List.getElem?_eq_getElem hidx
        have h2 : (stem ++ U)[C.length]? = some I[0] := by
          rw [hQeq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hIpos]
        exact Option.some.inj (h1.symm.trans h2)
      rwa [hget] at hrow
    have hinc := wI0.increasing
    rw [hI0_eq] at hinc
    have hp1 := List.pairwise_cons.mp hinc
    have hab : a < b := hp1.1 b (by simp)
    have ha_up := apEntry_up wR ha
    have hb_up := apEntry_up wR hb
    simp only [Prod.mk.eta] at ha_up hb_up
    rcases ha_up with ⟨_, rfl⟩ | ⟨_, _, _, ha_lt, _⟩
    · omega
    rcases hb_up with ⟨_, rfl⟩ | ⟨_, _, _, hb_lt, _⟩
    · omega
    have hhi_le : cutHi r ≤ C.length - 1 := by
      obtain ⟨_, ha_hi | ⟨_, _⟩⟩ := ha_lt (by omega)
      · obtain ⟨hb_n, _⟩ := hb_lt (by omega)
        omega
      · omega
    omega

/-- Unconditional one-call bound for every `TreeIn Q`: `Q.length + 5 ≤ 2 * P.length`. -/
theorem treeIn_call_five {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q) :
    Q.length + 5 ≤ 2 * P.length := by
  have h6 := treeIn_le_six t
  have l6 : 6 ≤ Q.length := Count.tree_least t
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  exact linked_call_five (s.reads g).block.linked l6 v u h6

/-- For any one-call step `P → Q` into `TreeIn Q`, `P.dropLast` is a prefix of `Q`. -/
theorem treeIn_call_dropLast_prefix {P Q : Pat} (t : TreeIn Q) (v : Valid P)
    (u : Calc.Unary P Q) : P.dropLast <+: Q := by
  have hb := v.base_len
  obtain ⟨C, r, rfl, _⟩ := snoc_of_get (D := P) (by omega)
  rw [List.dropLast_concat]
  rcases unary_cases u with hP | ⟨m, P₀, cp⟩
  · rw [hP]
  · have hQeq := M_eq_copied_of_le_six cp m (treeIn_le_six t)
    obtain ⟨I, hP₀, _, _, _⟩ := copied_rows v cp
    rw [hQeq, hP₀]
    exact List.prefix_append C I

/-! ## Section 3: Unconditional sharp two-call bound `Q.length + 9 ≤ 4 * P.length` -/

private theorem treeIn_count_three_le_one {Q : Pat} (t : TreeIn Q) : (lens Q).count 3 ≤ 1 := by
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  have rd := s.reads g
  rw [lens_append, List.count_append]
  have hstem : (lens stem).count 3 = 1 := by decide
  have hU : (lens s.rows).count 3 = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨q, hq, hq3⟩ := List.mem_map.mp hmem
    have h4 := linked_row_ge_four rd.block.linked rd.block.root.valid hq
    omega
  omega

private theorem valid_head_eq {C : Pat} {r : Row × ℕ} (v : Valid (C ++ [r])) :
    C[0]? = some ([0, 1, 2], 1) := by
  have hb := v.base_len
  have hC1 : 1 ≤ C.length := by simp at hb; omega
  have h0 : (C ++ [r])[0]? = some ([0, 1, 2], 1) := pre_get v.1 (by decide)
  rwa [List.getElem?_append_left (by omega)] at h0

private theorem valid_head_len_three {C : Pat} {r : Row × ℕ} (v : Valid (C ++ [r])) :
    1 ≤ (lens C).count 3 := by
  have h0 := valid_head_eq v
  have hmem : 3 ∈ lens C := List.mem_map.mpr ⟨([0, 1, 2], 1), List.mem_of_getElem? h0, rfl⟩
  exact List.count_pos_iff.mpr hmem

private theorem cutLo_ge_two_of_I0_ne_three {C I : Pat} {r : Row × ℕ}
    (v : Valid (C ++ [r])) (pos : 0 < cutLo r) (hIpos : 0 < I.length)
    (gI : ∀ k y, I[k]? = some y → ∃ x, C[cutLo r - 1 + k]? = some x ∧ remap r x = some y)
    (hne : I[0].1.length ≠ 3) : 2 ≤ cutLo r := by
  by_contra hlt
  have hlo1 : cutLo r = 1 := by omega
  have hC0 := valid_head_eq v
  obtain ⟨x, hx, hrem⟩ := gI 0 I[0] (List.getElem?_eq_getElem hIpos)
  rw [hlo1, Nat.sub_self, Nat.add_zero, hC0] at hx
  obtain rfl := Option.some.inj hx
  exact hne (remap_rel hrem).2.length_eq.symm

private theorem getLast!_append_singleton (xs : List ℕ) (x : ℕ) :
    (xs ++ [x]).getLast! = x := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change (b :: (t' ++ [x])).getLast! = x
      exact ih

/-- For ANY valid two-call chain `P → P' → Q` into `TreeIn Q`, every row of `P'.dropLast` has
length `≤ 6` and `P'.length + 2 ≤ 2 * P.length`. -/
theorem treeIn_two_calls_mid_bound {P P' Q : Pat} (v : Valid P)
    (u1 : Calc.Unary P P') (u2 : Calc.Unary P' Q) (t : TreeIn Q) :
    (∀ z ∈ P'.dropLast, z.1.length ≤ 6) ∧ P'.length + 2 ≤ 2 * P.length := by
  have v' : Valid P' := raw_call_valid v (Joint.unary_step u1)
  have hpre : P'.dropLast <+: Q := treeIn_call_dropLast_prefix t v' u2
  have h6' : ∀ z ∈ P'.dropLast, z.1.length ≤ 6 := fun z hz =>
    treeIn_le_six t z (hpre.subset hz)
  refine ⟨h6', ?_⟩
  have hcnt_drop : (lens P'.dropLast).count 3 ≤ 1 := by
    obtain ⟨tail, hQeq⟩ := hpre
    have hQ1 := treeIn_count_three_le_one t
    rw [← hQeq, lens_append, List.count_append] at hQ1
    omega
  have hb := v.base_len
  obtain ⟨C, r, rfl, _⟩ := snoc_of_get (D := P) (by omega)
  rcases unary_cases u1 with hP | ⟨m, P₀, cp⟩
  · rw [hP]; simp only [List.length_append, List.length_singleton] at hb ⊢; omega
  obtain ⟨P₀', cp', hgr⟩ := M_grows v m
  obtain rfl := Option.some.inj (cp.symm.trans cp')
  obtain ⟨I, hP₀, lI, pos, gI⟩ := copied_rows v cp
  have wR : RowAt (C.length + 1) r := end_row v
  have ⟨cu1, cu2⟩ := cuts wR
  change cutLo r < cutHi r at cu1
  change cutHi r ≤ C.length + 1 at cu2
  have hdrop_le : ∀ x ∈ (lens P').dropLast, x ≤ 6 := by
    rw [lens, ← List.map_dropLast]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact h6' z hz
  have hCcnt : 1 ≤ (lens C).count 3 := valid_head_len_three v
  rcases grows_eq_or_add_one_of_dropLast_le_six hgr hdrop_le with heq | ⟨hlen, hlast⟩
  · have hlenP' : P'.length = C.length + I.length := by
      have := congrArg List.length heq
      rw [lens_length, lens_length, hP₀, List.length_append] at this
      exact this
    by_cases hI1 : I.length ≤ 1
    · simp only [List.length_append, List.length_singleton] at hb ⊢; omega
    · have hI2 : 2 ≤ I.length := by omega
      have hI0_ne : I[0].1.length ≠ 3 := by
        intro h3
        have hdrop_eq : (lens P₀).dropLast = lens P'.dropLast := by
          rw [← heq, lens, ← List.map_dropLast]; rfl
        have hP0_drop : P₀.dropLast = C ++ I.dropLast := by
          rw [hP₀, List.dropLast_append_of_ne_nil (by intro h; simp [h] at hI2)]
        have hcnt0 : (lens P₀.dropLast).count 3 ≤ 1 := by
          have : lens P₀.dropLast = (lens P₀).dropLast := by rw [lens, List.map_dropLast]; rfl
          rw [this, hdrop_eq]
          exact hcnt_drop
        rw [hP0_drop, lens_append, List.count_append] at hcnt0
        have hI0_mem : I[0] ∈ I.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨0, by simp; omega, ?_⟩
          simp
        have hIcnt : 1 ≤ (lens I.dropLast).count 3 :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨I[0], hI0_mem, h3⟩)
        omega
      have hlo2 := cutLo_ge_two_of_I0_ne_three v pos (by omega) gI hI0_ne
      simp only [List.length_append, List.length_singleton]
      omega
  · have hlenP' : P'.length = C.length + I.length + 1 := by
      rw [lens_length, lens_length, hP₀, List.length_append] at hlen
      exact hlen
    have hP'_ne : lens P' ≠ [] := by
      intro h; have := v'.base_len; rw [← lens_length, h] at this; simp at this
    have hcntP' : (lens P').count 3 ≤ 1 := by
      have hd : (lens P').dropLast = lens P'.dropLast := by rw [lens, ← List.map_dropLast]; rfl
      cases hL : lens P' using List.reverseRecOn with
      | nil => exact absurd hL hP'_ne
      | append_singleton xs x =>
        rw [hL, getLast!_append_singleton] at hlast
        rw [hL, List.dropLast_concat] at hd
        rw [List.count_append, List.count_singleton]
        have hne3 : (x == 3) = false := beq_false_of_ne (by omega)
        rw [hne3, hd]
        simpa using hcnt_drop
    have hcntP0 : (lens P₀).count 3 ≤ 1 := (grows_count_three_le hgr).trans hcntP'
    rw [hP₀, lens_append, List.count_append] at hcntP0
    by_cases hI0 : I.length = 0
    · simp only [List.length_append, List.length_singleton] at hb ⊢; omega
    · have hI0_ne : I[0].1.length ≠ 3 := by
        intro h3
        have hIcnt : 1 ≤ (lens I).count 3 :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨I[0], List.getElem_mem (by omega), h3⟩)
        omega
      have hlo2 := cutLo_ge_two_of_I0_ne_three v pos (by omega) gI hI0_ne
      simp only [List.length_append, List.length_singleton]
      omega

/-- **Unconditional sharp two-call bound**: for every valid two-call chain `P → P' → Q`
into `TreeIn Q` (flat or non-flat, at any rank), `Q.length + 9 ≤ 4 * P.length`. -/
theorem treeIn_two_calls_four {P P' Q : Pat} (v : Valid P)
    (u1 : Calc.Unary P P') (u2 : Calc.Unary P' Q) (t : TreeIn Q) :
    Q.length + 9 ≤ 4 * P.length := by
  have v' : Valid P' := raw_call_valid v (Joint.unary_step u1)
  have h1 := (treeIn_two_calls_mid_bound v u1 u2 t).2
  have h2 := treeIn_call_five t v' u2
  omega

/-- **Exact asymptotic sharpness of factor `4`**: for every `m`, the non-flat two-call family
`nfP m → nfM m → nfQ m` into `TreeIn` achieves `4 * P.length - Q.length = 51`. -/
theorem treeIn_two_calls_four_sharp (m : ℕ) :
    ∃ P P' Q : Pat, Valid P ∧ Calc.Unary P P' ∧ Calc.Unary P' Q ∧ TreeIn Q ∧
      P.length = 3 * m + 44 ∧ Q.length = 12 * m + 125 ∧ 4 * P.length - Q.length = 51 := by
  obtain ⟨lP, _, lQ, vP, _, _, tQ, u1, u2, _⟩ := nf_two_calls m
  exact ⟨nfP m, nfM m, nfQ m, vP, u1, u2, tQ, lP, lQ, by omega⟩

/-- **No multiplicative factor `< 4` holds for two calls into `TreeIn Q`**: for every `a < 4`
and additive constant `C`, there is a valid two-call chain `P → P' → Q` into `TreeIn Q` with
`a * P.length + C < Q.length`. -/
theorem treeIn_two_calls_not_factor_lt_four {a : ℕ} (ha : a < 4) (C : ℕ) :
    ∃ P P' Q : Pat, Valid P ∧ Calc.Unary P P' ∧ Calc.Unary P' Q ∧ TreeIn Q ∧
      a * P.length + C < Q.length := by
  obtain ⟨P, P', Q, vP, u1, u2, tQ, lP, lQ, _⟩ := treeIn_two_calls_four_sharp (C + 10)
  refine ⟨P, P', Q, vP, u1, u2, tQ, ?_⟩
  have ha3 : a ≤ 3 := by omega
  have hmul : a * P.length ≤ 3 * P.length := Nat.mul_le_mul_right P.length ha3
  omega

/-- Sharper two-call constant when the intermediate tape `P'` is `Linked` (`+ 15`). -/
theorem treeIn_two_calls_linked {P U' Q : Pat} (v : Valid P)
    (u1 : Calc.Unary P (stem ++ U')) (u2 : Calc.Unary (stem ++ U') Q)
    (t : TreeIn Q) (lk' : Linked U') (l6 : 6 ≤ (stem ++ U').length)
    (h6' : ∀ z ∈ stem ++ U', z.1.length ≤ 6) :
    Q.length + 15 ≤ 4 * P.length := by
  have v' : Valid (stem ++ U') := raw_call_valid v (Joint.unary_step u1)
  have h1 := linked_call_five lk' l6 v u1 h6'
  have h2 := treeIn_call_five t v' u2
  omega

/-- Sharper two-call constant when the intermediate tape `P'` is `FlatTape` and `P.dropLast` is
stable (`+ 17`). -/
theorem treeIn_two_calls_flat {P P' Q : Pat} (v : Valid P)
    (hs : LogicUnity.Lanes.AstraA2.Stable P.dropLast)
    (u1 : Calc.Unary P P') (u2 : Calc.Unary P' Q) (t : TreeIn Q) (fl' : FlatTape P') :
    Q.length + 17 ≤ 4 * P.length := by
  have v' : Valid P' := raw_call_valid v (Joint.unary_step u1)
  have h1 := call_bound fl' v hs u1
  have h2 := treeIn_call_five t v' u2
  have hq6 : 6 ≤ Q.length := Count.tree_least t
  omega

/-- If the first step of a two-call chain `P → P' → Q` into `TreeIn Q` is a deletion
(`P' = P.dropLast`), then `ThirdOn` (`6 + wN eC f.1 + 16 ≤ 3 * P.length`) holds for all `L ≥ 12`. -/
theorem treeIn_two_calls_del_first_third {f : NONote} (h : Att (.low f)) (big : 6 ≤ wN eC f.1)
    {P P' Q : Pat} (v : Valid P) (u1 : Calc.Unary P P') (u2 : Calc.Unary P' Q) (t : TreeIn Q)
    (r : HasRankRaw P (ε_ f.repr)) (hdel : P' = P.dropLast) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  have hrankQ : HasRankRaw Q (ε_ f.repr) :=
    calls_rank (eps_not_succ _) (.tail (.single u1) u2) r
  have a := (tapeS_good h).2.2.2 Q t hrankQ
  have v' : Valid P' := raw_call_valid v (Joint.unary_step u1)
  have h5 := treeIn_call_five t v' u2
  have hlen : P'.length = P.length - 1 := by rw [hdel, List.length_dropLast]
  omega

/-- If the second step of a two-call chain `P → P' → Q` into `TreeIn Q` is a deletion
(`Q = P'.dropLast`), then `ThirdOn` (`6 + wN eC f.1 + 16 ≤ 3 * P.length`) holds for all `L ≥ 23`. -/
theorem treeIn_two_calls_del_second_third {f : NONote} (h : Att (.low f)) (big : 17 ≤ wN eC f.1)
    {P P' Q : Pat} (v : Valid P) (u1 : Calc.Unary P P') (u2 : Calc.Unary P' Q) (t : TreeIn Q)
    (r : HasRankRaw P (ε_ f.repr)) (hdel : Q = P'.dropLast) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  have hrankQ : HasRankRaw Q (ε_ f.repr) :=
    calls_rank (eps_not_succ _) (.tail (.single u1) u2) r
  have a := (tapeS_good h).2.2.2 Q t hrankQ
  have hmid := (treeIn_two_calls_mid_bound v u1 u2 t).2
  have hlen : Q.length = P'.length - 1 := by rw [hdel, List.length_dropLast]
  omega

/-! ## Section 4: `L = 15` one-call obstruction — `NoHeadZero`, `readAt`, & `Shape.Lawful` barrier -/

section NoHeadZeroSec
variable {A B : Pat} {T : ℕ → Pat}

/-- Every 6-entry row of `A` starts with `0` (hence `< 3`). -/
def NoHeadZero (A : Pat) : Prop := ∀ q ∈ A, q.1.length = 6 → q.1.headD 0 = 0

theorem NoHeadZero.nil : NoHeadZero [] := fun _ h => by cases h
theorem NoHeadZero.app (h : NoHeadZero A) (k : NoHeadZero B) : NoHeadZero (A ++ B) := by
  intro q hq h6
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq h6
  · exact k q hq h6

theorem NoHeadZero.map (h : NoHeadZero A) {f : ℕ → ℕ} (hf : f 0 = 0) :
    NoHeadZero (A.map (mapRow f)) := by
  intro q hq h6
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have hr6 : r.1.length = 6 := by simpa [mapRow] using h6
  have hr0 := h r hr hr6
  cases hL : r.1 with
  | nil => simp [hL] at hr6
  | cons a rest =>
    rw [hL] at hr0
    simp only [List.headD_cons] at hr0
    subst hr0
    simp [mapRow, hL, hf]

theorem NoHeadZero.node (p i : ℕ) : NoHeadZero [nodeRow p i] := by
  intro q hq h6
  obtain rfl := List.mem_singleton.mp hq
  unfold nodeRow at h6 ⊢
  split at h6 <;> simp_all

theorem NoHeadZero.stub (j : ℕ) : NoHeadZero [BOGainMultiplication.stub j] := by
  intro q hq h6
  obtain rfl := List.mem_singleton.mp hq
  simp [BOGainMultiplication.stub] at h6

theorem NoHeadZero.eps (j : ℕ) : NoHeadZero (epsStep j) := by
  intro q hq h6
  simp only [epsStep, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact NoHeadZero.stub j _ (by simp) h6
  · exact NoHeadZero.node j (j + 1) _ (by simp) h6

private theorem jump_zero (p d : ℕ) : jump p d 0 = 0 := by
  unfold jump sh; simp

theorem NoHeadZero.placed (h : ∀ j, NoHeadZero (T j)) (k : NoHeadZero B) (j : ℕ) :
    NoHeadZero (Product.placed T B j) :=
  (h j).app (k.map (jump_zero _ _))

theorem NoHeadZero.close (h : NoHeadZero A) (k : NoHeadZero B) : NoHeadZero (closeAt A B) :=
  (h.app k).app (.node _ _)

theorem NoHeadZero.factor : NoHeadZero factorRows := by
  intro q hq h6
  revert q hq h6; decide

theorem NoHeadZero.pure (v : Valid (stem ++ A)) (p : RawNodeProjection.Pure (stem ++ A)) :
    NoHeadZero A := by
  intro r hr h6
  have e : RawNodeProjection.skeletal r = r := by
    obtain ⟨i, hi, q⟩ := List.mem_iff_getElem.mp (show r ∈ stem ++ A by simp [hr])
    have : ((stem ++ A).map RawNodeProjection.skeletal)[i]? = (stem ++ A)[i]? :=
      congrArg (fun L : Pat => L[i]?) p
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, q] at this
    exact Option.some.inj this
  unfold RawNodeProjection.skeletal at e
  dsimp only at e
  split at e
  next h =>
    rcases h with h | ⟨_, h⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have w := v.rows (stem.length + i) (by simp; omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at w
      have := w.own
      have : 3 ≤ stem.length := by decide
      omega
    · rw [h] at h6 ⊢; exact NoHeadZero.node (fromEnd r.1 3) (fromEnd r.1 2) _ (by simp) h6
  next => rw [← e] at h6 ⊢; exact NoHeadZero.node 0 (fromEnd r.1 2) _ (by simp) h6

theorem NoHeadZero.op (o : Op) (h : NoHeadZero A) (k : NoHeadZero B) :
    NoHeadZero (opRows o A B) := by
  cases o with
  | opn => exact h.app k
  | cls => exact h.close k
  | inn => exact (h.app k).close (.node _ _)

/-- Note: `Product.readAt j p k = ([3, 4, j, p, k, k + 1], 3)` is a second source (besides
`Shape.Kd.S`) of 6-entry `Form.upper` rows with `3 ≤ headD 0` and `step = 3` in the class. -/
theorem readAt_high_six (j p k : ℕ) :
    (Product.readAt j p k).1.length = 6 ∧
    3 ≤ (Product.readAt j p k).1.headD 0 ∧
    (Product.readAt j p k).2 = 3 := by
  simp [Product.readAt]

/-- In a `Shape.Lawful` tape `tape g n`, the ONLY 6-entry rows with `headD 0 ≠ 0` are
`Shape.Kd.S t z` rows. -/
theorem noHeadZero_lawful_no_S {g : ℕ → Kd} {n : ℕ}
    (hnoS : ∀ i, 1 ≤ i → i ≤ n → ∀ t z, g i ≠ .S t z) :
    NoHeadZero (Shape.tape g n) := by
  intro q hq h6
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi' := List.mem_range.mp hi
  revert h6
  cases e : g (i + 1) with
  | B =>
    intro h6; unfold Shape.row at h6 ⊢; rw [e] at h6 ⊢; dsimp only at h6 ⊢
    split at h6 <;> simp at h6
  | R => intro h6; unfold Shape.row at h6; rw [e] at h6; simp at h6
  | N a => intro _; unfold Shape.row; rw [e]; rfl
  | K b => intro h6; unfold Shape.row at h6; rw [e] at h6; simp at h6
  | F z => intro h6; unfold Shape.row at h6; rw [e] at h6; simp at h6
  | S t z => exact (hnoS (i + 1) (by omega) (by omega) t z e).elim
  | V => intro h6; unfold Shape.row at h6; rw [e] at h6; simp at h6

end NoHeadZeroSec

/-! ### Explicit `L = 15` `Shape.Lawful` + `Linked` barrier witness -/

/-- Shape function for the 15-row `Shape.Lawful`, `Linked` barrier witness at `L = 15`. -/
def l15g : ℕ → Kd
  | 1 => .B | 2 => .B | 3 => .R
  | 4 => .N 3 | 5 => .N 4 | 6 => .N 5 | 7 => .N 6 | 8 => .N 7 | 9 => .N 8
  | 10 => .K 9 | 11 => .F 10 | 12 => .S 10 11
  | 13 => .S 10 12 | 14 => .S 10 13 | 15 => .S 10 14
  | _ => .R

def l15Q : Pat := Shape.tape l15g 15
def l15P : Pat := Shape.tape l15g 9 ++ [([0, 1, 2, 8, 9, 10, 11], 3)]

private theorem l15g_good : Shape.Good l15g 16 := by
  intro i hi1 hi16
  interval_cases i
  · exact (law_B (show l15g 1 = .B from rfl)).mpr (by omega)
  · exact (law_B (show l15g 2 = .B from rfl)).mpr (by omega)
  · exact (law_R (show l15g 3 = .R from rfl)).mpr (by omega)
  · refine (law_N (show l15g 4 = .N 3 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_N (show l15g 5 = .N 4 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_N (show l15g 6 = .N 5 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_N (show l15g 7 = .N 6 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_N (show l15g 8 = .N 7 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_N (show l15g 9 = .N 8 from rfl)).mpr ⟨by omega, by omega,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_K (show l15g 10 = .K 9 from rfl)).mpr ⟨by omega, by omega,
      by simp [Nfs, l15g], fun j hj1 hj2 => by omega,
      fun _ h => by simp [l15g] at h, fun h => by omega⟩
  · refine (law_F (show l15g 11 = .F 10 from rfl)).mpr ⟨by omega, by omega,
      ⟨9, rfl, fun _ h => by simp [l15g] at h⟩, fun j hj1 hj2 => by omega⟩
  · refine (law_S (show l15g 12 = .S 10 11 from rfl)).mpr ⟨by omega, by omega, by omega,
      ⟨9, rfl, fun _ h => by simp [l15g] at h⟩,
      fun j hj1 hj2 => by interval_cases j; simp [pt, l15g],
      .here rfl,
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by simp [l15g] at h,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_S (show l15g 13 = .S 10 12 from rfl)).mpr ⟨by omega, by omega, by omega,
      ⟨9, rfl, fun _ h => by simp [l15g] at h⟩,
      fun j hj1 hj2 => by interval_cases j <;> simp [pt, l15g],
      .step (show link (l15g 12) = some 11 from rfl) (.here rfl),
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by omega,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_S (show l15g 14 = .S 10 13 from rfl)).mpr ⟨by omega, by omega, by omega,
      ⟨9, rfl, fun _ h => by simp [l15g] at h⟩,
      fun j hj1 hj2 => by interval_cases j <;> simp [pt, l15g],
      .step (show link (l15g 13) = some 12 from rfl)
        (.step (show link (l15g 12) = some 11 from rfl) (.here rfl)),
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by omega,
        fun j hj1 hj2 => by omega⟩⟩
  · refine (law_S (show l15g 15 = .S 10 14 from rfl)).mpr ⟨by omega, by omega, by omega,
      ⟨9, rfl, fun _ h => by simp [l15g] at h⟩,
      fun j hj1 hj2 => by interval_cases j <;> simp [pt, l15g],
      .step (show link (l15g 14) = some 13 from rfl)
        (.step (show link (l15g 13) = some 12 from rfl)
          (.step (show link (l15g 12) = some 11 from rfl) (.here rfl))),
      ⟨by decide, fun _ h => by simp [l15g] at h, fun _ _ h => by omega,
        fun j hj1 hj2 => by omega⟩⟩

private def l15P_list : Pat :=
  [ ([0, 1, 2], 1),
    ([0, 1, 2, 3], 1),
    ([0, 1, 2, 3, 4], 2),
    ([0, 1, 2, 3, 4, 5], 3),
    ([0, 1, 2, 4, 5, 6], 3),
    ([0, 1, 2, 5, 6, 7], 3),
    ([0, 1, 2, 6, 7, 8], 3),
    ([0, 1, 2, 7, 8, 9], 3),
    ([0, 1, 2, 8, 9, 10], 3),
    ([0, 1, 2, 8, 9, 10, 11], 3) ]

private theorem l15P_eq : l15P = l15P_list := rfl

private theorem l15P_valid : Valid l15P := by
  rw [l15P_eq]
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 10 := by simpa [l15P_list] using hi
  interval_cases i <;>
    (dsimp only [l15P_list, List.getElem_cons_succ, List.getElem_cons_zero]; clear hi hi';
      exact ⟨by simp [Increasing], by decide, by decide, by decide, by simp [StepAllowed]⟩)

private theorem l15Q_linked : Linked (l15Q.drop 3) := by
  intro q hq
  have hmem : q ∈ l15Q.drop 3 := hq
  simp only [l15Q, Shape.tape, l15g, Shape.row, pt, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .link (w := [3, 4, 5]) rfl (fun x hx => by simp at hx; omega)
  · exact .link (w := [4, 5, 6]) rfl (fun x hx => by simp at hx; omega)
  · exact .link (w := [5, 6, 7]) rfl (fun x hx => by simp at hx; omega)
  · exact .link (w := [6, 7, 8]) rfl (fun x hx => by simp at hx; omega)
  · exact .link (w := [7, 8, 9]) rfl (fun x hx => by simp at hx; omega)
  · exact .link (w := [8, 9, 10]) rfl (fun x hx => by simp at hx; omega)
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩
  · exact .upper ⟨fun x hx => by simp at hx; omega, by decide⟩

/-- **`L = 15` barrier theorem**: There exist a valid 10-row tape `l15P` and a 15-row
`Shape.Lawful`, `Linked`, all-rows-`≤ 6` tape `l15Q` such that `M l15P = some l15Q` and
`l15Q.length + 5 = 2 * l15P.length` (so `l15Q.length + 6 ≤ 2 * l15P.length` is FALSE).
Consequently, closing the `L = 15` one-call gap for `TreeIn Q` strictly requires the rank
or `famF`-reachability hypotheses, not row-shape / `Shape.Lawful` / `Linked` invariants alone. -/
theorem l15_lawful_witness :
    l15P.length = 10 ∧
    l15Q.length = 15 ∧
    Valid l15P ∧
    Shape.Lawful l15Q ∧
    (∀ z ∈ l15Q, z.1.length ≤ 6) ∧
    Linked (l15Q.drop 3) ∧
    M l15P = some l15Q ∧
    l15Q.length + 5 = 2 * l15P.length ∧
    ¬ (l15Q.length + 6 ≤ 2 * l15P.length) := by
  refine ⟨by decide, by decide, l15P_valid, ⟨l15g, 15, rfl, l15g_good⟩,
    by decide, l15Q_linked, by decide, by decide, by decide⟩

end LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls

#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.grows_eq_or_add_one_of_dropLast_le_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.grows_length_le_add_one_of_dropLast_le_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.M_eq_copied_of_le_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.linked_call_five
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_call_five
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_mid_bound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_four
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_four_sharp
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_not_factor_lt_four
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_linked
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_flat
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_del_first_third
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_del_second_third
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.NoHeadZero.pure
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.readAt_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.noHeadZero_lawful_no_S
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.l15_lawful_witness
