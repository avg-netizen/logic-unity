import LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean
import LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
import LogicUnity.CrossRepo.BOPathProductExponential

/-!
# CROSS-ROOT: tightened one-call bound (`Q.length + 5 ≤ 2 * P.length`) and exact `ThirdOn`
# lower bound for one call into `TreeIn Q`

We resolve the open one-call gap `14 ≤ L ≤ 21` (`8 ≤ wN eC f.1 ≤ 15`) left by
`GeminiCrossRootThirdCallSevenLean.third_one_call` (`L ≥ 22`):

1. **`M_eq_copied_of_le_six`**: When a unary call `M (C ++ [r]) = some Q` lands in a tape `Q`
   with all rows of length ≤ 6 (which holds for every `TreeIn Q` by `treeIn_le_six`), no
   completion fires anywhere in `copied (C ++ [r]) = some P₀`, so `Q = P₀` literally.
2. **`linked_call_five`** and **`treeIn_call_five`**: Every valid one-call predecessor `P` of
   a `Linked` tape `stem ++ U` of length ≥ 6 with all rows ≤ 6 (in particular, every `TreeIn Q`)
   satisfies `Q.length + 5 ≤ 2 * P.length` (improving `call_two` / `narrow_call_all` from `+ 3`
   to `+ 5`).
3. **`third_one_call_ge_14_ne_15`**: Unconditionally for all `TreeIn Q` (flat or not),
   `6 + wN eC f.1 + 16 ≤ 3 * P.length` holds for EVERY `L = 6 + wN eC f.1 ≥ 14` except possibly
   the single integer case `L = 15` (`wN eC f.1 = 9`, `P.length = 10`, `Q.length = 15`).
4. **`block_call_not_cutLo_four_top`**: At any epsilon rank `ε_ x`, the `cutLo r = 4,
   cutHi r = C.length + 1` boundary case is impossible because it forces `U = layer 0 U₀ U₀`
   (rank `a * a`) or `U = layer 1 U₀ U₀` (rank `a ^ a`) for `a > 1`, neither of which can equal
   an epsilon number (`mul_self_ne_epsilon`, `opow_self_ne_epsilon`).
5. **`block_call_six_or_high_six`** and **`third_one_call_of_no_high_six`**: At any epsilon
   rank `ε_ x`, the ONLY remaining obstruction to `Q.length + 6 ≤ 2 * P.length` (and to
   `6 + wN eC f.1 + 16 ≤ 3 * P.length` at `L = 15`) is `cutLo r = 2, cutHi r = C.length - 1`
   with `r = ([0, 1, 2, C.length - 1, C.length, C.length + 1, C.length + 2], 3)`, which places
   the 6-entry `Form.upper` row `([C.length - 1, C.length, C.length + 1, C.length + 2,
   C.length + 3, C.length + 4], 3)` inside `U`. Whenever `Q` has no 6-entry row with head ≥ 3,
   `6 + wN eC f.1 + 16 ≤ 3 * P.length` holds for ALL `L ≥ 14` (`8 ≤ wN eC f.1`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach RawOrderedCopy
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open LogicUnity.CrossRepo.GeminiCrossRootThirdCallSevenLean
open LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## Section 1: Exact equality `Q = P₀` when all rows of `Q` have length ≤ 6 -/

/-- If `M (C ++ [r]) = some Q` and every row of `Q` has length ≤ 6, then no `fullcomp` fires
anywhere in `copied (C ++ [r]) = some P₀`, so `Q = P₀` literally. -/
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

/-! ## Section 2: Structure of `stem` and `U[0]` in a valid `Linked` tape -/

private theorem stem_len : stem.length = 3 := by decide

private theorem linked_row_ge_four {U : Pat} (lk : Linked U) (vQ : Valid (stem ++ U))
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

/-- In any valid `Linked` tape `stem ++ U` with `U ≠ []`, `U[0]` is `([0, 1, 2, 3, 4, 5], 3)`. -/
theorem linked_first_row {U : Pat} (lk : Linked U) (vQ : Valid (stem ++ U)) (hU : 0 < U.length) :
    U[0] = ([0, 1, 2, 3, 4, 5], 3) := by
  have hmem : U[0] ∈ U := List.getElem_mem hU
  have w : RowAt 4 U[0] := by
    have := vQ.rows 3 (by simp; omega)
    simpa [stem_len] using this
  have hinc : U[0].1.Pairwise (· < ·) := w.increasing
  have hown : fromEnd U[0].1 2 = 4 := w.own
  have hnxt : fromEnd U[0].1 1 = 5 := w.next
  generalize hq : U[0] = q at hmem hinc hown hnxt ⊢
  cases lk q hmem with
  | upper k =>
    exfalso
    have h4 : 4 ≤ q.1.length := linked_row_ge_four lk vQ hmem
    have hhi : ∀ x ∈ q.1, 3 ≤ x := k.1
    have h0 : 0 < q.1.length := by omega
    have h1 : 1 < q.1.length := by omega
    have h2 : q.1.length - 2 < q.1.length := by omega
    have hlt01 : q.1[0] < q.1[1] := List.pairwise_iff_getElem.mp hinc 0 1 h0 h1 (by omega)
    have hlt12 : q.1[1] < q.1[q.1.length - 2] :=
      List.pairwise_iff_getElem.mp hinc 1 (q.1.length - 2) h1 h2 (by omega)
    have hge3 : 3 ≤ q.1[0] := hhi _ (List.getElem_mem h0)
    have hval2 : q.1[q.1.length - 2] = 4 := by
      rw [fromEnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at hown
      exact hown
    omega
  | @link ww kw _ =>
    have hlen : ww.length = 3 := kw
    match ww, hlen with
    | [a, b, c], _ =>
      simp only [List.cons_append, List.nil_append] at hinc hown hnxt ⊢
      have hpa := List.pairwise_cons.mp hinc
      have hpb := List.pairwise_cons.mp hpa.2
      have hpc := List.pairwise_cons.mp hpb.2
      have hpd := List.pairwise_cons.mp hpc.2
      have hpe := List.pairwise_cons.mp hpd.2
      have ha : 2 < a := hpc.1 a (by simp)
      have hab : a < b := hpd.1 b (by simp)
      have hbc : b < c := hpe.1 c (by simp)
      simp only [fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        List.getD_cons_succ, List.getD_cons_zero] at hown hnxt
      have : a = 3 := by omega
      subst this hown hnxt
      rfl

/-! ## Section 3: Tightened one-call bound `Q.length + 5 ≤ 2 * P.length` -/

private theorem linked_call_analyze {U P : Pat} (lk : Linked U) (l6 : 6 ≤ (stem ++ U).length)
    (v : Valid P) (u : Calc.Unary P (stem ++ U)) (h6 : ∀ z ∈ stem ++ U, z.1.length ≤ 6) :
    (stem ++ U).length + 6 ≤ 2 * P.length ∨
    ∃ C r I, P = C ++ [r] ∧ stem ++ U = C ++ I ∧
      3 ≤ C.length ∧ I.length = cutHi r - cutLo r ∧
      (∀ k y, I[k]? = some y → ∃ x, C[cutLo r - 1 + k]? = some x ∧ remap r x = some y) ∧
      ((cutLo r = 2 ∧ cutHi r = C.length - 1) ∨ (cutLo r = 4 ∧ cutHi r = C.length + 1)) := by
  have hb := v.base_len
  obtain ⟨C, r, rfl, _⟩ := snoc_of_get (D := P) (by omega)
  have vQ : Valid (stem ++ U) := raw_call_valid v (Joint.unary_step u)
  rcases unary_cases u with hP | ⟨m, P₀, cp⟩
  · left
    rw [hP] at l6 ⊢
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
  by_cases hlo5 : 5 ≤ cutLo r
  · left; omega
  by_cases hlo4 : cutLo r = 4
  · by_cases hhi : cutHi r = C.length + 1
    · right
      exact ⟨C, r, I, rfl, hQeq, hC3, lI, gI, .inr ⟨hlo4, hhi⟩⟩
    · left; omega
  by_cases hlo3 : cutLo r = 3
  · left
    have hIpos : 0 < I.length := by omega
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
    obtain ⟨ha_n, ha_hi | ⟨hhead0, ha_eq⟩⟩ := ha_lt (by omega)
    · rcases hc_up with ⟨_, rfl⟩ | ⟨_, _, _, hc_lt, _⟩
      · omega
      · obtain ⟨hc_n, _⟩ := hc_lt (by omega)
        omega
    · rcases hb_up with ⟨hlt, _⟩ | ⟨_, _, _, hb_lt, _⟩
      · omega
      · obtain ⟨_, hb_hi | ⟨h10, _⟩⟩ := hb_lt (by omega)
        · rcases hc_up with ⟨hlt, _⟩ | ⟨_, _, _, hc_lt, _⟩
          · omega
          · obtain ⟨hc_n, _⟩ := hc_lt (by omega)
            omega
        · omega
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
    have hab : a < b := (List.pairwise_cons.mp hinc).1 b (by simp)
    have ha_up := apEntry_up wR ha
    have hb_up := apEntry_up wR hb
    simp only [Prod.mk.eta] at ha_up hb_up
    rcases ha_up with ⟨_, rfl⟩ | ⟨_, _, _, ha_lt, _⟩
    · omega
    obtain ⟨_, ha_hi | ⟨_, ha_eq⟩⟩ := ha_lt (by omega)
    swap
    · omega
    rcases hb_up with ⟨_, rfl⟩ | ⟨_, _, _, hb_lt, _⟩
    · omega
    obtain ⟨hb_n, _⟩ := hb_lt (by omega)
    by_cases hhi : cutHi r = C.length - 1
    · right
      exact ⟨C, r, I, rfl, hQeq, hC3, lI, gI, .inl ⟨hlo2', hhi⟩⟩
    · left; omega

/-- **Tightened one-call bound for any `Linked` tape with rows of length ≤ 6**:
`Q.length + 5 ≤ 2 * P.length` (improving `call_two`'s `+ 3` to `+ 5`). -/
theorem linked_call_five {U P : Pat} (lk : Linked U) (l6 : 6 ≤ (stem ++ U).length)
    (v : Valid P) (u : Calc.Unary P (stem ++ U)) (h6 : ∀ z ∈ stem ++ U, z.1.length ≤ 6) :
    (stem ++ U).length + 5 ≤ 2 * P.length := by
  rcases linked_call_analyze lk l6 v u h6 with h | ⟨C, r, I, rfl, hQ, hC3, lI, _, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
  · omega
  · have hlenQ : (stem ++ U).length = C.length + I.length := by rw [hQ, List.length_append]
    have hlenP : (C ++ [r]).length = C.length + 1 := by simp
    omega
  · have hlenQ : (stem ++ U).length = C.length + I.length := by rw [hQ, List.length_append]
    have hlenP : (C ++ [r]).length = C.length + 1 := by simp
    omega

/-- **Unconditional tightened one-call bound for every tape in the recursive class `TreeIn Q`**:
`Q.length + 5 ≤ 2 * P.length` (improving `narrow_call_all` from `+ 3` to `+ 5`). -/
theorem treeIn_call_five {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q) :
    Q.length + 5 ≤ 2 * P.length := by
  have h6 := treeIn_le_six t
  have l6 : 6 ≤ Q.length := Count.tree_least t
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  exact linked_call_five (s.reads g).block.linked l6 v u h6

/-- **Unconditional `ThirdOn` exact one-call bound for EVERY `L = 6 + wN eC f.1 ≥ 14` except
possibly `L = 15` (`wN eC f.1 = 9`)**, closing `L = 14, 16, 17, 18, 19, 20, 21` and all `L ≥ 22`. -/
theorem third_one_call_ge_14_ne_15 {f : NONote} (h : Att (.low f))
    (big : 8 ≤ wN eC f.1) (hne : wN eC f.1 ≠ 9)
    {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := treeIn_call_five t v u
  omega

/-! ## Section 4: Eliminating `cutLo r = 4` at epsilon ranks via `Block.mul` and `Block.opow` -/

private theorem epsilon_isSuccLimit (x : O) : Order.IsSuccLimit (ε_ x) := by
  rw [← omega0_opow_epsilon x]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos x).ne'

/-- Every epsilon number is closed under ordinal multiplication. -/
theorem mul_lt_epsilon {x a b : O} (ha : a < ε_ x) (hb : b < ε_ x) : a * b < ε_ x := by
  have hlim := epsilon_isSuccLimit x
  have hlog : ∀ c : O, c < ε_ x → Order.succ (Ordinal.log ω c) < ε_ x := by
    intro c hc
    have hl : Ordinal.log ω c < ε_ x := by
      by_cases hc0 : c = 0
      · subst hc0; simp [epsilon_pos x]
      · by_contra hle
        have hge : ε_ x ≤ Ordinal.log ω c := not_lt.mp hle
        have h1 : ε_ x ≤ (ω : O) ^ Ordinal.log ω c := by
          rw [← omega0_opow_epsilon x]
          exact Ordinal.opow_le_opow_right (zero_lt_one.trans one_lt_omega0) hge
        exact not_le_of_gt hc (h1.trans (Ordinal.opow_log_le_self ω hc0))
    exact hlim.succ_lt hl
  have ha' : a < (ω : O) ^ Order.succ (Ordinal.log ω a) :=
    Ordinal.lt_opow_succ_log_self one_lt_omega0 a
  have hb' : b < (ω : O) ^ Order.succ (Ordinal.log ω b) :=
    Ordinal.lt_opow_succ_log_self one_lt_omega0 b
  have hmul : a * b ≤ (ω : O) ^ (Order.succ (Ordinal.log ω a) + Order.succ (Ordinal.log ω b)) := by
    rw [Ordinal.opow_add]
    exact mul_le_mul' ha'.le hb'.le
  have hsum : Order.succ (Ordinal.log ω a) + Order.succ (Ordinal.log ω b) < ε_ x := by
    rw [← omega0_opow_epsilon x]
    exact Ordinal.isPrincipal_add_omega0_opow (ε_ x)
      (by rw [omega0_opow_epsilon]; exact hlog a ha)
      (by rw [omega0_opow_epsilon]; exact hlog b hb)
  exact lt_of_le_of_lt hmul (by
    rw [← omega0_opow_epsilon x]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono hsum)

/-- Every epsilon number is closed under ordinal exponentiation. -/
theorem opow_lt_epsilon {x a b : O} (ha : a < ε_ x) (hb : b < ε_ x) : a ^ b < ε_ x := by
  have hlim := epsilon_isSuccLimit x
  have hla : Order.succ (Ordinal.log ω a) < ε_ x := by
    have hl : Ordinal.log ω a < ε_ x := by
      by_cases ha0 : a = 0
      · subst ha0; simp [epsilon_pos x]
      · by_contra hle
        have hge : ε_ x ≤ Ordinal.log ω a := not_lt.mp hle
        have h1 : ε_ x ≤ (ω : O) ^ Ordinal.log ω a := by
          rw [← omega0_opow_epsilon x]
          exact Ordinal.opow_le_opow_right (zero_lt_one.trans one_lt_omega0) hge
        exact not_le_of_gt ha (h1.trans (Ordinal.opow_log_le_self ω ha0))
    exact hlim.succ_lt hl
  have ha' : a < (ω : O) ^ Order.succ (Ordinal.log ω a) :=
    Ordinal.lt_opow_succ_log_self one_lt_omega0 a
  have hpow : a ^ b ≤ (ω : O) ^ (Order.succ (Ordinal.log ω a) * b) := by
    rw [Ordinal.opow_mul]
    exact Ordinal.opow_le_opow_left b ha'.le
  have hprod : Order.succ (Ordinal.log ω a) * b < ε_ x := mul_lt_epsilon hla hb
  exact lt_of_le_of_lt hpow (by
    rw [← omega0_opow_epsilon x]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono hprod)

theorem mul_self_ne_epsilon {x a : O} (ha : 1 < a) : a * a ≠ ε_ x := by
  intro heq
  have h2 : (1 : O) + 1 ≤ a := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt ha
  have hlt : a < a * a := calc
    a = a + 0 := (add_zero a).symm
    _ < a + a := (Ordinal.isNormal_add_right a).strictMono (zero_lt_one.trans ha)
    _ = a * (1 + 1) := by rw [mul_add, mul_one]
    _ ≤ a * a := mul_le_mul_right h2 a
  rw [heq] at hlt
  exact (mul_lt_epsilon hlt hlt).ne heq

theorem opow_self_ne_epsilon {x a : O} (ha : 1 < a) : a ^ a ≠ ε_ x := by
  intro heq
  have hlt : a < a ^ a := by
    simpa [Ordinal.opow_one] using (Ordinal.isNormal_opow ha).strictMono ha
  rw [heq] at hlt
  exact (opow_lt_epsilon hlt hlt).ne heq

private theorem remap_eq_mapRow_of_apEntry {r : Row × ℕ} {f : ℕ → ℕ} {x y : Row × ℕ}
    (hrem : remap r x = some y) (hf : ∀ a ∈ x.1, apEntry r.1 r.2 a = some (f a)) :
    y = mapRow f x := by
  obtain ⟨h2, hrel⟩ := remap_rel hrem
  rcases x with ⟨s, l⟩
  rcases y with ⟨t, l'⟩
  dsimp only at h2 hrel hf
  subst h2
  simp only [mapRow, Prod.mk.injEq, and_true]
  clear hrem
  induction hrel with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    have hb : b = f a := Option.some.inj (hab.symm.trans (hf a List.mem_cons_self))
    subst hb
    simp [ih (fun z hz => hf z (.tail _ hz))]

private theorem rowAt_entry_le {n : ℕ} {r : Row × ℕ} (w : RowAt n r) {x : ℕ} (hx : x ∈ r.1) :
    x ≤ n + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen : 0 < r.1.length := by omega
  have hlast : r.1[r.1.length - 1] = n + 1 := by
    have hnxt := w.next
    rw [fromEnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hnxt
    exact hnxt
  by_cases e : i = r.1.length - 1
  · subst e; exact hlast.le
  · exact (List.pairwise_iff_getElem.mp w.increasing i (r.1.length - 1) hi (by omega) (by omega)).le.trans hlast.le

/-- At an epsilon rank `ε_ x`, the `cutLo r = 4, cutHi r = C.length + 1` case is impossible:
it forces `U = layer 0 U₀ U₀` (rank `a * a`) or `U = layer 1 U₀ U₀` (rank `a ^ a`). -/
theorem block_call_not_cutLo_four_top {U C I : Pat} {r : Row × ℕ} {x : O}
    (bQ : Block U (ε_ x)) (v : Valid (C ++ [r])) (hQ : stem ++ U = C ++ I)
    (hC3 : 3 ≤ C.length) (hlo : cutLo r = 4) (hhi : cutHi r = C.length + 1)
    (lI : I.length = cutHi r - cutLo r)
    (gI : ∀ k y, I[k]? = some y → ∃ z, C[cutLo r - 1 + k]? = some z ∧ remap r z = some y)
    (hIpos : 0 < I.length) : False := by
  have wR : RowAt (C.length + 1) r := end_row v
  have hC4 : 4 ≤ C.length := by omega
  have hstem_pre : stem <+: C := by
    have : stem <+: C ++ I := hQ ▸ List.prefix_append stem U
    exact List.prefix_of_prefix_length_le this (List.prefix_append C I) (by rw [stem_len]; exact hC3)
  obtain ⟨U₀, hCeq⟩ := hstem_pre
  have hU₀_len : U₀.length = C.length - 3 := by
    have := congrArg List.length hCeq
    rw [List.length_append, stem_len] at this; omega
  have hUeq : U = U₀ ++ I := by
    have : stem ++ U = stem ++ (U₀ ++ I) := by rw [hQ, ← hCeq, List.append_assoc]
    exact List.append_cancel_left this
  have hIlen : I.length = U₀.length := by omega
  have hU₀_pos : 0 < U₀.length := by omega
  have hRootU₀ : Root (stem ++ U₀) :=
    bQ.root.reached (reach_pre bQ.root ⟨I, by rw [hUeq, List.append_assoc]⟩ (by simp; omega))
  obtain ⟨a, ha⟩ := hRootU₀.ranked
  have hBlkU₀ : Block U₀ a :=
    ⟨fun q hq => bQ.linked q (hUeq ▸ List.mem_append_left I hq), hRootU₀, ha⟩
  have ha1 : 1 < a := hBlkU₀.large hU₀_pos
  have hU₀_first : U₀[0] = ([0, 1, 2, 3, 4, 5], 3) :=
    linked_first_row hBlkU₀.linked hBlkU₀.root.valid hU₀_pos
  have hC3_get : C[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
    rw [← hCeq, List.getElem?_append_right (by rw [stem_len]), stem_len, Nat.sub_self,
      List.getElem?_eq_getElem hU₀_pos, hU₀_first]
  obtain ⟨t, l⟩ := r
  have hl_pos : 0 < l := wR.step_pos
  have hfit : l + 2 ≤ t.length := wR.step_fits
  have hstep : t.length ≤ 2 * l + 2 := by
    have := wR.step; simp only [StepAllowed] at this; omega
  have hl1 : l = 1 := by
    by_contra hne
    have hl2 : 2 ≤ l := by omega
    have hidx1 : t.length - (l + 1) < t.length - 2 := by omega
    have hlt := List.pairwise_iff_getElem.mp wR.increasing (t.length - (l + 1)) (t.length - 2)
      (by dsimp; omega) (by dsimp; omega) hidx1
    dsimp only at hlt
    have ehi : t[t.length - (l + 1)]'(by omega) = C.length + 1 := by
      dsimp only [cutHi, fromEnd] at hhi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hhi
      exact hhi
    have eown : t[t.length - 2]'(by omega) = C.length + 1 := by
      have hown0 : fromEnd t 2 = C.length + 1 := wR.own
      rw [fromEnd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hown0
      exact hown0
    omega
  subst hl1
  have htlen : t.length = 3 ∨ t.length = 4 := by omega
  have hrem0 : remap (t, 1) ([0, 1, 2, 3, 4, 5], 3) = some I[0] := by
    obtain ⟨z, hz, hrem⟩ := gI 0 I[0] (List.getElem?_eq_getElem hIpos)
    rw [hlo, show 4 - 1 + 0 = 3 by omega, hC3_get] at hz
    obtain rfl := Option.some.inj hz
    exact hrem
  have hap3 : ∃ y, apEntry t 1 3 = some y := by
    obtain ⟨_, hrel⟩ := remap_rel hrem0
    generalize hI0 : I[0].1 = L0 at hrel
    rcases hrel with _ | ⟨_, hrel⟩
    rcases hrel with _ | ⟨_, hrel⟩
    rcases hrel with _ | ⟨_, hrel⟩
    rcases hrel with _ | ⟨h3, _⟩
    exact ⟨_, h3⟩
  have hown : fromEnd t 2 = C.length + 1 := wR.own
  have hnxt : fromEnd t 1 = C.length + 2 := wR.next
  rcases htlen with ht3 | ht4
  · match t, ht3 with
    | [t0, t1, t2], _ =>
      simp only [cutLo, cutHi, fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] at hlo hhi hown hnxt
      subst hlo hown hnxt
      have hlo4 : cutLo ([4, C.length + 1, C.length + 2], 1) = 4 := rfl
      have hI_eq : I = relabel 0 U₀.length U₀ := by
        apply List.ext_getElem (by simp [relabel, hIlen])
        intro k hk1 hk2
        obtain ⟨z, hz, hrem⟩ := gI k I[k] (List.getElem?_eq_getElem hk1)
        rw [hlo4] at hz
        have hzU : z = U₀[k] := by
          rw [← hCeq, List.getElem?_append_right (by rw [stem_len]; omega), stem_len,
            show 4 - 1 + k - 3 = k by omega, List.getElem?_eq_getElem (by omega)] at hz
          exact (Option.some.inj hz).symm
        subst hzU
        have hz_le : ∀ z ∈ U₀[k].1, z ≤ C.length + 1 := by
          intro z hzmem
          have hlen3k : 3 + k < (stem ++ U₀).length := by rw [List.length_append, stem_len]; omega
          have hrow : RowAt (3 + k + 1) ((stem ++ U₀)[3 + k]'hlen3k) :=
            hBlkU₀.root.valid.rows (3 + k) hlen3k
          have heqU : (stem ++ U₀)[3 + k]'hlen3k = U₀[k] := by
            simp [List.getElem_append_right]
          rw [heqU] at hrow
          exact (rowAt_entry_le hrow hzmem).trans (by omega)
        have hrem' := remap_eq_mapRow_of_apEntry (f := jump 0 U₀.length) hrem (fun z hzmem => by
          have hle := hz_le z hzmem
          simp only [apEntry, fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd,
            Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, jump, sh]
          rw [if_neg (by omega)]
          by_cases h4 : z < 4
          · rw [if_pos h4]
            congr 1; split_ifs <;> omega
          · rw [if_neg h4, if_neg h4]
            congr 1; split_ifs <;> omega)
        simpa [relabel] using hrem'
      have hlayer : U = product U₀ U₀ := by rw [hUeq, hI_eq, ← layer_mul]; rfl
      have hmul := hBlkU₀.mul hBlkU₀
      rw [← hlayer] at hmul
      exact mul_self_ne_epsilon ha1 (hasRankRaw_unique hmul.rank bQ.rank)
  · match t, ht4 with
    | [t0, t1, t2, t3], _ =>
      simp only [cutLo, cutHi, fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd,
        Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ] at hlo hhi hown hnxt
      subst hlo hown hnxt
      have ht0_lt : t0 < 4 := (List.pairwise_cons.mp wR.increasing).1 4 (by simp)
      have ht0_eq : t0 = 3 := by
        by_contra hne
        obtain ⟨y, hy⟩ := hap3
        simp only [apEntry, fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd,
          Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons] at hy
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hy
        have hnotmem : (3 : ℕ) ∉ [t0, 4, C.length + 1, C.length + 2] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        rw [if_neg hnotmem] at hy
        cases hy
      subst ht0_eq
      have hlo4 : cutLo ([3, 4, C.length + 1, C.length + 2], 1) = 4 := rfl
      have hI_eq : I = relabel 1 U₀.length U₀ := by
        apply List.ext_getElem (by simp [relabel, hIlen])
        intro k hk1 hk2
        obtain ⟨z, hz, hrem⟩ := gI k I[k] (List.getElem?_eq_getElem hk1)
        rw [hlo4] at hz
        have hzU : z = U₀[k] := by
          rw [← hCeq, List.getElem?_append_right (by rw [stem_len]; omega), stem_len,
            show 4 - 1 + k - 3 = k by omega, List.getElem?_eq_getElem (by omega)] at hz
          exact (Option.some.inj hz).symm
        subst hzU
        have hz_le : ∀ z ∈ U₀[k].1, z ≤ C.length + 1 := by
          intro z hzmem
          have hlen3k : 3 + k < (stem ++ U₀).length := by rw [List.length_append, stem_len]; omega
          have hrow : RowAt (3 + k + 1) ((stem ++ U₀)[3 + k]'hlen3k) :=
            hBlkU₀.root.valid.rows (3 + k) hlen3k
          have heqU : (stem ++ U₀)[3 + k]'hlen3k = U₀[k] := by
            simp [List.getElem_append_right]
          rw [heqU] at hrow
          exact (rowAt_entry_le hrow hzmem).trans (by omega)
        have hrem' := remap_eq_mapRow_of_apEntry (f := jump 1 U₀.length) hrem (fun z hzmem => by
          have hle := hz_le z hzmem
          simp only [apEntry, fromEnd, List.length_cons, List.length_nil, Nat.reduceAdd,
            Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, jump, sh]
          rw [if_neg (by omega)]
          by_cases h3 : z < 3
          · rw [if_pos h3]
            congr 1; split_ifs <;> omega
          · rw [if_neg h3]
            by_cases e3 : z = 3
            · subst e3
              rw [if_pos (by omega), if_pos (by simp)]
              simp [Nat.min_eq_left hU₀_pos]
            · rw [if_neg (by omega)]
              congr 1; split_ifs <;> omega)
        simpa [relabel] using hrem'
      have hlayer : U = layer 1 U₀ U₀ := by rw [hUeq, hI_eq]; rfl
      have hpow := hBlkU₀.opow hBlkU₀ hU₀_pos
      rw [← hlayer] at hpow
      exact opow_self_ne_epsilon ha1 (hasRankRaw_unique hpow.rank bQ.rank)

/-! ## Section 5: Characterization of the single remaining obstruction (`cutLo r = 2`) -/

/-- At any epsilon rank `ε_ x`, a one-call predecessor `P` of a `Block U (ε_ x)` with rows ≤ 6
either satisfies the sharp `FlatTape`-strength bound `(stem ++ U).length + 6 ≤ 2 * P.length`,
or hits `cutLo r = 2, cutHi r = C.length - 1` (with `Q.length + 5 = 2 * P.length`), which when
`6 ≤ C.length` (e.g. `L = 15, P.length = 10`) places a 6-entry `Form.upper` row with step 3 and
head `C.length - 1 ≥ 3` inside `U`. -/
theorem block_call_six_or_high_six {U P : Pat} {x : O} (bQ : Block U (ε_ x))
    (l10 : 10 ≤ (stem ++ U).length) (v : Valid P) (u : Calc.Unary P (stem ++ U))
    (h6 : ∀ z ∈ stem ++ U, z.1.length ≤ 6) :
    (stem ++ U).length + 6 ≤ 2 * P.length ∨
    ((stem ++ U).length + 5 = 2 * P.length ∧
      ∃ q ∈ U, q.1.length = 6 ∧ 3 ≤ q.1.headD 0 ∧ q.2 = 3) := by
  rcases linked_call_analyze bQ.linked (by omega) v u h6 with
    h | ⟨C, r, I, rfl, hQ, hC3, lI, gI, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
  · exact .inl h
  · right
    have hlenQ : (stem ++ U).length = C.length + I.length := by rw [hQ, List.length_append]
    have hlenP : (C ++ [r]).length = C.length + 1 := by simp
    have hI3 : 3 ≤ I.length := by omega
    have hC6 : 6 ≤ C.length := by omega
    refine ⟨by omega, I[2], ?_, ?_, ?_, ?_⟩
    · have hget : (stem ++ U)[C.length + 2]? = some I[2] := by
        rw [hQ, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem (by omega)
      rw [List.getElem?_append_right (by rw [stem_len]; omega)] at hget
      exact List.mem_of_getElem? hget
    · have hC3_get : C[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
        have hUpos : 0 < U.length := by simp at l10; omega
        have hget : (stem ++ U)[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
          rw [List.getElem?_append_right (by rw [stem_len]), stem_len, Nat.sub_self,
            List.getElem?_eq_getElem hUpos, linked_first_row bQ.linked bQ.root.valid hUpos]
        rwa [hQ, List.getElem?_append_left (by omega)] at hget
      obtain ⟨z, hz, hrem⟩ := gI 2 I[2] (List.getElem?_eq_getElem (by omega))
      rw [hlo, show 2 - 1 + 2 = 3 by omega, hC3_get] at hz
      obtain rfl := Option.some.inj hz
      exact (remap_rel hrem).2.length_eq.symm
    · have hC3_get : C[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
        have hUpos : 0 < U.length := by simp at l10; omega
        have hget : (stem ++ U)[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
          rw [List.getElem?_append_right (by rw [stem_len]), stem_len, Nat.sub_self,
            List.getElem?_eq_getElem hUpos, linked_first_row bQ.linked bQ.root.valid hUpos]
        rwa [hQ, List.getElem?_append_left (by omega)] at hget
      obtain ⟨z, hz, hrem⟩ := gI 2 I[2] (List.getElem?_eq_getElem (by omega))
      rw [hlo, show 2 - 1 + 2 = 3 by omega, hC3_get] at hz
      obtain rfl := Option.some.inj hz
      obtain ⟨_, hrel⟩ := remap_rel hrem
      obtain ⟨a, l2, ha, _, hL2⟩ := List.forall₂_cons_left_iff.mp hrel
      have hI0 : I[0] ∈ U := by
        have hget : (stem ++ U)[C.length + 0]? = some I[0] := by
          rw [hQ, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact List.getElem?_eq_getElem (by omega)
        rw [List.getElem?_append_right (by rw [stem_len]; omega)] at hget
        exact List.mem_of_getElem? hget
      have hC1 : C[1]? = some ([0, 1, 2, 3], 1) := by
        have hstem : stem <+: C := List.prefix_of_prefix_length_le
          (hQ ▸ List.prefix_append stem U) (List.prefix_append C I) (by rw [stem_len]; exact hC3)
        exact pre_get hstem (by decide)
      obtain ⟨z0, hz0, hrem0⟩ := gI 0 I[0] (List.getElem?_eq_getElem (by omega))
      rw [hlo, show 2 - 1 + 0 = 1 by omega, hC1] at hz0
      obtain rfl := Option.some.inj hz0
      obtain ⟨_, hrel0⟩ := remap_rel hrem0
      have hlen0 : I[0].1.length = 4 := hrel0.length_eq.symm
      obtain ⟨a0, l0, ha0, _, hL0⟩ := List.forall₂_cons_left_iff.mp hrel0
      obtain rfl : a0 = a := Option.some.inj (ha0.symm.trans ha)
      have ha3 : 3 ≤ a0 := by
        generalize hq0 : I[0] = q0 at hI0 hlen0 hL0
        cases bQ.linked q0 hI0 with
        | upper k => exact k.1 a0 (by rw [hL0]; simp)
        | link kw _ => simp [kw] at hlen0
      rw [hL2]
      exact ha3
    · have hC3_get : C[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
        have hUpos : 0 < U.length := by simp at l10; omega
        have hget : (stem ++ U)[3]? = some ([0, 1, 2, 3, 4, 5], 3) := by
          rw [List.getElem?_append_right (by rw [stem_len]), stem_len, Nat.sub_self,
            List.getElem?_eq_getElem hUpos, linked_first_row bQ.linked bQ.root.valid hUpos]
        rwa [hQ, List.getElem?_append_left (by omega)] at hget
      obtain ⟨z, hz, hrem⟩ := gI 2 I[2] (List.getElem?_eq_getElem (by omega))
      rw [hlo, show 2 - 1 + 2 = 3 by omega, hC3_get] at hz
      obtain rfl := Option.some.inj hz
      exact (remap_rel hrem).1
  · exfalso
    have hlenQ : (stem ++ U).length = C.length + I.length := by rw [hQ, List.length_append]
    exact block_call_not_cutLo_four_top bQ v hQ hC3 hlo hhi lI gI (by omega)

/-- For every `L = 6 + wN eC f.1 ≥ 14` (including `L = 15`), if `Q = stem ++ U` has no 6-entry
`Form.upper` row with step 3 (which excludes only `Shape.Kd.S` rows from `pathBlock` leaves),
then `6 + wN eC f.1 + 16 ≤ 3 * P.length`. -/
theorem third_one_call_of_no_high_six {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1)
    {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr))
    (hnoS : ∀ q ∈ Q.drop 3, q.1.length = 6 → q.2 = 3 → q.1.headD 0 < 3) :
    6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  have hrankQ : HasRankRaw Q (ε_ f.repr) := calls_rank (eps_not_succ _) (.single u) r
  have a := (tapeS_good h).2.2.2 Q t hrankQ
  have h6 := treeIn_le_six t
  obtain ⟨U, rfl, s, rfl, g⟩ := t
  obtain ⟨D, g⟩ := Option.isSome_iff_exists.mp g
  have bQ0 := (s.reads g).block
  have hDrank : D.rank = ε_ f.repr := hasRankRaw_unique bQ0.rank hrankQ
  have bQ : Block s.rows (ε_ f.repr) := hDrank ▸ bQ0
  rcases block_call_six_or_high_six bQ (by omega) v u h6 with hle | ⟨_, q, hq, hq6, hq3, hqs⟩
  · omega
  · exfalso
    have hq' : q ∈ (stem ++ s.rows).drop 3 := by simpa [stem_len] using hq
    exact absurd (hnoS q hq' hq6 hqs) (by omega)

end LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact

#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.M_eq_copied_of_le_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.linked_first_row
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.linked_call_five
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.treeIn_call_five
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.third_one_call_ge_14_ne_15
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.block_call_not_cutLo_four_top
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.block_call_six_or_high_six
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdCallExact.third_one_call_of_no_high_six
