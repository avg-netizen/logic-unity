import LogicUnity.CrossRepo.RoadCrossRootUniqTwice

/-!
# CROSS-ROOT: lower bounds for unary-call paths to the recursive class (part 2, complete)

Resolves all three open sub-parts of item #15 (`BLOCKED-OPUS56.md` / `lower-bound-2`), extending
`RoadCrossRootUniqCalls` and `RoadCrossRootUniqTwice`:

1. **Unstable starts (`FlatTape Q` without `Stable P.dropLast`)**:
   `calls_bound_unstable`, `call_bound_unstable`, `calls_floor_unstable`, `calls_third_unstable`,
   and `call_floor_unstable` remove the `Stable P.dropLast` hypothesis completely from the
   unary-call lower bounds to flat class tapes.

2. **Two unary calls strictly beat one below `ω^ω`**:
   At `f_q = ω^q · 3 < ω^ω` (`q ≥ 1`), the recursive class needs `12 + 3q` rows; the valid, stable
   `OrdZ` tape `lowTwP q` of `14 + q` rows reaches a flat class tape `lowTwQ q` (length `18 + 3q`)
   of rank `ε_(ω^q · 3)` in two unary calls (`low_two_calls`), saving `2q - 2` rows over the
   shortest class tape for `q ≥ 2` (`low_two_save`). For `q ≥ 11`, `lowTwP q` strictly beats every
   valid tape (even unstable) that is one unary call away from any flat class tape of rank
   `ε_(ω^q · 3)`, and for all `q ≥ 1` it is within `4` rows of the universal multi-call lower bound
   (`low_two_beat_one`).

3. **Non-flat class tapes break the factor-3 bound (ratio → 4 in two unary calls)**:
   The infinite family `nfP m` (`m : ℕ`) of valid, stable `OrdZ` tapes of length `3m + 44`
   reaches a non-flat class tape `nfQ m` (`TreeIn (nfQ m)`) of length `12m + 125` in two unary
   calls (`nf_two_calls`). This violates `Q.length + 16 ≤ 3 * P.length` for every `m ≥ 0`,
   violates `Q.length ≤ 3 * P.length` for every `m ≥ 3`, and refutes every linear bound
   `Q.length ≤ 3 * P.length + C` on `TreeIn` (`nf_beats_factor_three`, `not_calls_bound_treeIn`,
   `not_factor_three_plus_const`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)
open LogicUnity.CrossRepo.RawStableSweep (M_stabilizes)
open scoped Ordinal

private abbrev O := Ordinal.{0}
open private copied_extends from LogicUnity.Lanes.AstraA2.Prefix

/-! ## Part 1: Removing `Stable P.dropLast` for `FlatTape Q` -/

/-- Every row of a flat tape has length at most 6. -/
theorem flat_row_len_le_six {Q : Pat} (f : FlatTape Q) {i : ℕ} {r : Row × ℕ}
    (h : Q[i]? = some r) : r.1.length ≤ 6 := by
  by_cases hi : i < 5
  · have hlen : (stem ++ firstTwo).length = 5 := by decide
    have hmem : r ∈ stem ++ firstTwo := by
      have hl : i < (stem ++ firstTwo).length := by omega
      have hget : (stem ++ firstTwo)[i]? = some (stem ++ firstTwo)[i] := List.getElem?_eq_getElem hl
      have eq := pre_get f.1 hget
      rw [h] at eq
      have hr : (stem ++ firstTwo)[i] = r := (Option.some.inj eq).symm
      rw [← hr]
      exact List.getElem_mem hl
    have hall : ∀ x ∈ stem ++ firstTwo, x.1.length ≤ 6 := by decide
    exact hall r hmem
  · rcases f.2 i r (by omega) h with ⟨s, _, _, rfl⟩ | rfl
    · simp [limRow]
    · simp [BOGainMultiplication.stub]

/-- `comp p (k + 1) T` leaves entries strictly before index `k` unchanged. -/
theorem comp_getElem?_lt (p : Pat) {k j : ℕ} (T : List ℕ) (hjk : j < k) :
    (comp p (k + 1) T)[j]? = p[j]? := by
  unfold comp
  simp only [Nat.add_sub_cancel]
  split_ifs with h0
  · rfl
  · cases hpk : p[k]? with
    | none => rfl
    | some sl =>
      have hk : k < p.length := (List.getElem?_eq_some_iff.mp hpk).1
      rw [List.getElem?_append_left (by simp [List.length_take]; omega)]
      rw [List.getElem?_append_left (by simp [List.length_take]; omega)]
      rw [List.getElem?_append_left (by simp [List.length_take]; omega)]
      rw [List.getElem?_take_of_lt hjk]

/-- `comp p (k + 1) T` preserves any prefix `C <+: p` when `C.length ≤ k`. -/
theorem comp_prefix_of_le {C p : Pat} {k : ℕ} (T : List ℕ) (hC : C <+: p) (hle : C.length ≤ k) :
    C <+: comp p (k + 1) T := by
  unfold comp
  simp only [Nat.add_sub_cancel]
  split_ifs with h0
  · exact hC
  · cases hpk : p[k]? with
    | none => exact hC
    | some sl =>
      have htake : C <+: p.take k := by
        obtain ⟨t, rfl⟩ := hC
        rw [List.take_append]
        exact ⟨t.take (k - C.length), by rw [List.take_of_length_le hle]⟩
      exact htake.trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..)))

/-- When `T` is nonempty and row `k` is suitable with `l + 2 ≤ s.length`, `comp p (k + 1) T`
places a row of length at least `7` at index `k + 1`. -/
theorem comp_nonempty_row_ge_seven {p : Pat} {k : ℕ} {s : Row} {l : ℕ} {T : List ℕ}
    (hpk : p[k]? = some (s, l)) (hs : suitable s = true) (hl : l + 2 ≤ s.length)
    (hT : T.length ≠ 0) :
    ∃ r, (comp p (k + 1) T)[k + 1]? = some r ∧ 7 ≤ r.1.length := by
  have hs5 : 5 ≤ s.length := by
    simp only [suitable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    omega
  have hk : k < p.length := (List.getElem?_eq_some_iff.mp hpk).1
  set Ts := T.insertionSort (· ≤ ·)
  have hu : Ts.length ≠ 0 := by
    simpa [Ts, List.length_insertionSort] using hT
  have hcomp : comp p (k + 1) T =
      p.take k
        ++ (List.range Ts.length).map (fun r =>
            (s.take l ++ Ts.take (r + 1) ++ (s.drop l).dropLast ++ List.range' (k + 2) (r + 1),
              l + r + 1))
        ++ [(s.take l ++ Ts ++ (s.drop l).dropLast ++ List.range' (k + 2) (Ts.length + 1), l + Ts.length)]
        ++ (p.drop (k + 1)).map (fun r => (r.1.map (fun x => if k + 1 < x then x + Ts.length else x), r.2)) := by
    unfold comp
    simp only [Nat.add_sub_cancel, hpk, hu, ↓reduceIte, Ts]
  rw [hcomp]
  have htk : (p.take k).length = k := List.length_take_of_le (by omega)
  by_cases hu1 : Ts.length = 1
  · refine ⟨(s.take l ++ Ts ++ (s.drop l).dropLast ++ List.range' (k + 2) (Ts.length + 1), l + Ts.length), ?_, ?_⟩
    · rw [List.getElem?_append_left (by simp [htk, hu1])]
      rw [List.getElem?_append_right (by simp [htk, hu1])]
      simp [htk, hu1]
    · simp only [List.length_append, List.length_take, List.length_dropLast, List.length_drop,
        List.length_range', hu1]
      omega
  · have hu2 : 2 ≤ Ts.length := by omega
    refine ⟨(s.take l ++ Ts.take 2 ++ (s.drop l).dropLast ++ List.range' (k + 2) 2, l + 1 + 1), ?_, ?_⟩
    · rw [List.getElem?_append_left (by simp [htk]; omega)]
      rw [List.getElem?_append_left (by simp [htk]; omega)]
      rw [List.getElem?_append_right (by simp [htk])]
      simp only [htk, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (show 1 < Ts.length by omega)]
      rfl
    · simp only [List.length_append, List.length_take, List.length_dropLast, List.length_drop,
        List.length_range']
      omega

/-- Folding `fullcomp` over a strictly decreasing list of suitable indices of a valid tape `q`
either preserves `C <+: out` or places a row of length `≥ 7` at some index `i ≤ C.length`. -/
theorem fold_fullcomp_dichotomy {C q : Pat} (vq : Valid q) :
    ∀ (ks : List ℕ) (acc : Pat),
      ks.Pairwise (· > ·) →
      (∀ k ∈ ks, k < q.length ∧ suitable (q.getD k ([], 0)).1 = true) →
      (∀ k ∈ ks, acc[k]? = q[k]?) →
      (C <+: acc ∨ ∃ i ≤ C.length, (∀ k ∈ ks, k < i) ∧ ∃ r, acc[i]? = some r ∧ 7 ≤ r.1.length) →
      let out := ks.foldl (fun a k => fullcomp a (k + 1)) acc
      C <+: out ∨ ∃ i ≤ C.length, ∃ r, out[i]? = some r ∧ 7 ≤ r.1.length
  | [], acc, _, _, _, h => by
    rcases h with h | ⟨i, hi, _, r, hr, h7⟩
    · exact .inl h
    · exact .inr ⟨i, hi, r, hr, h7⟩
  | k :: ks, acc, hpw, hks, heq, hinv => by
    simp only [List.foldl_cons]
    obtain ⟨hk_gt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hk_info := hks k (.head ks)
    have hq_k : q[k]? = some q[k] := List.getElem?_eq_getElem hk_info.1
    have hacc_k : acc[k]? = some q[k] := (heq k (.head ks)).trans hq_k
    have hsuit_k : suitable q[k].1 = true := by
      have := hk_info.2
      rwa [List.getD_eq_getElem _ _ hk_info.1] at this
    have hfit_k : q[k].2 + 2 ≤ q[k].1.length := (vq.rows k hk_info.1).step_fits
    set T := ((chainXs acc (q[k].1.getD (q[k].2 - 1) 0) (q[k].1.getD q[k].2 0)
        (q[k].1.getD q[k].2 0)).drop 1).dropLast
    have hfc : fullcomp acc (k + 1) = comp acc (k + 1) T := by
      unfold fullcomp
      simp only [Nat.add_sub_cancel, hacc_k, T]
    refine fold_fullcomp_dichotomy vq ks (fullcomp acc (k + 1)) hpw'
      (fun j hj => hks j (.tail k hj))
      (fun j hj => by
        rw [hfc, comp_getElem?_lt acc T (hk_gt j hj)]
        exact heq j (.tail k hj)) ?_
    by_cases hT : T.length = 0
    · have hsame : fullcomp acc (k + 1) = acc := by
        rw [hfc]; unfold comp
        have hTs : (T.insertionSort (· ≤ ·)).length = 0 := by rw [List.length_insertionSort]; exact hT
        simp [hTs]
      rw [hsame]
      rcases hinv with hC | ⟨i, hi, hlt, r, hr, h7⟩
      · exact .inl hC
      · exact .inr ⟨i, hi, fun j hj => hlt j (.tail k hj), r, hr, h7⟩
    · by_cases hkC : C.length ≤ k
      · rcases hinv with hC | ⟨i, hi, hlt, _⟩
        · exact .inl (by rw [hfc]; exact comp_prefix_of_le T hC hkC)
        · have := hlt k (.head ks); omega
      · obtain ⟨r, hr, h7⟩ := comp_nonempty_row_ge_seven hacc_k hsuit_k hfit_k hT
        refine .inr ⟨k + 1, by omega, fun j hj => by have := hk_gt j hj; omega, r, by rwa [hfc], h7⟩

/-- If `M P = some P'` on a valid tape `P`, then either `P.dropLast <+: P'` or `P'` has a row
of length at least `7` at some index `i ≤ P.dropLast.length`. -/
theorem M_extends_or_long {P P' : Pat} (v : Valid P) (m : M P = some P') :
    P.dropLast <+: P' ∨ ∃ i ≤ P.dropLast.length, ∃ r, P'[i]? = some r ∧ 7 ≤ r.1.length := by
  unfold M at m
  obtain ⟨q, cp, rfl⟩ := Option.map_eq_some_iff.mp m
  have vq : Valid q := copied_valid v cp
  have hpre : P.dropLast <+: q := copied_extends cp
  set ks := (List.range q.length).reverse.filter (fun k => suitable (q.getD k ([], 0)).1)
  have hpw : ks.Pairwise (· > ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  refine fold_fullcomp_dichotomy vq ks q hpw ?_ (fun _ _ => rfl) (.inl hpre)
  intro k hk
  simp only [ks, List.mem_filter, List.mem_reverse, List.mem_range] at hk
  exact hk

/-- **Unstable-start bound for any number of unary calls to a flat tape.**
Removes `Stable P.dropLast` completely from `calls_bound`. -/
theorem calls_bound_unstable {Q : Pat} (f : FlatTape Q) :
    ∀ {P : Pat}, Valid P → Relation.ReflTransGen Unary P Q →
      Q.length ≤ P.length + 1 ∨ Q.length + 6 ≤ 2 * P.length ∨ Q.length + 16 ≤ 3 * P.length := by
  intro P v h
  obtain ⟨N, hN⟩ := calls_of h
  clear h
  revert P
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P v hN
  cases hN with
  | here => left; omega
  | @step n P P' _ u h =>
    have hb := v.base_len
    obtain ⟨C, row, eP, _⟩ := snoc_of_get (D := P) (by omega)
    subst eP
    rcases unary_cases u with hP | ⟨m, _, _⟩
    · by_cases h2 : 2 ≤ C.length
      · have vC : Valid C :=
          RawBLPWellFormed.Valid.prefix v
            (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simp [base]; omega))
            (List.prefix_append ..)
        rw [hP] at h
        have res := ih n (by omega) vC h
        simp only [List.length_append, List.length_singleton]
        rcases res with k | k | k <;> omega
      · have e : base = C ++ [row] := v.starts.eq_of_length (by simp [base] at hb ⊢; omega)
        rw [← e] at u
        have hc : Raw.case base = .zero := by decide
        rcases u with ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', _⟩ <;> rw [hc] at e' <;> cases e'
    · have vP' := M_valid v m
      have sP' := M_stabilizes v m
      rcases M_extends_or_long v m with hpre | ⟨i, hi, r, hr, h7⟩
      · have sC : Stable (C ++ [row]).dropLast := stable_prefix vP' sP' hpre
        exact calls_bound f v sC (CallN.step u h).gen
      · set D := P'.take (i + 1)
        have hiP' : i < P'.length := (List.getElem?_eq_some_iff.mp hr).1
        have lD : D.length = i + 1 := List.length_take_of_le (by omega)
        have hpreD : D <+: P' := List.take_prefix (i + 1) P'
        have hi1 : 1 ≤ i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          have h0' : P'[0]? = some ([0, 1, 2], 1) :=
            pre_get vP'.starts (by decide)
          rw [h0'] at hr
          obtain rfl := Option.some.inj hr
          simp at h7
        have vD : Valid D :=
          RawBLPWellFormed.Valid.prefix vP'
            (List.prefix_of_prefix_length_le vP'.starts hpreD (by simp [base]; omega)) hpreD
        have sD : Stable D := stable_prefix vP' sP' hpreD
        have sD' : Stable D.dropLast := stable_prefix vD sD (List.dropLast_prefix D)
        have hnot : ¬ D <+: Q := by
          intro hDQ
          have hDi : D[i]? = some r := by
            have hget : D[i]? = some D[i] := List.getElem?_eq_getElem (by omega)
            have eq := pre_get hpreD hget
            rw [hr] at eq
            rw [hget, ← eq]
          have hQi : Q[i]? = some r := pre_get hDQ hDi
          have h6 := flat_row_len_le_six f hQi
          omega
        rcases h.stay sD hpreD with hDQ | ⟨k, _, hk⟩
        · exact absurd hDQ hnot
        · have res := calls_bound f vD sD' hk.gen
          have hle : D.length ≤ (C ++ [row]).length := by
            simp only [List.dropLast_concat, List.length_append, List.length_singleton] at hi ⊢
            omega
          rcases res with a | a | a <;> omega

/-- **Unstable-start bound for one unary call to a flat tape.**
Removes `Stable P.dropLast` completely from `call_bound`. -/
theorem call_bound_unstable {Q : Pat} (f : FlatTape Q) {P : Pat} (v : Valid P) (u : Unary P Q) :
    Q.length ≤ P.length ∨ Q.length + 6 ≤ 2 * P.length := by
  have hb := v.base_len
  obtain ⟨C, row, eP, _⟩ := snoc_of_get (D := P) (by omega)
  subst eP
  rcases unary_cases u with hP | ⟨m, _, _⟩
  · left; rw [hP]; simp
  · have vQ := M_valid v m
    have sQ := M_stabilizes v m
    rcases M_extends_or_long v m with hpre | ⟨i, _, r, hr, h7⟩
    · exact call_bound f v (stable_prefix vQ sQ hpre) u
    · exact absurd (flat_row_len_le_six f hr) (by omega)

/-- `calls_floor` without `Stable P.dropLast`. -/
theorem calls_floor_unstable {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P)
    (r : HasRankRaw P (ε_ f.repr)) (c : Relation.ReflTransGen Unary P Q) (t : TreeIn Q)
    (fl : FlatTape Q) :
    6 + wN eC f.1 ≤ P.length + 1 ∨ 6 + wN eC f.1 + 6 ≤ 2 * P.length ∨
      6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  have lo := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) c r)
  rcases calls_bound_unstable fl v c with k | k | k
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-- `calls_third` without `Stable P.dropLast`. -/
theorem calls_third_unstable {f : NONote} (h : Att (.low f)) (g : 8 ≤ wN eC f.1) {P Q : Pat}
    (v : Valid P) (r : HasRankRaw P (ε_ f.repr)) (c : Relation.ReflTransGen Unary P Q)
    (t : TreeIn Q) (fl : FlatTape Q) : 6 + wN eC f.1 + 16 ≤ 3 * P.length := by
  rcases calls_floor_unstable h v r c t fl with k | k | k <;> omega

/-- `call_floor` without `Stable P.dropLast`. -/
theorem call_floor_unstable {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P)
    (r : HasRankRaw P (ε_ f.repr)) (u : Unary P Q) (t : TreeIn Q) (fl : FlatTape Q) :
    6 + wN eC f.1 ≤ P.length ∨ 6 + wN eC f.1 + 6 ≤ 2 * P.length := by
  have lo := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  rcases call_bound_unstable fl v u with k | k
  · exact .inl (by omega)
  · exact .inr (by omega)

/-! ## Part 2: Below `ω^ω`, two unary calls strictly beat one -/

/-- `finE q` packaged as a normal-form ordinal notation. -/
def finEN (q : ℕ) : NONote := ⟨finE q, finE_nf q⟩

/-- `f_q = ω^q · 3 < ω^ω`. -/
def lowTwE (q : ℕ) : ONote := .oadd (finE q) 3 .zero

theorem lowTwE_nf (q : ℕ) : (lowTwE q).NF := @ONote.NF.oadd_zero _ 3 (finE_nf q)

def lowTwF (q : ℕ) : NONote := ⟨lowTwE q, lowTwE_nf q⟩

theorem lowTwF_repr (q : ℕ) : (lowTwF q).repr = (ω : O) ^ (q : O) * 3 := by
  change (lowTwE q).repr = _
  simp [lowTwE, ONote.repr, finE_repr]

theorem lowTwF_lt (q : ℕ) : (lowTwF q).repr < (ω : O) ^ (ω : O) := by
  rw [lowTwF_repr]
  have hlt : (ω : O) ^ (q : O) < (ω : O) ^ (ω : O) :=
    (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 q)
  have h3 : (3 : O) < ω := by exact_mod_cast natCast_lt_omega0 3
  calc (ω : O) ^ (q : O) * 3
      < (ω : O) ^ (q : O) * ω := mul_lt_mul_of_pos_left h3 (opow_pos _ omega0_pos)
    _ = (ω : O) ^ Order.succ (q : O) := (opow_succ _ _).symm
    _ ≤ (ω : O) ^ (ω : O) := opow_le_opow_right omega0_pos
        (Order.succ_le_of_lt (natCast_lt_omega0 q))

theorem lowTwF_att (q : ℕ) : Att (.low (lowTwF q)) := .inl (lowTwF_lt q)

theorem finE_ne_omega (q : ℕ) : finE q ≠ omegaNote.1 := by
  cases q with
  | zero => intro h; cases h
  | succ k =>
    intro h
    injection h with h1
    cases h1

theorem finEN_ne_omega (q : ℕ) : finEN q ≠ omegaNote := fun h =>
  finE_ne_omega q (congrArg Subtype.val h)

theorem zero_ne_omega : (0 : NONote) ≠ omegaNote := finEN_ne_omega 0

theorem lowTw_class_len (q : ℕ) : 6 + wN eC (lowTwF q).1 = 12 + 3 * q := by
  have he : eC (finE q) = q + 2 := by
    unfold eC
    rw [if_neg (finE_ne_omega q), ← nN_cut, cutW_fin, sibs_len]
    omega
  change 6 + (3 * eC (finE q) + 0) = 12 + 3 * q
  omega

/-- Target flat class tree for `ε_(ω^q · 3)` (`q ≥ 2`) reached by two unary calls from `lowTwP q`. -/
def lowTwQTr (q : ℕ) : Tr :=
  tP tA [(none, finEN q), (none, finEN 1), (none, finEN 1), (none, finEN q), (none, finEN 1), (none, finEN q)]

/-- Target flat class tape (`21 + 3q` rows). -/
def lowTwQ (q : ℕ) : Pat := stem ++ (lowTwQTr q).rows

/-- Rows 1 to 6 (`stem ++ [limRow 3 4, stub 5, limRow 5 6]`). -/
def lowH : Pat := stem ++ [limRow 3 4, BOGainMultiplication.stub 5, limRow 5 6]

/-- Short valid, stable tape (`16 + q` rows) reaching `lowTwQ q` in two unary calls. -/
def lowTwP (q : ℕ) : Pat :=
  lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
    ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
        BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
        BOGainMultiplication.stub (15 + q),
        ([3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q], 5)]

/-- Intermediate tape after Call 1 (`17 + 2q` rows). -/
def lowTwM (q : ℕ) : Pat :=
  lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
    ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
        BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
        BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)]
    ++ sibs (15 + q) (17 + q) q
    ++ [nodeCopy (11 + q) (12 + q) (16 + 2 * q)]

theorem lowTwP_len (q : ℕ) : (lowTwP q).length = 16 + q := by
  have hH : lowH.length = 6 := by decide
  simp only [lowTwP, List.length_append, List.length_cons, List.length_nil, hH, sibs_len]
  omega

theorem lowTwM_len (q : ℕ) : (lowTwM q).length = 17 + 2 * q := by
  have hH : lowH.length = 6 := by decide
  simp only [lowTwM, List.length_append, List.length_cons, List.length_nil, hH, sibs_len]
  omega

theorem rowsD_finE (q j : ℕ) (hj : 4 ≤ j) :
    rowsD (finE q) j = [BOGainMultiplication.stub j, limRow j (j + 1)] ++ sibs j (j + 2) q := by
  rw [rowsD, if_neg (finE_ne_omega q), Product.placed, cutW_fin]
  have ep : epsStep j = [BOGainMultiplication.stub j, limRow j (j + 1)] := by
    simp [epsStep, BOGainMultiplication.stub, nodeRow, limRow, show j ≠ 0 by omega]
  rw [ep]
  congr 1
  change relabel (j - 3) (j - 4 + 2) (sibs 3 4 q) = sibs j (j + 2) q
  rw [sibs_rel le_rfl]
  have j3 : jump (j - 3) (j - 4 + 2) 3 = j := by
    unfold jump; rw [if_pos rfl]; omega
  rw [j3]
  congr 1; omega

theorem rowsD_one (j : ℕ) (hj : 4 ≤ j) :
    rowsD (finE 1) j = [BOGainMultiplication.stub j, limRow j (j + 1), limRow j (j + 2)] := by
  simpa [sibs] using rowsD_finE 1 j hj

theorem tP_step_rows (U : Tr) (e : NONote) (he : e ≠ omegaNote) :
    (Tr.row .opn U .eps (letW .eps none e)).rows = U.rows ++ rowsD e.1 (slot U.rows) := by
  have he1 : e.1 ≠ omegaNote.1 := fun h => he (Subtype.ext h)
  simp only [Tr.rows, opRows, letW, Gen.Wd.den, rowsD, he1, ↓reduceIte]
  rfl

theorem lowTwQ_rowsDs (q : ℕ) :
    (lowTwQTr q).rows = rowsDs (Product.advance atomRows) [finE q, finE 1, finE 1, finE q, finE 1, finE q] := by
  unfold lowTwQTr
  simp only [tP, finEN_ne_omega, ↓reduceIte]
  rw [tP_step_rows _ (finEN q) (finEN_ne_omega q)]
  rw [tP_step_rows _ (finEN 1) (finEN_ne_omega 1)]
  rw [tP_step_rows _ (finEN q) (finEN_ne_omega q)]
  rw [tP_step_rows _ (finEN 1) (finEN_ne_omega 1)]
  rw [tP_step_rows _ (finEN 1) (finEN_ne_omega 1)]
  rw [tP_step_rows _ (finEN q) (finEN_ne_omega q)]
  have htA : tA.rows = Product.advance atomRows := by decide
  rw [htA]
  simp only [rowsDs, finEN, List.append_assoc]

theorem lowTwQ_rows (q : ℕ) :
    lowTwQ q =
      lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
        ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
            BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
            BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)]
        ++ sibs (15 + q) (17 + q) q
        ++ [BOGainMultiplication.stub (17 + 2 * q), limRow (17 + 2 * q) (18 + 2 * q), limRow (17 + 2 * q) (19 + 2 * q),
            BOGainMultiplication.stub (20 + 2 * q), limRow (20 + 2 * q) (21 + 2 * q)]
        ++ sibs (20 + 2 * q) (22 + 2 * q) q := by
  rw [lowTwQ, lowTwQ_rowsDs]
  simp only [rowsDs]
  have s0 : slot (Product.advance atomRows) = 7 := by decide
  have lA : (Product.advance atomRows).length = 3 := by decide
  rw [s0, rowsD_finE q 7 (by omega)]
  have e01 : (7 : ℕ) + 1 = 8 := rfl
  have e02 : (7 : ℕ) + 2 = 9 := rfl
  simp only [e01, e02]
  have s1 : slot (Product.advance atomRows ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)) = 9 + q := by
    rw [slot_eq]; simp only [List.length_append, List.length_cons, List.length_nil, lA, sibs_len]; omega
  rw [s1, rowsD_one (9 + q) (by omega), show 9 + q + 1 = 10 + q by omega, show 9 + q + 2 = 11 + q by omega]
  have s2 : slot (Product.advance atomRows ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q) ++
      [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q)]) = 12 + q := by
    rw [slot_eq]; simp only [List.length_append, List.length_cons, List.length_nil, lA, sibs_len]; omega
  rw [s2, rowsD_one (12 + q) (by omega), show 12 + q + 1 = 13 + q by omega, show 12 + q + 2 = 14 + q by omega]
  have s3 : slot (Product.advance atomRows ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q) ++
      [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q)] ++
      [BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q)]) = 15 + q := by
    rw [slot_eq]; simp only [List.length_append, List.length_cons, List.length_nil, lA, sibs_len]; omega
  rw [s3, rowsD_finE q (15 + q) (by omega), show 15 + q + 1 = 16 + q by omega, show 15 + q + 2 = 17 + q by omega]
  have s4 : slot (Product.advance atomRows ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q) ++
      [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q)] ++
      [BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q)] ++
      ([BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)] ++ sibs (15 + q) (17 + q) q)) = 17 + 2 * q := by
    rw [slot_eq]; simp only [List.length_append, List.length_cons, List.length_nil, lA, sibs_len]; omega
  rw [s4, rowsD_one (17 + 2 * q) (by omega), show 17 + 2 * q + 1 = 18 + 2 * q by omega, show 17 + 2 * q + 2 = 19 + 2 * q by omega]
  have s5 : slot (Product.advance atomRows ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q) ++
      [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q)] ++
      [BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q)] ++
      ([BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)] ++ sibs (15 + q) (17 + q) q) ++
      [BOGainMultiplication.stub (17 + 2 * q), limRow (17 + 2 * q) (18 + 2 * q), limRow (17 + 2 * q) (19 + 2 * q)]) = 20 + 2 * q := by
    rw [slot_eq]; simp only [List.length_append, List.length_cons, List.length_nil, lA, sibs_len]; omega
  rw [s5, rowsD_finE q (20 + 2 * q) (by omega), show 20 + 2 * q + 1 = 21 + 2 * q by omega,
    show 20 + 2 * q + 2 = 22 + 2 * q by omega]
  have hH : lowH = stem ++ Product.advance atomRows := by decide
  rw [hH]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem lowTwQ_len (q : ℕ) : (lowTwQ q).length = 21 + 3 * q := by
  have hH : lowH.length = 6 := by decide
  rw [lowTwQ_rows]
  simp only [List.length_append, List.length_cons, List.length_nil, hH, sibs_len]
  omega

/-- Adding `ω^q` (`q ≥ 2`) absorbs smaller `ω` terms, so `lowTwQTr q` has description `.low (lowTwF q)`. -/
theorem lowTwQTr_desc {q : ℕ} (hq : 2 ≤ q) :
    (lowTwQTr q).desc = some (.low (lowTwF q)) := by
  have hpos_fin : ∀ n : ℕ, 1 ≤ n → (0 : NONote) < finEN n := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      change ONote.zero < ONote.oadd .zero ⟨k + 1, by omega⟩ .zero
      exact ONote.lt_def.mpr (by simp [ONote.repr])
  have hstep : ∀ (U : Tr) (f : NONote) (e : NONote),
      U.desc = some (.low f) → e ≠ omegaNote → (0 : NONote) < e →
      (Tr.row .opn U .eps (letW .eps none e)).desc =
        some (.low (f + noteOf [(none, e)])) := by
    intro U f e hU he hpos
    have hinc : (letW .eps none e).inc (.low f) none = some [(none, e)] := by
      simp [letW, Gen.Wd.inc, Sp.key, smallG_cutW, absorbS]
    have hfin : (letW .eps none e).fin none = true := by
      simp [letW, Gen.Wd.fin, Sp.key, sameS]
    simp [Tr.desc, hU, Sp.key, hinc, hfin, finS, opAmt, Gen.Desc.add, hpos]
  unfold lowTwQTr
  simp only [tP, finEN_ne_omega, ↓reduceIte]
  have htA : tA.desc = some (.low 0) := rfl
  have h1p : (0 : NONote) < finEN 1 := hpos_fin 1 le_rfl
  have hqp : (0 : NONote) < finEN q := hpos_fin q (by omega)
  rw [hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _
    htA (finEN_ne_omega q) hqp) (finEN_ne_omega 1) h1p) (finEN_ne_omega 1) h1p)
    (finEN_ne_omega q) hqp) (finEN_ne_omega 1) h1p) (finEN_ne_omega q) hqp]
  congr 2
  apply Subtype.ext
  apply ONote.repr_inj.mp
  have hadd_r : ∀ a b : NONote, (a + b).repr = a.repr + b.repr := fun a b => ONote.repr_add a.1 b.1
  have hn : ∀ e : NONote, (noteOf [(none, e)]).repr = (ω : O) ^ e.repr := by
    intro e
    change (ONote.oadd e.1 1 .zero).repr = _
    simp [ONote.repr]; rfl
  have h0r : (0 : NONote).repr = 0 := rfl
  have h1r : (finEN 1).repr = (1 : O) := (finE_repr 1 : (finEN 1).repr = ((1 : ℕ) : O)).trans Nat.cast_one
  have hqr : (finEN q).repr = (q : O) := finE_repr q
  have hwlt : (ω : O) < (ω : O) ^ (q : O) := by
    calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one _).symm
      _ < (ω : O) ^ (q : O) := (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast (show 1 < q by omega))
  have hadd1 : (ω : O) + (ω : O) ^ (q : O) = (ω : O) ^ (q : O) := add_omega0_opow hwlt
  have h2wlt : (ω : O) + (ω : O) < (ω : O) ^ (q : O) :=
    isPrincipal_add_omega0_opow (q : O) hwlt hwlt
  have hadd2 : ((ω : O) + (ω : O)) + (ω : O) ^ (q : O) = (ω : O) ^ (q : O) := add_omega0_opow h2wlt
  change ((((((0 : NONote) + noteOf [(none, finEN q)]) + noteOf [(none, finEN 1)]) + noteOf [(none, finEN 1)]) +
      noteOf [(none, finEN q)]) + noteOf [(none, finEN 1)] +
      noteOf [(none, finEN q)]).repr = (lowTwF q).repr
  simp only [hadd_r, hn, h0r, h1r, hqr, opow_one, zero_add, lowTwF_repr]
  rw [add_assoc ((ω : O) ^ (q : O)) (ω : O) (ω : O)]
  rw [add_assoc ((ω : O) ^ (q : O)) ((ω : O) + (ω : O)) ((ω : O) ^ (q : O)), hadd2]
  rw [add_assoc ((ω : O) ^ (q : O) + (ω : O) ^ (q : O)) (ω : O) ((ω : O) ^ (q : O)), hadd1]
  rw [show (3 : O) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]

theorem lowTwQ_treeIn {q : ℕ} (hq : 2 ≤ q) : TreeIn (lowTwQ q) :=
  ⟨(lowTwQTr q).rows, rfl, lowTwQTr q, rfl, by rw [lowTwQTr_desc hq]; rfl⟩

theorem lowTwQ_flat {q : ℕ} (hq : 2 ≤ q) : FlatTape (lowTwQ q) := by
  have b := ((lowTwQTr q).reads (lowTwQTr_desc hq)).block
  have hpre : stem ++ firstTwo <+: lowTwQ q := by
    rw [lowTwQ_rows]
    refine ⟨[limRow 5 6] ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
      ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
          BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
          BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)]
      ++ sibs (15 + q) (17 + q) q
      ++ [BOGainMultiplication.stub (17 + 2 * q), limRow (17 + 2 * q) (18 + 2 * q), limRow (17 + 2 * q) (19 + 2 * q),
          BOGainMultiplication.stub (20 + 2 * q), limRow (20 + 2 * q) (21 + 2 * q)]
      ++ sibs (20 + 2 * q) (22 + 2 * q) q, ?_⟩
    have hH : lowH = stem ++ firstTwo ++ [limRow 5 6] := by decide
    rw [hH]; simp only [List.append_assoc]
  refine flat_of b.root.valid ((List.prefix_append_right_inj _).mp hpre) ?_
  rw [lowTwQ_rowsDs]
  refine rowsDs_flat _ _ (by decide) ?_ (by decide)
  intro x m
  rw [show (Product.advance atomRows).drop 2 = [limRow 5 6] by decide] at m
  exact .inl ⟨5, 6, le_rfl, List.mem_singleton.mp m⟩

/-- Second call: `copied (lowTwM q) = some (lowTwQ q)`. -/
theorem lowTw_second (q : ℕ) (v : Valid (lowTwQ q)) :
    Valid (lowTwM q).dropLast ∧ copied (lowTwM q) = some (lowTwQ q) := by
  set H := lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
    ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q)]
  set B := [BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
            BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)]
    ++ sibs (15 + q) (17 + q) q
  have hH_len : H.length = 11 + q := by
    have hl : lowH.length = 6 := by decide
    simp only [H, List.length_append, List.length_cons, List.length_nil, hl, sibs_len]; omega
  have hB_len : B.length = q + 5 := by
    simp only [B, List.length_append, List.length_cons, List.length_nil, sibs_len]; omega
  have him : B.map (mapRow (moveAt (11 + q) (12 + q) (12 + q) (q + 5))) =
      [BOGainMultiplication.stub (17 + 2 * q), limRow (17 + 2 * q) (18 + 2 * q), limRow (17 + 2 * q) (19 + 2 * q),
       BOGainMultiplication.stub (20 + 2 * q), limRow (20 + 2 * q) (21 + 2 * q)]
      ++ sibs (20 + 2 * q) (22 + 2 * q) q := by
    simp only [B, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · simp only [BOGainMultiplication.stub, limRow, mapRow, moveAt, List.map_cons, List.map_nil,
        List.cons.injEq, Prod.mk.injEq, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        split_ifs <;> omega
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, limRow, mapRow, moveAt, List.map_cons, List.map_nil,
        List.cons.injEq, Prod.mk.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  have hQ : lowTwQ q = H ++ B ++ B.map (mapRow (moveAt (11 + q) (12 + q) (12 + q) (q + 5))) := by
    rw [lowTwQ_rows, him]
    simp only [H, B, List.append_assoc, List.cons_append, List.nil_append]
  have hM : lowTwM q = H ++ B ++ [nodeCopy (11 + q) (12 + q) (16 + 2 * q)] := by
    simp only [lowTwM, H, B, List.append_assoc, List.cons_append, List.nil_append]
  have w : Valid (H ++ B) := valid_head (hQ ▸ v) (by simp only [List.length_append]; omega)
  refine ⟨by rw [hM, List.dropLast_concat]; exact w, ?_⟩
  have c := node_copy (H := H) (B := B) (s := 11 + q) w (by omega) (by omega) (by omega) (by
    intro r m x hx
    rw [hH_len]
    simp only [B, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    · simp only [BOGainMultiplication.stub, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [BOGainMultiplication.stub, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · obtain ⟨i, _, rfl⟩ := mem_sibs m
      simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
  rw [hB_len, show H.length + 1 = 12 + q by omega,
    show (H ++ B).length = 16 + 2 * q by rw [List.length_append]; omega] at c
  rw [hQ, ← c, hM]

/-- First call: `Valid (lowTwP q) ∧ copied (lowTwP q) = some (lowTwM q)`. -/
theorem lowTw_first (q : ℕ) (v : Valid (lowTwM q)) :
    Valid (lowTwP q) ∧ copied (lowTwP q) = some (lowTwM q) := by
  set H := lowH ++ [BOGainMultiplication.stub 7]
  set B := [limRow 7 8] ++ sibs 7 9 q ++ [BOGainMultiplication.stub (9 + q)]
  set K := [limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
            BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
            BOGainMultiplication.stub (15 + q)]
  have hH_len : H.length = 7 := by decide
  have hB_len : B.length = q + 2 := by
    simp only [B, List.length_append, List.length_cons, List.length_nil, sibs_len]; omega
  have hK_len : K.length = 6 := rfl
  let φ : ℕ → ℕ := fun x =>
    if x < 3 then x else if x = 3 then 11 + q else if x = 4 then 12 + q
    else if x < 8 then 15 + q else x + (8 + q)
  have him : B.map (mapRow φ) =
      [limRow (15 + q) (16 + q)] ++ sibs (15 + q) (17 + q) q
        ++ [nodeCopy (11 + q) (12 + q) (16 + 2 * q)] := by
    simp only [B, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · simp only [limRow, mapRow, φ, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
      · unfold sibs
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, limRow, mapRow, φ, List.map_cons, List.map_nil,
          List.cons.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · simp only [BOGainMultiplication.stub, nodeCopy, mapRow, φ, List.map_cons, List.map_nil,
        List.cons.injEq, Prod.mk.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  have hM : lowTwM q = H ++ B ++ K ++ B.map (mapRow φ) := by
    rw [him]
    simp only [lowTwM, H, B, K, List.append_assoc, List.cons_append, List.nil_append]
  have hP : lowTwP q = H ++ B ++ K ++ [([3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q], 5)] := by
    simp only [lowTwP, H, B, K, List.append_assoc, List.cons_append, List.nil_append]
  have w : Valid (H ++ B ++ K) := valid_head (hM ▸ v) (by simp only [List.length_append]; omega)
  have lW : (H ++ B ++ K).length = 15 + q := by simp only [List.length_append]; omega
  have at' : RowAt ((H ++ B ++ K).length + 1)
      (([3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q], 5) : Row × ℕ) := by
    rw [lW]
    refine ⟨?_, show 3 ≤ 10 by decide, ?_, ?_,
      .inr (.inr ⟨show 4 < 10 by decide, show 10 % 2 = 0 by decide, .inl (show 2 * 5 = 10 by decide)⟩)⟩
    · simp [Increasing, List.pairwise_cons]; omega
    · change 16 + q = _; omega
    · change 17 + q = _; omega
  refine ⟨by rw [hP]; exact RawBLPWellFormed.valid_snoc w at', ?_⟩
  rw [hP, hM]
  refine copy_at (by omega) (by omega) (show 7 ≤ 10 by decide) (by rw [hH_len]; rfl)
    (by rw [List.length_append, hH_len, hB_len]; change 10 + q = _; omega) ?_
  have c1 : fromEnd [3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q] (5 + 1) = 10 + q := rfl
  have c2 : fromEnd [3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q] (5 + 2) = 8 := rfl
  have c3 : fromEnd [3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q] 2 = 16 + q := rfl
  have key : ∀ x, x ≤ 10 + q → (x < 5 ∨ x = 7 ∨ 8 ≤ x) →
      apEntry [3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q] 5 x = some (φ x) := by
    intro x hx o
    unfold apEntry
    rw [c1, c2, c3, if_neg (by omega)]
    simp only [List.headD_cons, φ]
    by_cases h3 : x < 3
    · rw [if_pos h3, if_pos h3]
    rw [if_neg h3, if_neg h3]
    by_cases h8 : x < 8
    · rw [if_pos h8]
      rcases (show x = 3 ∨ x = 4 ∨ x = 7 by omega) with rfl | rfl | rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
    · rw [if_neg h8, if_neg (by omega), if_neg (by omega), if_neg h8]; congr 1; omega
  intro r m x hx
  simp only [B, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (rfl | m) | rfl
  · simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact key x (by omega) (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_sibs m
    simp only [limRow, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact key x (by omega) (by omega)
  · simp only [BOGainMultiplication.stub, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact key x (by omega) (by omega)

/-- **Two unary calls below `ω^ω` (`f_q = ω^q · 3`, `q ≥ 2`).**
The recursive class needs `12 + 3q` rows; the valid, stable tape `lowTwP q` (`16 + q` rows) reaches
the flat class tape `lowTwQ q` (`21 + 3q` rows) of rank `ε_(ω^q · 3)` in two unary calls. -/
theorem low_two_calls {q : ℕ} (hq : 2 ≤ q) :
    6 + wN eC (lowTwF q).1 = 12 + 3 * q ∧
    (lowTwP q).length = 16 + q ∧ Unary (lowTwP q) (lowTwM q) ∧
    (lowTwM q).length = 17 + 2 * q ∧ Unary (lowTwM q) (lowTwQ q) ∧
    TreeIn (lowTwQ q) ∧ FlatTape (lowTwQ q) ∧
    OrdZ (lowTwP q) ∧ Stable (lowTwP q) ∧ HasRankRaw (lowTwP q) (ε_ (lowTwF q).repr) ∧ Valid (lowTwP q) ∧
    Stable (lowTwM q) ∧ HasRankRaw (lowTwM q) (ε_ (lowTwF q).repr) ∧ Valid (lowTwM q) := by
  have htr : TreeIn (lowTwQ q) := lowTwQ_treeIn hq
  have hfl : FlatTape (lowTwQ q) := lowTwQ_flat hq
  have b := ((lowTwQTr q).reads (lowTwQTr_desc hq)).block
  have rQ : HasRankRaw (lowTwQ q) (ε_ (lowTwF q).repr) := b.rank
  have sQ : Stable (lowTwQ q) := b.root.stable
  have vQ : Valid (lowTwQ q) := b.root.valid
  have oQ : OrdZ (lowTwQ q) := OrdZ.base ⟨lowTwQTr q, rfl, by rw [lowTwQTr_desc hq]; rfl⟩
  obtain ⟨w2, c2⟩ := lowTw_second q vQ
  set Z := (lowTwM q).dropLast
  have eM : lowTwM q = Z ++ [nodeCopy (11 + q) (12 + q) (16 + 2 * q)] := by
    have hM0 : lowTwM q =
        (lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
          ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
              BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
              BOGainMultiplication.stub (15 + q), limRow (15 + q) (16 + q)]
          ++ sibs (15 + q) (17 + q) q) ++ [nodeCopy (11 + q) (12 + q) (16 + 2 * q)] := rfl
    change lowTwM q = (lowTwM q).dropLast ++ _
    conv_rhs => rw [hM0, List.dropLast_concat]
    exact hM0
  have lZ : Z.length = 16 + 2 * q := by
    have := lowTwM_len q; rw [eM, List.length_append, List.length_singleton] at this; omega
  have pre : ∃ W, lowTwQ q = Z ++ W := by
    have p := copied_extends c2
    rw [eM, List.dropLast_concat] at p
    obtain ⟨W, hW⟩ := p; exact ⟨W, hW.symm⟩
  obtain ⟨W, hW⟩ := pre
  have cW := c2
  rw [hW, eM] at cW
  have at2 : RowAt (Z.length + 1) (nodeCopy (11 + q) (12 + q) (16 + 2 * q)) := by
    rw [lZ]
    refine ⟨?_, show 3 ≤ 4 by decide, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    simp [nodeCopy, Increasing, List.pairwise_cons]; omega
  obtain ⟨oM, sM, rM, vM⟩ :=
    call_back (hW ▸ oQ) (hW ▸ sQ) (hW ▸ rQ) w2 at2 (show 3 ≤ 11 + q by omega)
      (by simp [suitable, nodeCopy]) cW
  have uM : Unary (lowTwM q) (lowTwQ q) := .inr (.inl ⟨by
    rw [eM]; exact high_case w2 (show 3 ≤ 11 + q by omega) (by rw [cW]; exact Option.some_ne_none _),
    stable_M vQ sQ c2⟩)
  rw [← eM] at oM sM rM vM
  obtain ⟨vP, c1⟩ := lowTw_first q vM
  set Y := (lowTwP q).dropLast
  have eP : lowTwP q = Y ++ [([3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q], 5)] := by
    have hP0 : lowTwP q =
        (lowH ++ ([BOGainMultiplication.stub 7, limRow 7 8] ++ sibs 7 9 q)
          ++ [BOGainMultiplication.stub (9 + q), limRow (9 + q) (10 + q), limRow (9 + q) (11 + q),
              BOGainMultiplication.stub (12 + q), limRow (12 + q) (13 + q), limRow (12 + q) (14 + q),
              BOGainMultiplication.stub (15 + q)])
          ++ [([3, 4, 7, 8, 10 + q, 11 + q, 12 + q, 15 + q, 16 + q, 17 + q], 5)] := by
      simp only [lowTwP, List.append_assoc, List.cons_append, List.nil_append]
    change lowTwP q = (lowTwP q).dropLast ++ _
    conv_rhs => rw [hP0, List.dropLast_concat]
    exact hP0
  have pY : Y <+: lowTwM q := by
    have p := copied_extends c1
    rwa [eP, List.dropLast_concat] at p
  have lY : Y.length = 15 + q := by
    have := lowTwP_len q; rw [eP, List.length_append, List.length_singleton] at this; omega
  have vY : Valid Y :=
    RawBLPWellFormed.Valid.prefix vM
      (List.prefix_of_prefix_length_le vM.starts pY (by simp [base]; omega)) pY
  have uP : Unary (lowTwP q) (lowTwM q) := .inr (.inl ⟨by
    rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP, c1]; exact Option.some_ne_none _),
    stable_M vM sM c1⟩)
  have sY : Stable Y := stable_prefix vM sM pY
  refine ⟨lowTw_class_len q, lowTwP_len q, uP, lowTwM_len q, uM, htr, hfl, .back oM vP uP, ?_,
    .trans ?_ ?_ rM, vP, sM, rM, vM⟩
  · rw [eP]; exact stable_append_unsuitable sY (by simp [suitable])
  · rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP, c1]; exact Option.some_ne_none _)
  · exact stable_M vM sM c1

/-- **Below `ω^ω`, two unary calls save `2q - 4` rows over the shortest class tape (`q ≥ 3`).** -/
theorem low_two_save {q : ℕ} (hq : 3 ≤ q) : Saves (lowTwF q) (2 * q - 4) := by
  obtain ⟨L, l, _, _, _, _, _, o, s, r, _⟩ := low_two_calls (show 2 ≤ q by omega)
  refine .of (lowTwF_att q) (by omega) o s r ?_
  rw [l, (tapeS_good (lowTwF_att q)).2.2.1, L]; omega

/-- **Below `ω^ω`, two unary calls strictly beat every 1-call tape (`q ≥ 15`, even unstable)**
and stay within `6` rows of the universal multi-call lower bound for all `q ≥ 2`. -/
theorem low_two_beat_one {q : ℕ} (hq : 2 ≤ q) {P Q : Pat} (v : Valid P)
    (r : HasRankRaw P (ε_ (lowTwF q).repr)) (t : TreeIn Q) (f : FlatTape Q) :
    (15 ≤ q → Unary P Q → (lowTwP q).length < P.length) ∧
    (Relation.ReflTransGen Unary P Q → (lowTwP q).length ≤ P.length + 6) := by
  have L := lowTw_class_len q
  have l := lowTwP_len q
  refine ⟨fun hq15 u => ?_, fun c => ?_⟩
  · rcases call_floor_unstable (lowTwF_att q) v r u t f with k | k <;> omega
  · have := calls_third_unstable (lowTwF_att q) (by omega) v r c t f
    omega


/-! ## Part 3: Non-flat class tapes break the factor-3 lower bound -/

/-- The seed pure tree `tE .seed` and its level-0 inscribed step `s0 = Sp.ins 0 p0 p0`. -/
def nfP0 : Tr := tE .seed
def nfS0 : Sp := Sp.ins 0 nfP0 nfP0
def nfEps1 : Gen.Wd := Gen.Wd.sm .eps [limRow 3 4] 0
def nfS0sm : Gen.Wd := Gen.Wd.sm nfS0 [limRow 3 4] 0

/-- `m + 1` copies of `nfEps1` (`placed epsStep [limRow 3 4]`, 3 rows each). -/
def nfEps1N : ℕ → Gen.Wd
  | 0 => nfEps1
  | m + 1 => .cat nfEps1 (nfEps1N m)

/-- First stage tree `tA ++ nfEps1N m ++ nfS0sm ++ nfS0sm` (pure). -/
def nfU1 (m : ℕ) : Tr :=
  Tr.row .opn (Tr.row .opn tA .eps (nfEps1N m)) nfS0 (.cat nfS0sm nfS0sm)

/-- Intermediate pure tree `nfU1 m ++ nfEps1N m ++ nfS0sm`. -/
def nfU (m : ℕ) : Tr :=
  Tr.row .opn (Tr.row .opn (nfU1 m) .eps (nfEps1N m)) nfS0 nfS0sm

/-- Target non-flat class tree `nfU m ++ placed epsStep (nfU m)`. -/
def nfQTr (m : ℕ) : Tr :=
  Tr.row .opn (nfU m) .eps (.put .eps (nfU m))

/-- The target non-flat class tape (`12m + 125` rows). -/
def nfQ (m : ℕ) : Pat := stem ++ (nfQTr m).rows

/-- The starting valid, stable tape (`3m + 44` rows). -/
def nfP (m : ℕ) : Pat :=
  stem ++ (nfU1 m).rows ++ [([5, 6, 7, 30 + 3 * m, 3 * m + 44, 3 * m + 45], 2)]

/-- The intermediate tape after Call 1 (`6m + 66` rows), ending in `back (6m+64) (6m+66)`. -/
def nfM (m : ℕ) : Pat :=
  stem ++ (nfU m).rows ++
    [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65),
      back (6 * m + 64) (6 * m + 66)]

theorem nfEps1_den {j : ℕ} (hj : 4 ≤ j) :
    nfEps1.den j = [BOGainMultiplication.stub j, limRow j (j + 1), limRow j (j + 2)] := by
  have hj0 : j ≠ 0 := by omega
  simp only [nfEps1, Gen.Wd.den, Sp.step, Product.placed, epsStep, nodeRow, hj0, ↓reduceIte,
    relabel, List.map_cons, List.map_nil, mapRow, limRow, jump, sh, List.cons_append,
    List.nil_append, List.length_cons, List.length_nil, List.cons.injEq, Prod.mk.injEq,
    and_true, true_and]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simp; omega

theorem nfEps1N_len : ∀ (m j : ℕ), ((nfEps1N m).den j).length = 3 * (m + 1)
  | 0, j => by
    simp [nfEps1N, nfEps1, Gen.Wd.den, Sp.step, Product.placed, epsStep, relabel]
  | m + 1, j => by
    simp only [nfEps1N, Gen.Wd.den, two, List.length_append, nfEps1N_len m]
    have h0 : (nfEps1.den j).length = 3 := by
      simp [nfEps1, Gen.Wd.den, Sp.step, Product.placed, epsStep, relabel]
    omega

theorem nfS0_len (j : ℕ) : (nfS0.step j).length = 16 := by
  rw [nfS0, Gen.step_len]
  decide

theorem nfS0sm_len (j : ℕ) : (nfS0sm.den j).length = 17 := by
  simp only [nfS0sm, Gen.Wd.den, Product.placed, List.length_append, nfS0_len, relabel_len]
  rfl

theorem nfU1_len (m : ℕ) : (nfU1 m).rows.length = 3 * m + 40 := by
  simp only [nfU1, Tr.rows, opRows, Gen.Wd.den, two, List.length_append, nfEps1N_len, nfS0sm_len]
  have htA : tA.rows.length = 3 := by decide
  omega

theorem nfU_len (m : ℕ) : (nfU m).rows.length = 6 * m + 60 := by
  simp only [nfU, Tr.rows, opRows, List.length_append, nfU1_len, nfEps1N_len, nfS0sm_len]
  omega

theorem nfQ_len (m : ℕ) : (nfQ m).length = 12 * m + 125 := by
  simp only [nfQ, nfQTr, Tr.rows, opRows, Gen.Wd.den, Sp.step, Product.placed, List.length_append,
    nfU_len, relabel_len]
  have hstem : stem.length = 3 := by decide
  have heps : ∀ j, (epsStep j).length = 2 := fun _ => rfl
  rw [hstem, heps]
  omega

theorem nfP_len (m : ℕ) : (nfP m).length = 3 * m + 44 := by
  simp only [nfP, List.length_append, List.length_singleton, nfU1_len]
  have hstem : stem.length = 3 := by decide
  omega

theorem nfM_len (m : ℕ) : (nfM m).length = 6 * m + 66 := by
  simp only [nfM, List.length_append, List.length_cons, List.length_nil, nfU_len]
  have hstem : stem.length = 3 := by decide
  omega

/-- `nfEps1N m` has increment `List.replicate (m + 1) (none, nOne)` for every `D` and ends in `.eps`. -/
theorem nfEps1N_inc (D : Gen.Desc) : ∀ m,
    (nfEps1N m).inc D none = some (List.replicate (m + 1) (none, nOne)) ∧
      (nfEps1N m).fin none = true
  | 0 => by
    have hsm : smallG 0 [limRow 3 4] = some nOne := by decide
    refine ⟨?_, rfl⟩
    simp [nfEps1N, nfEps1, Gen.Wd.inc, Sp.key, hsm, absorbS]
  | m + 1 => by
    obtain ⟨hc, hfin⟩ := nfEps1N_inc D m
    have hsm : smallG 0 [limRow 3 4] = some nOne := by decide
    have h1 : nfEps1.inc D none = some [(none, nOne)] := by
      simp [nfEps1, Gen.Wd.inc, Sp.key, hsm, absorbS]
    refine ⟨?_, by simp [nfEps1N, Gen.Wd.fin, hfin]⟩
    simp only [nfEps1N, Gen.Wd.inc, h1, hc, Option.bind_some, Option.map_some]
    congr 1

theorem nfS0_key : nfS0.key = some (some (0, .seed, .seed)) := rfl

theorem low_add_rep_one : ∀ (k : ℕ) (f : NONote),
    ∃ f', (Gen.Desc.low f).add (List.replicate k ((none : Option Expr), nOne)) = .low f'
  | 0, f => ⟨f + noteOf [], rfl⟩
  | k + 1, f => ⟨f + noteOf ((none, nOne) :: List.replicate k (none, nOne)), rfl⟩

/-- `nfU1 m` has pure description `pureD (.move 0 .seed .seed [(none, nOne), (none, nOne)])`. -/
theorem nfU1_desc (m : ℕ) :
    (nfU1 m).desc = some (pureD (.move 0 .seed .seed [(none, nOne), (none, nOne)])) := by
  have htA : tA.desc = some (.low 0) := rfl
  obtain ⟨hc, hfin⟩ := nfEps1N_inc (.low 0) m
  have hpos : (0 : NONote) < nOne := by decide
  have hstep1 : (Tr.row .opn tA .eps (nfEps1N m)).desc =
      some ((Gen.Desc.low 0).add (List.replicate (m + 1) ((none : Option Expr), nOne))) := by
    simp [Tr.desc, htA, Sp.key, hc, hfin, finS, opAmt, hpos]
  obtain ⟨f, hf⟩ := low_add_rep_one (m + 1) 0
  rw [hf] at hstep1
  have hsm : smallG 0 [limRow 3 4] = some nOne := by decide
  have hsk : sameK (0, Expr.seed, Expr.seed) (0, Expr.seed, Expr.seed) = true := by decide
  have hk : absorbS (.low f) (some (0, .seed, .seed)) (some (0, .seed, .seed)) [(none, nOne)] =
      some [(none, nOne)] := by
    simp [absorbS, absorb, hsk]
  have hcnf : cnfAdd [(none, nOne)] [(none, nOne)] = [(none, nOne), (none, nOne)] := rfl
  have hinc : (Gen.Wd.cat nfS0sm nfS0sm).inc (.low f) (some (0, .seed, .seed)) =
      some [(none, nOne), (none, nOne)] := by
    simp [Gen.Wd.inc, nfS0sm, nfS0_key, hsm, hk, hcnf]
  have hfin2 : (Gen.Wd.cat nfS0sm nfS0sm).fin (some (0, .seed, .seed)) = true := by
    simp [Gen.Wd.fin, nfS0sm, nfS0_key, sameS, hsk]
  have hfin3 : finish .opn 0 .seed .seed (.low f) [(none, nOne), (none, nOne)] =
      some (pureD (.move 0 .seed .seed [(none, nOne), (none, nOne)])) := rfl
  rw [nfU1, Tr.desc, hstep1]
  simp [nfS0_key, hinc, hfin2, finS, hfin3]

/-- `nfU m` has pure description `pureD (.move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)])`. -/
theorem nfU_desc (m : ℕ) :
    (nfU m).desc = some (pureD (.move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)])) := by
  set w1 : Expr := .move 0 .seed .seed [(none, nOne), (none, nOne)]
  have hu1 : (nfU1 m).desc = some (pureD w1) := nfU1_desc m
  obtain ⟨hc, hfin⟩ := nfEps1N_inc (pureD w1) m
  have hpos : (0 : NONote) < nOne := by decide
  have hstep1 : (Tr.row .opn (nfU1 m) .eps (nfEps1N m)).desc =
      some ((pureD w1).add (List.replicate (m + 1) ((none : Option Expr), nOne))) := by
    simp [Tr.desc, hu1, Sp.key, hc, hfin, finS, opAmt, hpos]
  have hadd : (pureD w1).add (List.replicate (m + 1) ((none : Option Expr), nOne)) =
      .idx ((some w1, 0) :: List.replicate (m + 1) ((none : Option Expr), nOne)) := by
    simp [pureD, Gen.Desc.add, cnfAdd, cnfAddOnto, List.replicate_succ, cmpOptExp, cmpHead]
  rw [hadd] at hstep1
  have hsm : smallG 0 [limRow 3 4] = some nOne := by decide
  have hsk : sameK (0, Expr.seed, Expr.seed) (0, Expr.seed, Expr.seed) = true := by decide
  have hk : absorbS (.idx ((some w1, 0) :: List.replicate (m + 1) ((none : Option Expr), nOne)))
      (some (0, .seed, .seed)) (some (0, .seed, .seed)) [(none, nOne)] = some [(none, nOne)] := by
    simp [absorbS, absorb, hsk]
  have hinc : nfS0sm.inc (.idx ((some w1, 0) :: List.replicate (m + 1) ((none : Option Expr), nOne)))
      (some (0, .seed, .seed)) = some [(none, nOne)] := by
    simp [Gen.Wd.inc, nfS0sm, nfS0_key, hsm, hk]
  have hfin2 : nfS0sm.fin (some (0, .seed, .seed)) = true := by
    simp [Gen.Wd.fin, nfS0sm, nfS0_key, sameS, hsk]
  have hidx : idxDS 0 .seed .seed
      (.idx ((some w1, 0) :: List.replicate (m + 1) ((none : Option Expr), nOne))) =
      [(none, nOne), (none, nOne)] := rfl
  have hfin3 : finish .opn 0 .seed .seed
      (.idx ((some w1, 0) :: List.replicate (m + 1) ((none : Option Expr), nOne))) [(none, nOne)] =
      some (pureD (.move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)])) := by
    unfold finish
    rw [hidx]
    rfl
  rw [nfU, Tr.desc, hstep1]
  simp [nfS0_key, hinc, hfin2, finS, hfin3]

/-- `nfQTr m` is a described tree, so `nfQ m` is in the recursive class (`TreeIn (nfQ m)`). -/
theorem nfQTr_desc (m : ℕ) :
    (nfQTr m).desc =
      let w2 : Expr := .move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)]
      some ((pureD w2).add [(some w2, 0)]) := by
  set w2 : Expr := .move 0 .seed .seed [(none, nOne), (none, nOne), (none, nOne)]
  have hu : (nfU m).desc = some (pureD w2) := nfU_desc m
  simp [nfQTr, Tr.desc, hu, Sp.key, Gen.Wd.inc, Gen.Wd.fin, asExpr_pure, absorbS, finS, opAmt, sameS]

theorem nfQ_treeIn (m : ℕ) : TreeIn (nfQ m) :=
  ⟨(nfQTr m).rows, rfl, nfQTr m, rfl, by rw [nfQTr_desc]; rfl⟩

/-- Every entry in any row of a valid tape `P` is at most `P.length + 1`. -/
private theorem valid_entry_le_len {P : Pat} (v : Valid P) {r : Row × ℕ} (hr : r ∈ P)
    {x : ℕ} (hx : x ∈ r.1) : x ≤ P.length + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hrow := v.rows i hi
  have hinc := hrow.increasing
  have hnt := hrow.nontrivial
  have hlast : P[i].1[P[i].1.length - 1]'(by omega) = i + 2 := by
    have hnext := hrow.next
    have heq : fromEnd P[i].1 1 = P[i].1[P[i].1.length - 1]'(by omega) := by
      simp only [fromEnd, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    omega
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hle : P[i].1[k] ≤ P[i].1[P[i].1.length - 1]'(by omega) := by
    by_cases hkeq : k = P[i].1.length - 1
    · subst hkeq; exact le_rfl
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hinc k (P[i].1.length - 1) hk (by omega) (by omega))
  omega

/-- Second call: `nfM m → nfQ m` via `back (6m+64) (6m+66)`. -/
theorem nf_second (m : ℕ) :
    Valid (nfQ m) ∧ Stable (nfQ m) ∧ Valid (nfM m) ∧ Stable (nfM m) ∧
      copied (nfM m) = some (nfQ m) ∧ Unary (nfM m) (nfQ m) := by
  have hreads := (nfQTr m).reads (nfQTr_desc m)
  have vQ : Valid (nfQ m) := hreads.block.root.valid
  have sQ : Stable (nfQ m) := hreads.block.root.stable
  have hslotU : slot (nfU m).rows = 6 * m + 64 := by
    rw [slot_eq, nfU_len]; omega
  have hQeq : nfQ m = stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)] ++
      relabel (6 * m + 61) (6 * m + 62) (nfU m).rows := by
    simp only [nfQ, nfQTr, Tr.rows, opRows, Gen.Wd.den, Sp.step, Product.placed, epsStep,
      hslotU, List.append_assoc, List.cons_append, List.nil_append]
    simp only [nodeRow, show 6 * m + 64 ≠ 0 by omega, ↓reduceIte,
      BOGainMultiplication.stub, limRow, List.length_cons, List.length_nil]
    have h1 : 6 * m + 64 + 1 = 6 * m + 65 := by omega
    have h2 : 6 * m + 64 - 3 = 6 * m + 61 := by omega
    have h3 : 6 * m + 64 - 4 + 2 = 6 * m + 62 := by omega
    rw [h1, h2, h3]
  have hprefLen : (stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)]).length =
      6 * m + 65 := by
    simp only [List.length_append, List.length_cons, List.length_nil, nfU_len,
      show stem.length = 3 by decide]
    omega
  have vPref : Valid (stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)]) := by
    exact valid_head (hQeq ▸ vQ) (by rw [hprefLen]; omega)
  have sPref : Stable (stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)]) :=
    stable_prefix vQ sQ (by rw [hQeq]; exact List.prefix_append _ _)
  have vStemU : Valid (stem ++ (nfU m).rows) := by
    refine valid_head vPref ?_
    simp only [List.length_append, show stem.length = 3 by decide]; omega
  have hBackAt : RowAt ((stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)]).length + 1)
      (back (6 * m + 64) (6 * m + 66)) := by
    rw [hprefLen]
    refine ⟨?_, show 3 ≤ 5 by decide, ?_, ?_, by simp [back, StepAllowed]⟩
    · simp [back, Increasing, List.pairwise_cons]
    · change 6 * m + 66 = _; omega
    · change 6 * m + 67 = _; omega
  have hMeq : nfM m = stem ++ (nfU m).rows ++
      [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)] ++
      [back (6 * m + 64) (6 * m + 66)] := by
    simp only [nfM, List.append_assoc, List.cons_append, List.nil_append]
  have sM : Stable (nfM m) := by
    intro tail r hr hs
    rw [hMeq] at hr ⊢
    rcases List.mem_append.mp hr with hr | hr
    · rw [List.append_assoc]
      exact sPref ([back (6 * m + 64) (6 * m + 66)] ++ tail) r hr hs
    · obtain rfl := List.mem_singleton.mp hr
      set full : Pat := stem ++ (nfU m).rows ++
          [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)] ++
          [back (6 * m + 64) (6 * m + 66)] ++ tail
      have hidx : full.getD (6 * m + 63) ([], 0) = BOGainMultiplication.stub (6 * m + 64) := by
        have hlen1 : (stem ++ (nfU m).rows).length = 6 * m + 63 := by
          simp only [List.length_append, show stem.length = 3 by decide, nfU_len]; omega
        rw [List.getD_eq_getElem?_getD]
        have hfull : full = (stem ++ (nfU m).rows) ++
            ([BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)] ++
              [back (6 * m + 64) (6 * m + 66)] ++ tail) := by
          simp only [full, List.append_assoc]
        have hget : full[6 * m + 63]? = some (BOGainMultiplication.stub (6 * m + 64)) := by
          rw [hfull, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
          rfl
        rw [hget]; rfl
      have hz : fromEnd (full.getD (6 * m + 64 - 1) ([], 0)).1 3 = 4 := by
        rw [show 6 * m + 64 - 1 = 6 * m + 63 by omega, hidx]; rfl
      show Triv full (back (6 * m + 64) (6 * m + 66))
      unfold Triv
      change ((chainXs full 4 (6 * m + 64) (6 * m + 64)).drop 1).dropLast = []
      rw [show 6 * m + 64 = (6 * m + 63) + 1 by omega]
      unfold chainXs
      rw [if_pos (by omega), show (6 * m + 63) + 1 = 6 * m + 64 by omega, hz]
      simp [chainXs_stop _ (lt_irrefl 4)]
  have vM : Valid (nfM m) := by rw [hMeq]; exact RawBLPWellFormed.valid_snoc vPref hBackAt
  have c2 : copied (nfM m) = some (nfQ m) := by
    rw [hMeq, hQeq]
    have hstem : stem.length = 3 := by decide
    have hUlen : (nfU m).rows.length = 6 * m + 60 := nfU_len m
    refine copy_at (H := stem) (B := (nfU m).rows)
      (K := [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65)])
      (t := back (6 * m + 64) (6 * m + 66))
      (φ := jump (6 * m + 61) (6 * m + 62))
      (by omega) (by omega) (show 2 + 2 ≤ 5 by decide)
      (by rw [hstem]; rfl)
      (by rw [List.length_append, hstem, hUlen]; change 6 * m + 64 = _; omega) ?_
    intro r hr x hx
    have hle : x ≤ 6 * m + 64 := by
      have h1 := valid_entry_le_len vStemU (List.mem_append_right _ hr) hx
      rw [List.length_append, hstem, hUlen] at h1
      omega
    unfold back apEntry jump sh
    have hc1 : fromEnd [3, 4, 6 * m + 64, 6 * m + 66, 6 * m + 67] (2 + 1) = 6 * m + 64 := rfl
    have hc2 : fromEnd [3, 4, 6 * m + 64, 6 * m + 66, 6 * m + 67] (2 + 2) = 4 := rfl
    have hc3 : fromEnd [3, 4, 6 * m + 64, 6 * m + 66, 6 * m + 67] 2 = 6 * m + 66 := rfl
    rw [hc1, hc2, hc3, if_neg (by omega)]
    simp only [List.headD_cons]
    by_cases h3 : x < 3
    · rw [if_pos h3]; congr 1; split_ifs <;> omega
    rw [if_neg h3]
    by_cases h4 : x < 4
    · have hx3 : x = 3 := by omega
      subst hx3
      rw [if_pos h4, if_pos (by simp)]
      change some (6 * m + 64) = _
      congr 1; split_ifs <;> omega
    · rw [if_neg h4]; congr 1; split_ifs <;> omega
  have uM : Unary (nfM m) (nfQ m) := .inr (.inl ⟨by
    rw [hMeq]
    exact high_case vPref (show 3 ≤ 3 by decide) (by rw [← hMeq, c2]; exact Option.some_ne_none _),
    stable_M vQ sQ c2⟩)
  exact ⟨vQ, sQ, vM, sM, c2, uM⟩

/-- Shift map for Call 1: fixes entries `< 5`, shifts entries `≥ 5` by `d`. -/
def nfShift (d x : ℕ) : ℕ := if x < 5 then x else x + d

private theorem nfEps1_shift {j d : ℕ} (hj : 7 ≤ j) :
    (nfEps1.den j).map (mapRow (nfShift d)) = nfEps1.den (j + d) ∧
      ∀ r ∈ nfEps1.den j, ∀ x ∈ r.1, (x < 5 ∨ 7 ≤ x) ∧ x ≤ j + 3 := by
  rw [nfEps1_den (by omega), nfEps1_den (by omega)]
  constructor
  · simp only [List.map_cons, List.map_nil, mapRow, BOGainMultiplication.stub, limRow, nfShift,
      List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      split_ifs <;> omega
  · intro r hr x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [BOGainMultiplication.stub, limRow, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      omega

private theorem nfEps1N_shift : ∀ (m j d : ℕ), 7 ≤ j →
    ((nfEps1N m).den j).map (mapRow (nfShift d)) = (nfEps1N m).den (j + d) ∧
      ∀ r ∈ (nfEps1N m).den j, ∀ x ∈ r.1, (x < 5 ∨ 7 ≤ x) ∧ x ≤ j + 3 * (m + 1)
  | 0, j, d, hj => nfEps1_shift hj
  | m + 1, j, d, hj => by
    simp only [nfEps1N, Gen.Wd.den, two, List.map_append]
    have hlen : (nfEps1.den j).length = 3 := by rw [nfEps1_den (by omega)]; rfl
    have hlen2 : (nfEps1.den (j + d)).length = 3 := by rw [nfEps1_den (by omega)]; rfl
    obtain ⟨h1m, h1b⟩ := nfEps1_shift (d := d) hj
    obtain ⟨h2m, h2b⟩ := nfEps1N_shift m (j + 3) d (by omega)
    rw [hlen, hlen2, show j + d + 3 = j + 3 + d by omega]
    refine ⟨by rw [h1m, h2m], fun r hr x hx => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨hlo, hhi⟩ := h1b r hr x hx
      exact ⟨hlo, by omega⟩
    · obtain ⟨hlo, hhi⟩ := h2b r hr x hx
      exact ⟨hlo, by omega⟩

/-- Explicit 16-row form of `nfS0.step j` for `j ≥ 7`. -/
private theorem nfS0_step_eq {j : ℕ} (hj : 7 ≤ j) :
    nfS0.step j =
      [BOGainMultiplication.stub j,
       limRow j (j + 1),
       back j (j + 2),
       limRow j (j + 3),
       ([3, 4, j, j + 2, j + 4, j + 5], 3),
       ([0, 1, 2, j, j + 5, j + 6], 3),
       ([0, 1, 2, j + 4, j + 6, j + 7], 3),
       ([j + 4, j + 6, j + 7, j + 8], 1),
       ([j + 4, j + 6, j + 7, j + 8, j + 9], 2),
       ([j + 7, j + 8, j + 9, j + 10], 1),
       ([0, 1, 2, j + 8, j + 10, j + 11], 3),
       ([0, 1, 2, j + 2, j + 11, j + 12], 3),
       ([j + 2, j + 11, j + 12, j + 13], 1),
       ([j + 2, j + 11, j + 12, j + 13, j + 14], 2),
       ([j + 12, j + 13, j + 14, j + 15], 1),
       ([0, 1, 2, j + 13, j + 15, j + 16], 3)] := by
  have hj0 : j ≠ 0 := by omega
  have hj4 : nfP0.rows =
      [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2),
       ([5, 6, 7, 8], 1), ([0, 1, 2, 6, 8, 9], 3)] := by decide
  simp only [nfS0, Sp.step, stp, Product.inscribe, Product.attach, Product.writeAt, Product.placed,
    Product.atBlock, Product.extendBy, Product.pairAt, arityPair, lifted, Function.iterate_zero,
    id_eq, epsStep, nodeRow,
    relabel, mapRow, jump, sh, hj4, hj0, ↓reduceIte, BOGainMultiplication.stub, limRow, back,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil]
  simp only [List.cons.injEq, Prod.mk.injEq, and_true]
  repeat (first | constructor | (try split_ifs) <;> omega)

/-- Concrete entries of `nfS0.step j` are `< 5` or in `[j, j + 16]` and shift by `nfShift d`. -/
private theorem nfS0_step_shift {j d : ℕ} (hj : 7 ≤ j) :
    (nfS0.step j).map (mapRow (nfShift d)) = nfS0.step (j + d) ∧
      ∀ r ∈ nfS0.step j, ∀ x ∈ r.1, (x < 5 ∨ 7 ≤ x) ∧ x ≤ j + 16 := by
  rw [nfS0_step_eq hj, nfS0_step_eq (by omega)]
  constructor
  · simp only [List.map_cons, List.map_nil, mapRow, BOGainMultiplication.stub, limRow, back, nfShift,
      List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩⟩
  · intro r hr x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [BOGainMultiplication.stub, limRow, back, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      omega

private theorem nfS0sm_shift {j d : ℕ} (hj : 7 ≤ j) :
    (nfS0sm.den j).map (mapRow (nfShift d)) = nfS0sm.den (j + d) ∧
      ∀ r ∈ nfS0sm.den j, ∀ x ∈ r.1, (x < 5 ∨ 7 ≤ x) ∧ x ≤ j + 17 := by
  obtain ⟨hm, hb⟩ := nfS0_step_shift (j := j) (d := d) hj
  simp only [nfS0sm, Gen.Wd.den, Product.placed, List.map_append, nfS0_len]
  constructor
  · rw [hm]
    congr 1
    simp only [relabel, limRow, List.map_cons, List.map_nil, mapRow, nfShift, jump, sh,
      List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
  · intro r hr x hx
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨hlo, hhi⟩ := hb r hr x hx
      exact ⟨hlo, by omega⟩
    · simp only [relabel, limRow, List.map_cons, List.map_nil, mapRow, jump, sh,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

private theorem nfS0sm_take3 {j : ℕ} (hj : 7 ≤ j) :
    (nfS0sm.den j).take 3 =
      [BOGainMultiplication.stub j, limRow j (j + 1), back j (j + 2)] := by
  simp only [nfS0sm, Gen.Wd.den, Product.placed]
  rw [List.take_append_of_le_length (by rw [nfS0_len]; omega), nfS0_step_eq hj]
  rfl

/-- First call: `nfP m → nfM m` via `([5, 6, 7, 30 + 3*m, 3*m + 44, 3*m + 45], 2)`. -/
theorem nf_first (m : ℕ) :
    Valid (nfP m) ∧ Stable (nfP m) ∧ copied (nfP m) = some (nfM m) ∧ Unary (nfP m) (nfM m) := by
  obtain ⟨_, _, vM, sM, _, _⟩ := nf_second m
  set H : Pat := stem ++ tA.rows
  set B : Pat := (nfEps1N m).den 7 ++ nfS0sm.den (10 + 3 * m) ++ (nfS0sm.den (27 + 3 * m)).take 3
  set K : Pat := (nfS0sm.den (27 + 3 * m)).drop 3
  have lH : H.length = 6 := by decide
  have lB : B.length = 3 * m + 23 := by
    simp only [B, List.length_append, List.length_take, nfEps1N_len, nfS0sm_len]; omega
  have lK : K.length = 14 := by
    simp only [K, List.length_drop, nfS0sm_len]
  have hU1eq : stem ++ (nfU1 m).rows = H ++ B ++ K := by
    have htA : slot tA.rows = 7 := by decide
    have htAlen : tA.rows.length = 3 := by decide
    have h1 : slot (tA.rows ++ (nfEps1N m).den 7) = 10 + 3 * m := by
      rw [slot_eq, List.length_append, htAlen, nfEps1N_len]; omega
    have h2 : 10 + 3 * m + (nfS0sm.den (10 + 3 * m)).length = 27 + 3 * m := by
      rw [nfS0sm_len]; omega
    simp only [nfU1, Tr.rows, opRows, Gen.Wd.den, two, htA, h1, h2, H, B, K, List.append_assoc,
      List.take_append_drop]
  have hBmap : B.map (mapRow (nfShift (3 * m + 37))) =
      (nfEps1N m).den (3 * m + 44) ++ nfS0sm.den (6 * m + 47) ++
        [BOGainMultiplication.stub (6 * m + 64), limRow (6 * m + 64) (6 * m + 65),
          back (6 * m + 64) (6 * m + 66)] := by
    simp only [B, List.map_append]
    have h1 := (nfEps1N_shift m 7 (3 * m + 37) (by omega)).1
    have h2 := (nfS0sm_shift (j := 10 + 3 * m) (d := 3 * m + 37) (by omega)).1
    rw [show 7 + (3 * m + 37) = 3 * m + 44 by omega] at h1
    rw [show 10 + 3 * m + (3 * m + 37) = 6 * m + 47 by omega] at h2
    rw [h1, h2, nfS0sm_take3 (by omega)]
    congr 1
    simp only [List.map_cons, List.map_nil, mapRow, BOGainMultiplication.stub, limRow, back,
      nfShift, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      split_ifs <;> omega
  have hMeq : nfM m = H ++ B ++ K ++ B.map (mapRow (nfShift (3 * m + 37))) := by
    rw [hBmap, ← hU1eq]
    have h1 : slot (nfU1 m).rows = 3 * m + 44 := by rw [slot_eq, nfU1_len]; omega
    have h2 : slot ((nfU1 m).rows ++ (nfEps1N m).den (3 * m + 44)) = 6 * m + 47 := by
      rw [slot_eq, List.length_append, nfU1_len, nfEps1N_len]; omega
    simp only [nfM, nfU, Tr.rows, opRows, h1, h2, List.append_assoc]
  have vHBK : Valid (H ++ B ++ K) :=
    valid_head (hMeq ▸ vM) (by simp only [List.length_append]; omega)
  have sHBK : Stable (H ++ B ++ K) :=
    stable_prefix vM sM (by rw [hMeq]; exact List.prefix_append _ _)
  have lHBK : (H ++ B ++ K).length = 3 * m + 43 := by
    simp only [List.length_append, lH, lB, lK]; omega
  set rowP : Row × ℕ := ([5, 6, 7, 30 + 3 * m, 3 * m + 44, 3 * m + 45], 2)
  have hAt : RowAt ((H ++ B ++ K).length + 1) rowP := by
    rw [lHBK]
    refine ⟨?_, show 3 ≤ 6 by decide, ?_, ?_, .inr (.inr ⟨show 4 < 6 by decide,
      show 6 % 2 = 0 by decide, .inr (show 2 * 2 + 2 = 6 by decide)⟩)⟩
    · simp [rowP, Increasing, List.pairwise_cons]; omega
    · change 3 * m + 44 = _; omega
    · change 3 * m + 45 = _; omega
  have hPeq : nfP m = H ++ B ++ K ++ [rowP] := by rw [nfP, hU1eq]
  have vP : Valid (nfP m) := by rw [hPeq]; exact RawBLPWellFormed.valid_snoc vHBK hAt
  have sP : Stable (nfP m) := by
    rw [hPeq]; exact stable_append_unsuitable sHBK (by simp [rowP, suitable])
  have c1 : copied (nfP m) = some (nfM m) := by
    rw [hPeq, hMeq]
    refine copy_at (H := H) (B := B) (K := K) (t := rowP) (φ := nfShift (3 * m + 37))
      (by omega) (by omega) (show 2 + 2 ≤ 6 by decide)
      (by rw [lH]; rfl)
      (by rw [List.length_append, lH, lB]; change 30 + 3 * m = _; omega) ?_
    intro r hr x hx
    have hxb : (x < 5 ∨ 7 ≤ x) ∧ x ≤ 30 + 3 * m := by
      simp only [B, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · obtain ⟨hlo, hhi⟩ := (nfEps1N_shift m 7 (3 * m + 37) (by omega)).2 r hr x hx
        exact ⟨hlo, by omega⟩
      · obtain ⟨hlo, hhi⟩ := (nfS0sm_shift (j := 10 + 3 * m) (d := 3 * m + 37) (by omega)).2 r hr x hx
        exact ⟨hlo, by omega⟩
      · rw [nfS0sm_take3 (by omega)] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp only [BOGainMultiplication.stub, limRow, back, List.mem_cons,
            List.not_mem_nil, or_false] at hx <;>
          omega
    unfold rowP apEntry nfShift
    have hc1 : fromEnd [5, 6, 7, 30 + 3 * m, 3 * m + 44, 3 * m + 45] (2 + 1) = 30 + 3 * m := rfl
    have hc2 : fromEnd [5, 6, 7, 30 + 3 * m, 3 * m + 44, 3 * m + 45] (2 + 2) = 7 := rfl
    have hc3 : fromEnd [5, 6, 7, 30 + 3 * m, 3 * m + 44, 3 * m + 45] 2 = 3 * m + 44 := rfl
    rw [hc1, hc2, hc3, if_neg (by omega)]
    simp only [List.headD_cons]
    rcases hxb.1 with h5 | h7
    · rw [if_pos h5, if_pos h5]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega
  have uP : Unary (nfP m) (nfM m) := .inr (.inl ⟨by
    rw [hPeq]
    exact high_case vHBK (show 3 ≤ 5 by decide) (by rw [← hPeq, c1]; exact Option.some_ne_none _),
    stable_M vM sM c1⟩)
  exact ⟨vP, sP, c1, uP⟩

/-- **Non-flat class tapes admit two unary calls from `3m + 44` rows to `12m + 125` rows (`≈ 4×` expansion).** -/
theorem nf_two_calls (m : ℕ) :
    (nfP m).length = 3 * m + 44 ∧
    (nfM m).length = 6 * m + 66 ∧
    (nfQ m).length = 12 * m + 125 ∧
    Valid (nfP m) ∧ Stable (nfP m) ∧ Stable (nfP m).dropLast ∧
    TreeIn (nfQ m) ∧
    Unary (nfP m) (nfM m) ∧ Unary (nfM m) (nfQ m) ∧
    Relation.ReflTransGen Unary (nfP m) (nfQ m) := by
  obtain ⟨vP, sP, _, uP⟩ := nf_first m
  obtain ⟨_, _, _, _, _, uM⟩ := nf_second m
  have sPdrop : Stable (nfP m).dropLast :=
    stable_prefix vP sP (List.dropLast_prefix _)
  exact ⟨nfP_len m, nfM_len m, nfQ_len m, vP, sP, sPdrop, nfQ_treeIn m, uP, uM,
    .tail (.single uP) uM⟩

/-- **Refutation of `calls_bound` without `FlatTape`**: for every `m ≥ 0`, `nfP m` is a valid,
stable tape whose `dropLast` is stable, leading by two unary calls to the recursive-class tape
`nfQ m`, yet `3 * (nfP m).length < (nfQ m).length + 16` (and for `m ≥ 3`, `3 * (nfP m).length < (nfQ m).length`). -/
theorem nf_beats_factor_three (m : ℕ) :
    3 * (nfP m).length + 9 = (nfQ m).length + 16 - 3 * m ∧
    3 * (nfP m).length < (nfQ m).length + 16 ∧
    (3 ≤ m → 3 * (nfP m).length < (nfQ m).length) := by
  rw [nfP_len, nfQ_len]; omega

/-- **No `Q.length ≤ 3 * P.length + C` bound holds for non-flat `TreeIn Q`**: for every additive
constant `C : ℕ`, there exist a valid stable tape `P` (with `Stable P.dropLast`) and a recursive-class
tape `Q` (`TreeIn Q`) connected by two unary calls such that `3 * P.length + C < Q.length`. -/
theorem not_factor_three_plus_const (C : ℕ) :
    ∃ P Q : Pat, Valid P ∧ Stable P ∧ Stable P.dropLast ∧ TreeIn Q ∧
      Relation.ReflTransGen Unary P Q ∧ 3 * P.length + C < Q.length := by
  refine ⟨nfP (C + 3), nfQ (C + 3), ?_⟩
  obtain ⟨lP, _, lQ, vP, sP, sPd, tQ, _, _, rPQ⟩ := nf_two_calls (C + 3)
  exact ⟨vP, sP, sPd, tQ, rPQ, by omega⟩

end LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete

#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.calls_bound_unstable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.call_bound_unstable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.calls_floor_unstable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.calls_third_unstable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.call_floor_unstable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.low_two_calls
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.low_two_save
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.low_two_beat_one
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.nf_two_calls
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.nf_beats_factor_three
#print axioms LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete.not_factor_three_plus_const
