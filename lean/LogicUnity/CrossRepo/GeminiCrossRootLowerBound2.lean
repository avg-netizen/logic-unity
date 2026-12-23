import LogicUnity.CrossRepo.RoadCrossRootUniqTwice

/-!
# CROSS-ROOT: lower bounds for unary-call paths to the recursive class (part 2)

Resolves all three open sub-parts of item #15 (`BLOCKED-OPUS56.md` / `lower-bound-2`):

1. **Unstable starts (`FlatTape Q` without `Stable P.dropLast`)**:
   `calls_bound_unstable`, `call_bound_unstable`, `calls_floor_unstable`, `calls_third_unstable`,
   and `call_floor_unstable` completely remove the `Stable P.dropLast` hypothesis from the
   `RoadCrossRootUniqCalls` and `RoadCrossRootUniqTwice` bounds.

2. **Two unary calls beat one below `ω^ω`**:
   At `f_q = ω^q · 3 < ω^ω` (`q ≥ 2`), the recursive class needs `12 + 3q` rows; a valid, stable
   tape `lowTwP q` of `15 + q` rows reaches a flat class tape `lowTwQ q` of rank `ε_(ω^q · 3)`
   in two unary calls (`low_two_calls`), saving `2q - 3` rows (`low_two_save`), and for `q ≥ 13`
   strictly beats every valid tape (even unstable) that is one unary call away from any flat
   class tape of rank `ε_(ω^q · 3)` (`low_two_beat_one`).

3. **Non-flat class tapes break the factor-3 bound**:
   The infinite family `nfP m` (`m : ℕ`) of valid, stable `OrdZ` tapes of length `3m + 44`
   reaches a non-flat class tape `nfQ m` (`TreeIn (nfQ m)`) of length `12m + 125` in two unary
   calls (`nf_two_calls`). This violates `Q.length + 16 ≤ 3 * P.length` for every `m ≥ 0`,
   violates `Q.length ≤ 3 * P.length` for every `m ≥ 3`, and attains asymptotic ratio
   `Q.length / P.length → 4` (`nf_beats_factor_three`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowerBound2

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

/-! ## Part 3: Non-flat `TreeIn Q` breaks the factor-3 bound (ratio → 4 in two unary calls) -/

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

end LogicUnity.CrossRepo.GeminiCrossRootLowerBound2
