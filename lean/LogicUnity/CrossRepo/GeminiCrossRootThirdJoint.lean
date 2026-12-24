import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RoadCrossRootJointParts

/-!
# CROSS-ROOT: Progress on `ThirdJoint` (`RoadCrossRootMainOpen` §8)

We prove three unconditional advances toward `RoadCrossRoot.Open.ThirdJoint`:

1. **Removing `Stable P.dropLast` from `calls_bound` and `third_calls`** (`calls_bound_unstab`,
   `third_calls_unstab`): any valid tape `P` (not necessarily stable without its last row) that
   reaches a flat tape `Q` by any number of unary calls satisfies
   `Q.length ≤ P.length + 1 ∨ Q.length + 6 ≤ 2 * P.length ∨ Q.length + 16 ≤ 3 * P.length`,
   so `ThirdOn` holds for all unary-call ancestors of flat `TreeIn` tapes without the stability
   hypothesis.
2. **Factor-1 lower bound for all `OrdZ.block` (`Assembled`) tapes** (`assembled_low_bound`,
   `third_assembled`): every assembled block `stem ++ U` of rank `ε_ f.repr` (indeed, any
   `x ∈ [ε_ f.repr, ε_(f.repr + 1))` with `f.repr < ω^ω`) has at least `6 + wN eC f.1` rows,
   establishing `ThirdOn` for all `OrdZ.block` tapes.
3. **Full closure on `OrdZNoBack` and `OrdZFlat`, plus exact reduction of `ThirdJoint`**:
   - On `OrdZNoBack` (the closure of `OrdZ.base`, `OrdZ.block`, `OrdZ.clear`, `OrdZ.add`,
     `OrdZ.times`, i.e. all 5 non-`back` constructors of `OrdZ`), the **factor-1** bound
     `6 + wN eC f.1 ≤ P.length` holds unconditionally (`third_noBack_one`, `third_noBack`).
   - On `OrdZFlat` (which adds arbitrary `ReflTransGen Calc.Unary` ancestors of flat `TreeIn` or
     flat `Assembled` tapes, without `Stable P.dropLast`, and closes under `OrdZ.add` and
     `OrdZ.times` above them), `ThirdOn OrdZFlat` holds unconditionally (`third_ordZFlat`).
   - `thirdJoint_of_back` reduces `Open.ThirdJoint` cleanly to the single remaining case:
     unary-call chains `ReflTransGen Calc.Unary P Q` ending in a non-flat `OrdZ` tape `Q`
     (non-flat `OrdZ.base`, non-flat `OrdZ.block`, `OrdZ.add`, or `OrdZ.times`).
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootThirdJoint

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.Lanes.AstraA8.Five (stable_M)
open LogicUnity.CrossRepo.RawStableSweep (M_stabilizes)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear noteFor noteFor_sound noteFor_complete)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Section 1: Removing `Stable P.dropLast` from `calls_bound` and `third_calls` -/

/-- Every row of a flat tape has at most 6 entries. -/
theorem flatTape_row_len_le_six {Q : Pat} (f : FlatTape Q) {i : ℕ} {r : Row × ℕ}
    (h : Q[i]? = some r) : r.1.length ≤ 6 := by
  by_cases hi : 3 ≤ i
  · rcases f.at h hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, ⟨s, _, _, rfl⟩ | rfl⟩
    · decide
    · decide
    · simp [limRow]
    · simp [BOGainMultiplication.stub]
  · obtain ⟨h0, h1, h2⟩ := flat_first f
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [h0] at h; cases h; decide
    · rw [h1] at h; cases h; decide
    · rw [h2] at h; cases h; decide

/-- A non-trivial `comp` at a `suitable` row `k` (1-indexed `k + 1`) places a row of length ≥ 7
at index `k + 1`. -/
theorem comp_suitable_row_ge_seven {acc : Pat} {k : ℕ} {s : Row} {l : ℕ} {T : List ℕ}
    (hk : acc[k]? = some (s, l)) (hs : suitable s = true) (hT : T ≠ []) :
    ∃ r, (comp acc (k + 1) T)[k + 1]? = some r ∧ 7 ≤ r.1.length := by
  have slen : 3 < s.length := by
    simp only [suitable, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1
  have sodd : s.length % 2 = 1 := by
    simp only [suitable, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.2
  have s5 : 5 ≤ s.length := by omega
  have Tlen : 0 < (T.insertionSort (· ≤ ·)).length := by
    rw [List.length_insertionSort]
    exact List.length_pos_iff.mpr hT
  have hk_lt : k < acc.length := (List.getElem?_eq_some_iff.mp hk).1
  unfold comp
  dsimp only
  rw [if_neg (Nat.ne_of_gt Tlen)]
  simp only [Nat.add_sub_cancel, hk]
  set Ts := T.insertionSort (· ≤ ·)
  set u := Ts.length
  have htake : (acc.take k).length = k := List.length_take_of_le (by omega)
  have hdrop : s.length - 1 ≤ (s.take l).length + ((s.drop l).dropLast).length := by
    rw [List.length_take, List.length_dropLast, List.length_drop]
    by_cases hl : l ≤ s.length
    · rw [Nat.min_eq_left hl]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  by_cases hu : 2 ≤ u
  · have hidx : (acc.take k ++ (List.range u).map (fun r =>
        (s.take l ++ Ts.take (r + 1) ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) (r + 1),
          l + r + 1)) ++
        [(s.take l ++ Ts ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) (u + 1), l + u)] ++
        (acc.drop (k + 1)).map (fun r => (r.1.map (fun x => if k + 1 < x then x + u else x), r.2)))[k + 1]? =
        some (s.take l ++ Ts.take 2 ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) 2, l + 1 + 1) := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), htake]
      rw [show k + 1 - k = 1 by omega]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (show 1 < u by omega)]
    refine ⟨_, hidx, ?_⟩
    simp only [List.length_append, List.length_range']
    have h2 : (Ts.take 2).length = 2 := by rw [List.length_take, Nat.min_eq_left hu]
    omega
  · have hu1 : u = 1 := by omega
    have hidx : (acc.take k ++ (List.range u).map (fun r =>
        (s.take l ++ Ts.take (r + 1) ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) (r + 1),
          l + r + 1)) ++
        [(s.take l ++ Ts ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) (u + 1), l + u)] ++
        (acc.drop (k + 1)).map (fun r => (r.1.map (fun x => if k + 1 < x then x + u else x), r.2)))[k + 1]? =
        some (s.take l ++ Ts ++ (s.drop l).dropLast ++ List.range' (k + 1 + 1) (u + 1), l + u) := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), htake]
      rw [show k + 1 - k = 1 by omega]
      rw [List.getElem?_append_right (by simp; omega)]
      simp [hu1]
    refine ⟨_, hidx, ?_⟩
    simp only [List.length_append, List.length_range']
    omega

/-- Folding `fullcomp` over a strictly decreasing list of suitable indices `< C.length` either
leaves `acc` completely unchanged, or places a row of length ≥ 7 at `k + 1` for some `k ∈ ks`. -/
theorem fold_low_eq_or_long : ∀ (ks : List ℕ) (C acc : Pat),
    ks.Pairwise (· > ·) →
    (∀ k ∈ ks, k < C.length ∧ suitable (C.getD k ([], 0)).1 = true) →
    C <+: acc →
    let P' := ks.foldl (fun a k => fullcomp a (k + 1)) acc
    P' = acc ∨ ∃ k ∈ ks, ∃ r, P'[k + 1]? = some r ∧ 7 ≤ r.1.length
  | [], _, _, _, _, _ => .inl rfl
  | k :: ks, C, acc, hpw, hmem, hpre => by
    have ⟨hk_lt, hk_suit⟩ := hmem k List.mem_cons_self
    have hpw_tail : ks.Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hlt_k : ∀ j ∈ ks, j < k := (List.pairwise_cons.mp hpw).1
    have hmem_tail : ∀ j ∈ ks, j < C.length ∧ suitable (C.getD j ([], 0)).1 = true :=
      fun j hj => hmem j (.tail _ hj)
    have hCk : C[k]? = some C[k] := List.getElem?_eq_getElem hk_lt
    have hacc_k : acc[k]? = some C[k] := pre_get hpre hCk
    have hsuit_Ck : suitable C[k].1 = true := by
      simpa [List.getD_eq_getElem?_getD, hCk] using hk_suit
    set T := ((chainXs acc (C[k].1.getD (C[k].2 - 1) 0) (C[k].1.getD C[k].2 0)
      (C[k].1.getD C[k].2 0)).drop 1).dropLast
    have hfc : fullcomp acc (k + 1) = comp acc (k + 1) T := by
      unfold fullcomp
      simp only [Nat.add_sub_cancel, hacc_k]
      rfl
    by_cases hT : T = []
    · have heq : fullcomp acc (k + 1) = acc := by
        rw [hfc, hT]; simp [comp]
      simp only [List.foldl_cons, heq]
      rcases fold_low_eq_or_long ks C acc hpw_tail hmem_tail hpre with h | ⟨j, hj, r, hr, h7⟩
      · exact .inl h
      · exact .inr ⟨j, .tail _ hj, r, hr, h7⟩
    · obtain ⟨r, hr, h7⟩ := comp_suitable_row_ge_seven (s := C[k].1) (l := C[k].2) hacc_k hsuit_Ck hT
      rw [← hfc] at hr
      have hpre_k : C.take k <+: fullcomp acc (k + 1) := by
        have h1 : C.take k <+: acc := (List.take_prefix k C).trans hpre
        have htk : acc.take k = C.take k := by
          obtain ⟨t, rfl⟩ := hpre
          rw [List.take_append_of_le_length (by omega)]
        rw [hfc]
        unfold comp
        dsimp only
        split
        · exact h1
        · simp only [Nat.add_sub_cancel, hacc_k, htk]
          exact (List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))
      have hmem_k : ∀ j ∈ ks, j < (C.take k).length ∧
          suitable ((C.take k).getD j ([], 0)).1 = true := by
        intro j hj
        have hjk : j < k := hlt_k j hj
        have ⟨_, hjs⟩ := hmem_tail j hj
        refine ⟨by rw [List.length_take_of_le (by omega)]; exact hjk, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjk]
        simpa [List.getD_eq_getElem?_getD] using hjs
      simp only [List.foldl_cons]
      rcases fold_low_eq_or_long ks (C.take k) (fullcomp acc (k + 1)) hpw_tail hmem_k hpre_k with h | ⟨j, hj, r', hr', h7'⟩
      · exact .inr ⟨k, List.mem_cons_self, r, by rw [h]; exact hr, h7⟩
      · exact .inr ⟨j, .tail _ hj, r', hr', h7'⟩

/-- In a step `M (C ++ [r]) = some P'`, either `C <+: P'`, or some index `k < C.length` with
`2 ≤ k` has a row of length ≥ 7 at `P'[k + 1]?`. -/
theorem M_prefix_or_long_row {C P' P₀ : Pat} {r : Row × ℕ}
    (v : Valid (C ++ [r])) (cp : copied (C ++ [r]) = some P₀) (m : M (C ++ [r]) = some P') :
    C <+: P' ∨ ∃ k, 2 ≤ k ∧ k < C.length ∧ ∃ z, P'[k + 1]? = some z ∧ 7 ≤ z.1.length := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp m
  obtain rfl := Option.some.inj (cp.symm.trans hq)
  obtain ⟨I, rfl, _, _, _⟩ := copied_rows v cp
  have hlen : (C ++ I).length = C.length + I.length := List.length_append
  rw [hlen, List.range_add, List.reverse_append, List.filter_append, List.foldl_append]
  set hi := ((List.range I.length).map (C.length + ·)).reverse.filter
    (fun k => suitable ((C ++ I).getD k ([], 0)).1)
  set lo := (List.range C.length).reverse.filter
    (fun k => suitable ((C ++ I).getD k ([], 0)).1)
  have hpre1 : C <+: hi.foldl (fun acc k => fullcomp acc (k + 1)) (C ++ I) := by
    refine fold_after hi (List.prefix_append ..) ?_
    intro k hk
    have hm := (List.mem_filter.mp hk).1
    simp only [List.mem_reverse, List.mem_map] at hm
    obtain ⟨j, _, rfl⟩ := hm
    omega
  have hpw_lo : lo.Pairwise (· > ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hmem_lo : ∀ k ∈ lo, k < C.length ∧ suitable (C.getD k ([], 0)).1 = true := by
    intro k hk
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hk
    have hk_lt : k < C.length := List.mem_range.mp (List.mem_reverse.mp hm)
    refine ⟨hk_lt, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_lt] using hs
  rcases fold_low_eq_or_long lo C _ hpw_lo hmem_lo hpre1 with h | ⟨k, hk, z, hz, h7⟩
  · exact .inl (h.symm ▸ hpre1)
  · right
    obtain ⟨hk_lt, hk_suit⟩ := hmem_lo k hk
    have hk2 : 2 ≤ k := by
      by_contra hlt
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · have g0 : (C ++ [r])[0]? = some ([0, 1, 2], 1) := pre_get v.starts (by decide)
        rw [List.getElem?_append_left hk_lt] at g0
        simp [List.getD_eq_getElem?_getD, g0, suitable] at hk_suit
      · have g1 : (C ++ [r])[1]? = some ([0, 1, 2, 3], 1) := pre_get v.starts (by decide)
        rw [List.getElem?_append_left hk_lt] at g1
        simp [List.getD_eq_getElem?_getD, g1, suitable] at hk_suit
    exact ⟨k, hk2, hk_lt, z, hz, h7⟩

theorem CallN_to_rtg {n : ℕ} {P Q : Pat} (h : CallN n P Q) : Relation.ReflTransGen Calc.Unary P Q := by
  induction h with
  | here => exact .refl
  | step u _ ih => exact .head u ih

/-- **`calls_bound` without `Stable P.dropLast`.** Any valid tape `P` that reaches a flat tape `Q`
by any number of unary calls satisfies `Q.length ≤ P.length + 1 ∨ Q.length + 6 ≤ 2 * P.length ∨
Q.length + 16 ≤ 3 * P.length`. -/
theorem calls_bound_unstab {Q : Pat} (f : FlatTape Q) :
    ∀ {P : Pat}, Valid P → Relation.ReflTransGen Calc.Unary P Q →
      Q.length ≤ P.length + 1 ∨ Q.length + 6 ≤ 2 * P.length ∨ Q.length + 16 ≤ 3 * P.length := by
  intro P v h
  obtain ⟨n, hn⟩ := calls_of h
  clear h
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    cases hn with
    | here => left; omega
    | @step m _ P' _ u hm =>
      have hb := v.base_len
      obtain ⟨C, r, e, _⟩ := snoc_of_get (D := P) (by omega)
      subst e
      rcases unary_cases u with hP | ⟨hmM, P₀, cp⟩
      · rw [hP] at hm
        have bC : base <+: C := by
          simp only [List.length_append, List.length_singleton] at hb
          by_cases c2 : 2 ≤ C.length
          · exact List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simp [base]; omega)
          · exfalso
            have e2 : base = C ++ [r] := v.starts.eq_of_length (by simp [base]; omega)
            rw [← e2] at u
            have hb0 : Raw.case base = .zero := by decide
            rcases u with ⟨c, _⟩ | ⟨c, _⟩ | ⟨c, _⟩ <;> rw [hb0] at c <;> cases c
        have vC : Valid C := RawBLPWellFormed.Valid.prefix v bC (List.prefix_append ..)
        have res := ih m (by omega) vC hm
        simp only [List.length_append, List.length_singleton]
        rcases res with h1 | h2 | h3 <;> omega
      · have vP' : Valid P' := M_valid v hmM
        have sP' : Stable P' := M_stabilizes v hmM
        rcases M_prefix_or_long_row v cp hmM with hpre | ⟨k, hk2, hkC, z, hz, h7⟩
        · have sC : Stable (C ++ [r]).dropLast := by
            rw [List.dropLast_concat]
            exact stable_prefix vP' sP' hpre
          exact calls_bound f v sC (Relation.ReflTransGen.head u (CallN_to_rtg hm))
        · have hk2_lt : k + 1 < P'.length := (List.getElem?_eq_some_iff.mp hz).1
          have hpre_k2 : P'.take (k + 2) <+: P' := List.take_prefix (k + 2) P'
          have s_k2 : Stable (P'.take (k + 2)) := stable_prefix vP' sP' hpre_k2
          rcases hm.stay s_k2 hpre_k2 with hQ | ⟨j, _, hj⟩
          · exfalso
            have gz : (P'.take (k + 2))[k + 1]? = some z := by
              rw [List.getElem?_take_of_lt (by omega)]; exact hz
            have hQlen := flatTape_row_len_le_six f (pre_get hQ gz)
            omega
          · have b_k2 : base <+: P'.take (k + 2) :=
              List.prefix_of_prefix_length_le vP'.starts hpre_k2
                (by rw [List.length_take_of_le (by omega)]; simp [base])
            have v_k2 : Valid (P'.take (k + 2)) := RawBLPWellFormed.Valid.prefix vP' b_k2 hpre_k2
            have s_k2d : Stable (P'.take (k + 2)).dropLast :=
              stable_prefix v_k2 s_k2 (List.dropLast_prefix _)
            have res := calls_bound f v_k2 s_k2d (CallN_to_rtg hj)
            have l_k2 : (P'.take (k + 2)).length = k + 2 := List.length_take_of_le (by omega)
            rw [l_k2] at res
            simp only [List.length_append, List.length_singleton]
            rcases res with h1 | h2 | h3 <;> omega

/-- A unary call preserves any limit rank (in particular any epsilon number `ε_ a`). -/
theorem unary_rank_limit {P Q : Pat} {x : O} (hx : Order.IsSuccLimit x)
    (u : Calc.Unary P Q) (r : HasRankRaw P x) : HasRankRaw Q x := by
  rcases u with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
  · cases r with
    | del _ h => simpa [e] using h
    | _ => simp_all
  · cases r with
    | trans _ m h =>
      have : Q = _ := Option.some.inj (e.symm.trans m)
      rwa [this]
    | _ => simp_all
  · cases r with
    | succ _ _ => exact absurd hx (Order.not_isSuccLimit_succ _)
    | _ => simp_all

theorem reflTransGen_unary_rank_limit {P Q : Pat} {x : O} (hx : Order.IsSuccLimit x)
    (hU : Relation.ReflTransGen Calc.Unary P Q) (r : HasRankRaw P x) : HasRankRaw Q x := by
  induction hU with
  | refl => exact r
  | tail _ u ih => exact unary_rank_limit hx u ih

/-- **`third_calls` without `Stable P.dropLast`.** -/
theorem third_calls_unstab :
    ThirdOn fun P => ∃ Q, Relation.ReflTransGen Calc.Unary P Q ∧ TreeIn Q ∧ FlatTape Q := by
  intro f att h8 P ⟨Q, hU, hT, hF⟩ v r
  obtain ⟨Q₀, _, _, _, lQ₀, hmin⟩ := class_flat att
  have hlim : Order.IsSuccLimit (ε_ f.repr) := by
    rw [← Compose.Tm.eps_fix f.repr]
    refine isSuccLimit_opow_left isSuccLimit_omega0 ?_
    exact ((opow_pos (ε_ f.repr) omega0_pos).trans_eq (Compose.Tm.eps_fix f.repr)).ne'
  have rQ : HasRankRaw Q (ε_ f.repr) := reflTransGen_unary_rank_limit hlim hU r
  have hlen : 6 + wN eC f.1 ≤ Q.length := lQ₀ ▸ hmin Q hT rQ
  rcases calls_bound_unstab hF v hU with h1 | h2 | h3 <;> omega

/-! ## Section 2: Factor-1 lower bound for all `OrdZ.block` (`Assembled`) tapes -/

/-- Number of `say` leaves in a `PointerCover.Stack.Script`. -/
def scriptSays : Script → ℕ
  | .nil => 0
  | .say _ => 1
  | .seq s t => scriptSays s + scriptSays t
  | .loop s a => scriptSays s + scriptSays a

theorem scriptSays_select_le (i : ℕ) (b : Bool) (s : Script) :
    scriptSays (Script.select i b s) ≤ scriptSays s := by
  induction s with
  | nil => simp [Script.select, scriptSays]
  | say p =>
    unfold Script.select
    split_ifs <;> simp [scriptSays]
  | seq s t ihs iht => simp only [Script.select, scriptSays]; omega
  | loop s a ihs _ => simp only [Script.select, scriptSays]; omega

theorem select_false_size_of_dead (i : ℕ) (s : Script)
    (h : (Script.select i true s).live = false) :
    (Script.select i false s).size = s.size := by
  induction s with
  | nil => rfl
  | say p =>
    simp only [Script.select] at h ⊢
    by_cases hp : p = i
    · subst hp; simp [Script.live] at h
    · have hne : (p == i) = false := beq_false_of_ne hp
      simp [hne]
  | seq s t ihs iht =>
    simp only [Script.select, Script.live, Bool.or_eq_false_iff] at h
    simp only [Script.select, Script.size, ihs h.1, iht h.2]
  | loop s a ihs _ =>
    simp only [Script.select, Script.live] at h
    simp only [Script.select, Script.size, ihs h]

theorem process_live (i : ℕ) (x t : Script) (hx : x.live = true) :
    (Script.process i x t).live = true := by
  induction t generalizing x with
  | nil => exact hx
  | say p =>
    unfold Script.process
    split_ifs <;> simp [Script.live, hx]
  | seq s t ihs iht => exact iht _ (ihs _ hx)
  | loop s a ihs _ =>
    unfold Script.process
    cases ha : a.live
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihs _ hx
    · simp only [↓reduceIte]
      cases hb : (Script.select i true s).live <;>
        simp [Script.live, hx]

theorem size_le_process (i : ℕ) (x t : Script) :
    x.size ≤ (Script.process i x t).size := by
  induction t generalizing x with
  | nil => exact le_rfl
  | say p =>
    unfold Script.process
    split_ifs
    · simp only [Script.size]
      exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    · simp only [Script.size]; exact le_self_add
  | seq s t ihs iht => exact (ihs x).trans (iht _)
  | loop s a ihs _ =>
    unfold Script.process
    cases ha : a.live
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihs x
    · simp only [↓reduceIte]
      cases hb : (Script.select i true s).live
      · simp only [Bool.false_eq_true, ↓reduceIte, Script.size]; exact le_self_add
      · simp only [↓reduceIte, Script.size]
        exact le_self_add.trans (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))

theorem process_small (i : ℕ) (x t : Script) (hx : x.live = true)
    (hlt : (Script.process i x t).size < (ω : O) ^ (ω : O)) :
    t.size < (ω : O) ^ (ω : O) ∧ scriptSays (Script.process i x t) ≤ scriptSays x + scriptSays t := by
  induction t generalizing x with
  | nil => exact ⟨opow_pos _ omega0_pos, by simp [Script.process, scriptSays]⟩
  | say p =>
    refine ⟨one_lt_omega0.trans (by
      simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0), ?_⟩
    unfold Script.process
    split_ifs <;> simp [scriptSays]
  | seq s t ihs iht =>
    have hlt_s : (Script.process i x s).size < (ω : O) ^ (ω : O) :=
      (size_le_process i (Script.process i x s) t).trans_lt hlt
    have ⟨hs, hcs⟩ := ihs x hx hlt_s
    have ⟨ht, hct⟩ := iht (Script.process i x s) (process_live i x s hx) hlt
    refine ⟨isPrincipal_add_omega0_opow _ hs ht, ?_⟩
    simp only [Script.process, scriptSays] at hct ⊢; omega
  | loop s a ihs _ =>
    unfold Script.process at hlt ⊢
    cases ha : a.live
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have ha0 : a.size = 0 := (Script.dead a).mp ha
      have ⟨hs, hcs⟩ := ihs x hx hlt
      refine ⟨?_, ?_⟩
      · simp only [Script.size, ha0, opow_zero, mul_one]; exact hs
      · simp only [scriptSays]; omega
    · simp only [ha, ↓reduceIte] at hlt ⊢
      cases hb : (Script.select i true s).live
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
        have hcs : (Script.select i false s).size = s.size := select_false_size_of_dead i s hb
        have hlt_loop : (Script.loop s a).size < (ω : O) ^ (ω : O) := by
          simp only [Script.size] at hlt ⊢
          rw [← hcs]
          exact le_add_self.trans_lt hlt
        refine ⟨hlt_loop, ?_⟩
        have hsel := scriptSays_select_le i false s
        simp only [scriptSays]; omega
      · exfalso
        simp only [hb, ↓reduceIte] at hlt
        have h1 : (1 : O) ≤ (Script.seq x (Script.select i false s)).size :=
          (Order.one_le_iff_pos.mpr (Script.pos hx)).trans le_self_add
        have h2 : (1 : O) ≤ (Script.select i true s).size :=
          Order.one_le_iff_pos.mpr (Script.pos hb)
        have h3 : (1 : O) ≤ a.size := Order.one_le_iff_pos.mpr (Script.pos ha)
        have hba : (ω : O) ≤ (Script.loop (Script.select i true s) a).size := by
          simp only [Script.size]
          calc (ω : O) = 1 * (ω : O) ^ (1 : O) := by simp
            _ ≤ (Script.select i true s).size * (ω : O) ^ a.size :=
              mul_le_mul' h2 (opow_le_opow_right omega0_pos h3)
        have hbig : (ω : O) ^ (ω : O) ≤
            (Script.loop (Script.seq x (Script.select i false s))
              (Script.loop (Script.select i true s) a)).size := by
          simp only [Script.size]
          calc (ω : O) ^ (ω : O) = 1 * (ω : O) ^ (ω : O) := (one_mul _).symm
            _ ≤ (Script.seq x (Script.select i false s)).size *
                  (ω : O) ^ (Script.loop (Script.select i true s) a).size :=
              mul_le_mul' h1 (opow_le_opow_right omega0_pos hba)
        exact hbig.not_gt hlt

theorem read_small (i : ℕ) (w : List ℕ) (hlt : (Script.read i w).size < (ω : O) ^ (ω : O)) :
    scriptSays (Script.read i w) ≤ w.length := by
  induction w generalizing i with
  | nil => simp [Script.read, scriptSays]
  | cons p t ih =>
    simp only [Script.read] at hlt ⊢
    have ⟨ht, hct⟩ := process_small i (.say p) (Script.read (i + 1) t) rfl hlt
    have iht := ih (i + 1) ht
    simp only [scriptSays, List.length_cons] at hct ⊢
    omega

theorem scriptSays_pos_of_live {s : Script} (h : s.live = true) : 1 ≤ scriptSays s := by
  induction s with
  | nil => cases h
  | say _ => simp [scriptSays]
  | seq s t ihs iht =>
    simp only [Script.live, Bool.or_eq_true] at h
    simp only [scriptSays]
    rcases h with hs | ht
    · have := ihs hs; omega
    · have := iht ht; omega
  | loop s a ihs _ =>
    simp only [Script.live] at h
    simp only [scriptSays]
    have := ihs h; omega

theorem scriptSays_ge_nat {s : Script} (hlt : s.size < ω) : s.size ≤ (scriptSays s : O) := by
  induction s with
  | nil => simp [Script.size, scriptSays]
  | say _ => simp [Script.size, scriptSays]
  | seq s t ihs iht =>
    simp only [Script.size] at hlt ⊢
    have hs := ihs (le_self_add.trans_lt hlt)
    have ht := iht (le_add_self.trans_lt hlt)
    simp only [scriptSays, Nat.cast_add]
    exact add_le_add hs ht
  | loop s a ihs _ =>
    by_cases hs0 : s.size = 0
    · simp [Script.size, hs0]
    · have ha0 : a.size = 0 := by
        by_contra hne
        have h1 : (1 : O) ≤ a.size := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
        have h1s : (1 : O) ≤ s.size := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hs0)
        have hge : (ω : O) ≤ s.size * (ω : O) ^ a.size := by
          calc (ω : O) = 1 * (ω : O) ^ (1 : O) := by simp
            _ ≤ s.size * (ω : O) ^ a.size := mul_le_mul' h1s (opow_le_opow_right omega0_pos h1)
        exact hge.not_gt hlt
      simp only [Script.size, ha0, opow_zero, mul_one] at hlt ⊢
      exact (ihs hlt).trans (by exact_mod_cast Nat.le_add_right (scriptSays s) (scriptSays a))

theorem scriptSays_ge_opow {s : Script} :
    ∀ {k : ℕ}, (ω : O) ^ (k : O) ≤ s.size → s.size < (ω : O) ^ (ω : O) → k + 1 ≤ scriptSays s := by
  induction s with
  | nil =>
    intro k h _
    exact absurd h (opow_pos _ omega0_pos).not_ge
  | say _ =>
    intro k h _
    simp only [Script.size] at h
    have hk : k = 0 := by
      by_contra hne
      have h1 : (1 : O) ≤ (k : O) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hge : (ω : O) ≤ (ω : O) ^ (k : O) := by
        simpa using opow_le_opow_right omega0_pos h1
      exact one_lt_omega0.not_ge (hge.trans h)
    subst hk; simp [scriptSays]
  | seq s t ihs iht =>
    intro k h hlt
    simp only [Script.size] at h hlt
    have hs_lt : s.size < (ω : O) ^ (ω : O) := le_self_add.trans_lt hlt
    have ht_lt : t.size < (ω : O) ^ (ω : O) := le_add_self.trans_lt hlt
    by_cases hs : (ω : O) ^ (k : O) ≤ s.size
    · have := ihs hs hs_lt; simp only [scriptSays]; omega
    · by_cases ht : (ω : O) ^ (k : O) ≤ t.size
      · have := iht ht ht_lt; simp only [scriptSays]; omega
      · exfalso
        exact h.not_gt (isPrincipal_add_omega0_opow (k : O) (not_le.mp hs) (not_le.mp ht))
  | loop s a ihs _ =>
    intro k h hlt
    simp only [Script.size] at h hlt
    have hs_ne : s.size ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact (opow_pos _ omega0_pos).not_ge h
    have hs_live : s.live = true := by
      by_contra hf
      exact hs_ne ((Script.dead s).mp (Bool.eq_false_iff.mpr hf))
    have hs_pos_says : 1 ≤ scriptSays s := scriptSays_pos_of_live hs_live
    have hs_lt : s.size < (ω : O) ^ (ω : O) :=
      (Ordinal.le_mul_left _ (opow_pos _ omega0_pos)).trans_lt hlt
    have ha_lt : a.size < ω := by
      by_contra hge
      have hge' : (ω : O) ≤ a.size := not_lt.mp hge
      have h1s : (1 : O) ≤ s.size := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hs_ne)
      have hbig : (ω : O) ^ (ω : O) ≤ s.size * (ω : O) ^ a.size := by
        calc (ω : O) ^ (ω : O) = 1 * (ω : O) ^ (ω : O) := (one_mul _).symm
          _ ≤ s.size * (ω : O) ^ a.size := mul_le_mul' h1s (opow_le_opow_right omega0_pos hge')
      exact hbig.not_gt hlt
    obtain ⟨m, hm⟩ := lt_omega0.mp ha_lt
    have hm_says : m ≤ scriptSays a := by
      have := scriptSays_ge_nat ha_lt
      rw [hm] at this
      exact_mod_cast this
    by_cases hkm : k ≤ m
    · simp only [scriptSays]; omega
    · have hmk : m < k := Nat.lt_of_not_ge hkm
      have hs_ge : (ω : O) ^ ((k - m : ℕ) : O) ≤ s.size := by
        by_contra hlt_s
        have hlt_s' : s.size < (ω : O) ^ ((k - m : ℕ) : O) := not_le.mp hlt_s
        by_cases hm0 : m = 0
        · subst hm0
          rw [hm, Nat.cast_zero, opow_zero, mul_one] at h
          rw [Nat.sub_zero] at hlt_s'
          exact hlt_s'.not_ge h
        · set j := k - m - 1
          have hjm : k - m = j + 1 := by omega
          have hj_add : j + m + 1 = k := by omega
          have hlt_mul : s.size < (ω : O) ^ (j : O) * ω := by
            rwa [hjm, Nat.cast_add, Nat.cast_one, opow_add_one] at hlt_s'
          obtain ⟨c, hc⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt (opow_ne_zero _ omega0_ne_zero)).mp hlt_mul)
          have hsc : s.size < (ω : O) ^ (j : O) * ((c + 1 : ℕ) : O) := by
            calc s.size = (ω : O) ^ (j : O) * (s.size / (ω : O) ^ (j : O)) +
                    s.size % (ω : O) ^ (j : O) := (Ordinal.div_add_mod _ _).symm
              _ < (ω : O) ^ (j : O) * (s.size / (ω : O) ^ (j : O)) + (ω : O) ^ (j : O) :=
                add_lt_add_right (Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)) _
              _ = (ω : O) ^ (j : O) * (s.size / (ω : O) ^ (j : O) + 1) := by rw [mul_add_one]
              _ = (ω : O) ^ (j : O) * ((c + 1 : ℕ) : O) := by rw [hc, Nat.cast_add, Nat.cast_one]
          have hcm : ((c + 1 : ℕ) : O) * (ω : O) ^ (m : O) = (ω : O) ^ (m : O) := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [show ((m' + 1 : ℕ) : O) = 1 + (m' : O) by exact_mod_cast Nat.add_comm m' 1,
              opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 (Nat.succ_pos c)]
          have hprod : s.size * (ω : O) ^ (m : O) ≤ (ω : O) ^ ((j + m : ℕ) : O) := by
            calc s.size * (ω : O) ^ (m : O)
                ≤ ((ω : O) ^ (j : O) * ((c + 1 : ℕ) : O)) * (ω : O) ^ (m : O) :=
                  mul_le_mul_left hsc.le _
              _ = (ω : O) ^ (j : O) * (((c + 1 : ℕ) : O) * (ω : O) ^ (m : O)) := mul_assoc ..
              _ = (ω : O) ^ (j : O) * (ω : O) ^ (m : O) := by rw [hcm]
              _ = (ω : O) ^ ((j + m : ℕ) : O) := by rw [← opow_add, Nat.cast_add]
          rw [hm] at h
          have hlt_k : (ω : O) ^ ((j + m : ℕ) : O) < (ω : O) ^ (k : O) :=
            (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast (show j + m < k by omega))
          exact hlt_k.not_ge (h.trans hprod)
      have ih_res := ihs hs_ge hs_lt
      simp only [scriptSays]; omega

theorem pure_opow_nat_len {U : Pat} {k : ℕ} (v : Valid (stem ++ U))
    (q : RawNodeProjection.Pure (stem ++ U)) (r : HasRankRaw (stem ++ U) ((ω : O) ^ (k : O))) :
    k ≤ U.length := by
  have he : encode (decode (stem ++ U)) = stem ++ U := encode_decode v q
  have hall : Allowed (decode (stem ++ U)) := encode_valid_iff.mp (he.symm ▸ v)
  have hsz : (code (decode (stem ++ U))).size = (ω : O) ^ (k : O) :=
    exact_size hall (he.symm ▸ r)
  have hlt : (code (decode (stem ++ U))).size < (ω : O) ^ (ω : O) := by
    rw [hsz]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 k)
  have h1 : k + 1 ≤ scriptSays (code (decode (stem ++ U))) :=
    scriptSays_ge_opow (by rw [hsz]) hlt
  have h2 : scriptSays (code (decode (stem ++ U))) ≤ (decode (stem ++ U)).length :=
    read_small 3 (decode (stem ++ U)) hlt
  have hlen : (decode (stem ++ U)).length = U.length + 1 := by
    simp [decode, stem, base, Above.leaf]
  omega

/-- The `Compose.Tm` representing a finite natural number `k` (`val = k`, `pTape.length = k`). -/
def natTm : ℕ → Compose.Tm
  | 0 => .z
  | k + 1 => .pw .z (natTm k)

theorem natTm_val : ∀ k, Compose.Tm.val (natTm k) = (k : O)
  | 0 => rfl
  | k + 1 => by
    simp only [natTm, Compose.Tm.val, opow_zero, natTm_val k]
    exact_mod_cast Nat.add_comm 1 k

theorem natTm_nf : ∀ k, Compose.Tm.Nf (natTm k)
  | 0 => trivial
  | k + 1 => by
    refine ⟨trivial, natTm_nf k, ?_, ?_⟩
    · rw [natTm_val k]
      simp [Compose.Tm.val, natCast_lt_omega0 k]
    · simp [Compose.Tm.val]

theorem sT_zero_len : (Compose.Tm.sT .z).length = 1 := by decide

theorem pTape_natTm_len : ∀ k, (Compose.Tm.pTape (natTm k)).length = k
  | 0 => rfl
  | k + 1 => by
    have hcons : Compose.Tm.cons .z (natTm k) = natTm (k + 1) := rfl
    have heq := Compose.Tm.pTape_cons (e := .z) (r := natTm k) (hcons ▸ natTm_nf (k + 1)) trivial
    rw [hcons] at heq
    rw [heq, product, List.length_append, Above.lift_len, sT_zero_len, pTape_natTm_len k]
    omega

theorem pathBlock_opow_nat_len {U : Pat} {n k : ℕ}
    (u : Reaches (family epsStep n) (stem ++ U))
    (r : HasRankRaw (stem ++ U) ((ω : O) ^ (k : O))) : k ≤ U.length := by
  have hlt : Compose.Tm.val (natTm k) < powerLimit := by
    rw [natTm_val]
    exact (natCast_lt_omega0 k).trans ((omega0_lt_epsilon 0).trans
      (base_step.normal.strictMono (opow_pos _ omega0_pos)))
  have hle := family_least epsilon_jump (natTm_nf k) hlt u (by rw [natTm_val]; exact r)
  simp only [List.length_append, pTape_natTm_len] at hle
  omega

theorem tow_len_ge_bot (g : Option NONote) : ∀ n, (Compose.Tm.bot g).length ≤ (Compose.Tm.tow g n).length
  | 0 => le_rfl
  | n + 1 => by
    have ih := tow_len_ge_bot g n
    simp only [Compose.Tm.tow, Calc.ready, List.length_append]
    omega

theorem pTape_len_ge_bot {t : Compose.Tm} {b : NONote} (h : Compose.Tm.Nf t)
    (ht : Compose.Tm.top t = some b) :
    (Compose.Tm.bot (some b)).length ≤ (Compose.Tm.pTape t).length := by
  cases t with
  | z => simp [Compose.Tm.top] at ht
  | ep f r =>
    simp only [Compose.Tm.top, Option.some.injEq] at ht
    subst ht
    have hcons : Compose.Tm.cons (.ep f .z) r = .ep f r := rfl
    have heq := Compose.Tm.pTape_cons (hcons ▸ h) (Compose.Tm.nf_atom f)
    rw [hcons, Compose.Tm.sT_atom] at heq
    rw [heq, product, List.length_append]
    exact Nat.le_add_right _ _
  | pw e r =>
    simp only [Compose.Tm.top] at ht
    have hcons : Compose.Tm.cons e r = .pw e r := (Compose.Tm.nf_split h rfl).1.symm
    have heq := Compose.Tm.pTape_cons (hcons ▸ h) h.1
    rw [hcons] at heq
    rw [heq, product, List.length_append, Compose.Tm.sT, layer, List.length_append, ht]
    have h1 := tow_len_ge_bot (some b) (Compose.Tm.findN (some b) e e.sz 0)
    omega

theorem pathBlock_eps_interval_len {U : Pat} {n : ℕ} {x : O} {b : NONote}
    (u : Reaches (family epsStep n) (stem ++ U)) (blk : Block U x)
    (hl : b.repr < (ω : O) ^ (ω : O)) (hlo : ε_ b.repr ≤ x) (hhi : x < ε_ (b.repr + 1)) :
    3 + wN eC b.1 ≤ U.length := by
  obtain ⟨α, rfl⟩ := (RankLinked.ofBlock blk).power
  have hα_lo : ε_ b.repr ≤ α := by
    rw [← Compose.Tm.eps_fix b.repr] at hlo
    exact (opow_le_opow_iff_right one_lt_omega0).mp hlo
  have hα_hi : α < ε_ (b.repr + 1) := by
    rw [← Compose.Tm.eps_fix (b.repr + 1)] at hhi
    exact (opow_lt_opow_iff_right one_lt_omega0).mp hhi
  have hα_lim : α < powerLimit :=
    hα_hi.trans (base_step.normal.strictMono (isPrincipal_add_omega0_opow _ hl
      (one_lt_omega0.trans (by simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0))))
  obtain ⟨t, hnf, hval⟩ := Compose.Tm.term_exists hα_lim
  have hzone : Compose.Tm.Zone (some b) (Compose.Tm.val t) := by
    rw [hval]; exact ⟨hα_lo, hα_hi⟩
  have htop : Compose.Tm.top t = some b := (Compose.Tm.top_spec hnf).unique hzone
  have hbot_len : 3 + wN eC b.1 = (Compose.Tm.bot (some b)).length := by
    have h1 := place_len hl
    rw [atom_tape] at h1
    simpa [Compose.Tm.bot, cD] using h1.symm
  have hpt : (Compose.Tm.bot (some b)).length ≤ (Compose.Tm.pTape t).length :=
    pTape_len_ge_bot hnf htop
  have hfl := family_least epsilon_jump hnf (hval ▸ hα_lim) u (hval ▸ blk.rank)
  simp only [List.length_append] at hfl
  omega

/-- Combined length invariant on all assembled blocks. -/
def BlockBound (U : Pat) (x : O) : Prop :=
  (∀ k : ℕ, x = (ω : O) ^ (k : O) → k ≤ U.length) ∧
  (∀ b : NONote, b.repr < (ω : O) ^ (ω : O) → ε_ b.repr ≤ x → x < ε_ (b.repr + 1) →
    3 + wN eC b.1 ≤ U.length)

theorem mul_lt_eps {a α β : O} (hα : α < ε_ a) (hβ : β < ε_ a) : α * β < ε_ a := by
  have h1 : α < (ω : O) ^ (α + 1) :=
    (right_le_opow _ one_lt_omega0).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one α))
  have h2 : β < (ω : O) ^ (β + 1) :=
    (right_le_opow _ one_lt_omega0).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one β))
  have h3 : (α + 1) + (β + 1) < ε_ a := by
    have hp := isPrincipal_add_omega0_opow (ε_ a)
    rw [Compose.Tm.eps_fix] at hp
    have h1' : α + 1 < ε_ a := hp hα (one_lt_omega0.trans (omega0_lt_epsilon a))
    have h2' : β + 1 < ε_ a := hp hβ (one_lt_omega0.trans (omega0_lt_epsilon a))
    exact hp h1' h2'
  calc α * β ≤ (ω : O) ^ (α + 1) * (ω : O) ^ (β + 1) := mul_le_mul' h1.le h2.le
    _ = (ω : O) ^ ((α + 1) + (β + 1)) := (opow_add _ _ _).symm
    _ < (ω : O) ^ (ε_ a) := (opow_lt_opow_iff_right one_lt_omega0).mpr h3
    _ = ε_ a := Compose.Tm.eps_fix a

theorem mul_blockBound {U V : Pat} {x y : O} (bx : Block U x) (by_ : Block V y)
    (hx : BlockBound U x) (hy : BlockBound V y) : BlockBound (product U V) (x * y) := by
  obtain ⟨α, rfl⟩ := (RankLinked.ofBlock bx).power
  obtain ⟨β, rfl⟩ := (RankLinked.ofBlock by_).power
  have hlen : (product U V).length = U.length + V.length := by
    simp [product, Above.lift_len]
  rw [← opow_add]
  refine ⟨?_, ?_⟩
  · intro k hk
    have hab : α + β = (k : O) := (opow_right_inj one_lt_omega0).mp hk
    have hα_lt : α < ω := (le_self_add.trans_eq hab).trans_lt (natCast_lt_omega0 k)
    have hβ_lt : β < ω := (le_add_self.trans_eq hab).trans_lt (natCast_lt_omega0 k)
    obtain ⟨k₁, rfl⟩ := lt_omega0.mp hα_lt
    obtain ⟨k₂, rfl⟩ := lt_omega0.mp hβ_lt
    have hk12 : k₁ + k₂ = k := by exact_mod_cast hab
    have h1 := hx.1 k₁ rfl
    have h2 := hy.1 k₂ rfl
    omega
  · intro b hl hlo hhi
    rw [← Compose.Tm.eps_fix b.repr] at hlo
    rw [← Compose.Tm.eps_fix (b.repr + 1)] at hhi
    have hlo' : ε_ b.repr ≤ α + β := (opow_le_opow_iff_right one_lt_omega0).mp hlo
    have hhi' : α + β < ε_ (b.repr + 1) := (opow_lt_opow_iff_right one_lt_omega0).mp hhi
    by_cases hα : ε_ b.repr ≤ α
    · have h1 := hx.2 b hl ((Compose.Tm.eps_fix b.repr) ▸ (opow_le_opow_right omega0_pos hα))
        (((opow_lt_opow_iff_right one_lt_omega0).mpr (le_self_add.trans_lt hhi')).trans_eq (Compose.Tm.eps_fix _))
      omega
    · by_cases hβ : ε_ b.repr ≤ β
      · have h2 := hy.2 b hl ((Compose.Tm.eps_fix b.repr) ▸ (opow_le_opow_right omega0_pos hβ))
          (((opow_lt_opow_iff_right one_lt_omega0).mpr (le_add_self.trans_lt hhi')).trans_eq (Compose.Tm.eps_fix _))
        omega
      · exfalso
        have hp := isPrincipal_add_omega0_opow (ε_ b.repr)
        rw [Compose.Tm.eps_fix] at hp
        exact hlo'.not_gt (hp (not_le.mp hα) (not_le.mp hβ))

theorem pow_blockBound {U V : Pat} {x y : O} {d : Bool} (bx : Block U x) (by_ : Block V y)
    (hpos : 0 < U.length) (hd : d = true → U = V)
    (hx : BlockBound U x) (hy : BlockBound V y) : BlockBound (powerBody d U V) (x ^ y) := by
  obtain ⟨α, rfl⟩ := (RankLinked.ofBlock bx).power
  obtain ⟨β, rfl⟩ := (RankLinked.ofBlock by_).power
  have hα_pos : 0 < α := positive_exponent bx hpos
  have hα_one : (1 : O) ≤ α := Order.one_le_iff_pos.mpr hα_pos
  have hlenU : U.length ≤ (powerBody d U V).length := by
    cases d <;> simp [powerBody, layer, Calc.ready, relabel]
  have hlenV : V.length ≤ (powerBody d U V).length := by
    cases d
    · simp [powerBody, layer, relabel]
    · have e := hd rfl; subst e; simp [powerBody, Calc.ready]
  rw [← opow_mul]
  refine ⟨?_, ?_⟩
  · intro k hk
    have hm : α * (ω : O) ^ β = (k : O) := (opow_right_inj one_lt_omega0).mp hk
    have hβ0 : β = 0 := by
      by_contra hne
      have h1 : (1 : O) ≤ β := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
      have hge : (ω : O) ≤ α * (ω : O) ^ β := by
        calc (ω : O) = 1 * (ω : O) ^ (1 : O) := by simp
          _ ≤ α * (ω : O) ^ β := mul_le_mul' hα_one (opow_le_opow_right omega0_pos h1)
      exact (natCast_lt_omega0 k).not_ge (hge.trans_eq hm)
    subst hβ0
    rw [opow_zero, mul_one] at hm
    exact (hx.1 k (by rw [hm])).trans hlenU
  · intro b hl hlo hhi
    rw [← Compose.Tm.eps_fix b.repr] at hlo
    rw [← Compose.Tm.eps_fix (b.repr + 1)] at hhi
    have hlo' : ε_ b.repr ≤ α * (ω : O) ^ β := (opow_le_opow_iff_right one_lt_omega0).mp hlo
    have hhi' : α * (ω : O) ^ β < ε_ (b.repr + 1) := (opow_lt_opow_iff_right one_lt_omega0).mp hhi
    by_cases hα : ε_ b.repr ≤ α
    · have hα_hi : α < ε_ (b.repr + 1) :=
        (Ordinal.le_mul_left α (opow_pos _ omega0_pos)).trans_lt hhi'
      have h1 := hx.2 b hl ((Compose.Tm.eps_fix b.repr) ▸ (opow_le_opow_right omega0_pos hα))
        (((opow_lt_opow_iff_right one_lt_omega0).mpr hα_hi).trans_eq (Compose.Tm.eps_fix _))
      exact h1.trans hlenU
    · by_cases hy' : ε_ b.repr ≤ (ω : O) ^ β
      · have hy_hi : (ω : O) ^ β < ε_ (b.repr + 1) :=
          (Ordinal.le_mul_right ((ω : O) ^ β) hα_pos).trans_lt hhi'
        exact (hy.2 b hl hy' hy_hi).trans hlenV
      · exfalso
        exact hlo'.not_gt (mul_lt_eps (not_le.mp hα) (not_le.mp hy'))

theorem endHeight_le_eps {x a : O} (hω : ω ≤ x) (hlt : x < ε_ a) : endHeight x ≤ ε_ a := by
  rw [end_spec hω]
  exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.add_one_le_iff.mpr hlt)
    (Compose.Tm.eps_fix a).le

theorem eps_le_endHeight {x : O} (hω : ω ≤ x) : ε₀ ≤ endHeight x := by
  rw [end_spec hω, show (ε₀ : O) = nfp (fun y : O => (ω : O) ^ y) 0 from epsilon_zero_eq_nfp]
  exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone zero_le
    (nfp_fp (isNormal_opow one_lt_omega0) _).le

theorem endHeight_mono_ge {x y : O} (hω : ω ≤ x) (hxy : x ≤ y) : endHeight x ≤ endHeight y := by
  rw [end_spec hω, end_spec (hω.trans hxy)]
  exact nfp_le_fp (isNormal_opow one_lt_omega0).monotone
    ((Order.succ_le_succ hxy).trans (le_nfp _ _))
    (nfp_fp (isNormal_opow one_lt_omega0) _).le

theorem eps_floor {x : O} (h : ε₀ ≤ x) : ∃ β : O, ε_ β ≤ x ∧ x < ε_ (β + 1) := by
  have hne : {γ : O | x < ε_ γ}.Nonempty :=
    ⟨x + 1, (lt_add_one x).trans_le (base_step.normal.strictMono.id_le _)⟩
  set γ := sInf {γ : O | x < ε_ γ}
  have hγ_mem : x < ε_ γ := csInf_mem hne
  rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨β, hβ⟩ | hlim
  · rw [h0] at hγ_mem; exact absurd h hγ_mem.not_ge
  · have hβ_lt : β < γ := hβ ▸ Order.lt_succ β
    have hβ_le : ε_ β ≤ x := by
      by_contra hgt
      exact hβ_lt.not_ge (csInf_le (OrderBot.bddBelow (s := {γ : O | x < ε_ γ})) (not_le.mp hgt))
    exact ⟨β, hβ_le, by rw [← Order.succ_eq_add_one, hβ]; exact hγ_mem⟩
  · obtain ⟨δ, hδ, hxδ⟩ := (base_step.normal.lt_iff_exists_lt hlim).mp hγ_mem
    exact absurd (csInf_le (OrderBot.bddBelow (s := {γ : O | x < ε_ γ})) hxδ) hδ.not_ge

theorem next_blockBound {U : Pat} {x : O} (bx : Block U x) (hpos : 0 < U.length)
    (hx : BlockBound U x) : BlockBound (Product.advance U) (endHeight x) := by
  have hlen : (Product.advance U).length = U.length + 2 := by
    simp [Product.advance, closeAt]
  have hω : ω ≤ x := by
    obtain ⟨α, rfl⟩ := (RankLinked.ofBlock bx).power
    simpa using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (positive_exponent bx hpos))
  have hend_ge : ε₀ ≤ endHeight x := eps_le_endHeight hω
  refine ⟨?_, ?_⟩
  · intro k hk
    exfalso
    have hlt : (ω : O) ^ (k : O) < ε₀ := by
      have hk_lt : (k : O) < ε₀ := (natCast_lt_omega0 k).trans (omega0_lt_epsilon 0)
      exact ((opow_lt_opow_iff_right one_lt_omega0).mpr hk_lt).trans_eq (Compose.Tm.eps_fix 0)
    exact hlt.not_ge (hend_ge.trans_eq hk)
  · intro b hl hlo hhi
    by_cases hx0 : x < ε₀
    · have hend : endHeight x = ε₀ := le_antisymm (endHeight_le_eps hω hx0) hend_ge
      rw [hend] at hlo
      have hb0 : b.repr = 0 := le_antisymm
        ((base_step.normal.strictMono.le_iff_le).mp hlo) zero_le
      have hb_eq : b.1 = .zero := by
        haveI := b.2
        haveI : ONote.zero.NF := ONote.NF.zero
        exact ONote.repr_inj.mp (show (b.1).repr = ONote.zero.repr by simpa [ONote.repr] using (show (b.1).repr = 0 from hb0))
      rw [hb_eq]
      simp [wN]; omega
    · have hx_ge : ε₀ ≤ x := not_lt.mp hx0
      obtain ⟨β, hβ_lo, hβ_hi⟩ := eps_floor hx_ge
      have hend : endHeight x = ε_ (β + 1) :=
        le_antisymm (endHeight_le_eps hω hβ_hi)
          ((end_epsilon β) ▸ endHeight_mono_ge (omega0_lt_epsilon β).le hβ_lo)
      rw [hend] at hlo hhi
      have hb_eq : b.repr = β + 1 := le_antisymm
        (base_step.normal.strictMono.le_iff_le.mp hlo)
        (Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp hhi))
      have hβ_lt_ωω : β < (ω : O) ^ (ω : O) :=
        (lt_add_one β).trans (hb_eq ▸ hl)
      have hβ_lt_ε0 : β < ε₀ :=
        hβ_lt_ωω.trans (((opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 0)).trans_eq
          (Compose.Tm.eps_fix 0))
      obtain ⟨b₀, hb₀⟩ := Compose.Tm.note_exists hβ_lt_ε0
      have hb_sum : b.1 = b₀.1 + ONote.oadd .zero 1 .zero := by
        haveI : (ONote.oadd .zero 1 .zero).NF := by decide
        haveI := b₀.2
        haveI := b.2
        refine ONote.repr_inj.mp ?_
        rw [ONote.repr_add]
        have h1 : (b₀.1).repr = β := hb₀
        have h2 : (b.1).repr = β + 1 := hb_eq
        rw [h1, h2]; simp [ONote.repr]
      have hw : wN eC b.1 ≤ wN eC b₀.1 + 2 := by
        rw [hb_sum]
        have h1 := wN_add eC b₀.1 (ONote.oadd .zero 1 .zero)
        have h2 : wN eC (ONote.oadd .zero 1 .zero) = 2 := by decide
        omega
      have ih_u := hx.2 b₀ (hb₀.symm ▸ hβ_lt_ωω) (hb₀.symm ▸ hβ_lo) (hb₀.symm ▸ hβ_hi)
      omega

theorem index_blockBound {U V : Pat} {a y : O} (_bu : Block U (ε_ a)) (bv : Block V y)
    (hy_lt : y < (ω : O) ^ (ω : O)) (hu : BlockBound U (ε_ a)) (hv : BlockBound V y) :
    BlockBound (U ++ Product.placed epsStep V (slot U)) (ε_ (a + y)) := by
  have hlen : (U ++ Product.placed epsStep V (slot U)).length = U.length + 2 + V.length := by
    simp [Product.placed, relabel, epsStep]
    omega
  refine ⟨?_, ?_⟩
  · intro k hk
    exfalso
    have hlt : (ω : O) ^ (k : O) < ε_ (a + y) :=
      (((opow_lt_opow_iff_right one_lt_omega0).mpr
        ((natCast_lt_omega0 k).trans (omega0_lt_epsilon 0))).trans_eq
        (Compose.Tm.eps_fix 0)).trans_le (base_step.normal.monotone zero_le)
    exact hlt.ne hk.symm
  · intro b hl hlo hhi
    have hb_eq : b.repr = a + y := le_antisymm
      (base_step.normal.strictMono.le_iff_le.mp hlo)
      (Order.lt_add_one_iff.mp (base_step.normal.strictMono.lt_iff_lt.mp hhi))
    obtain ⟨β, rfl⟩ := (RankLinked.ofBlock bv).power
    have hβ_lt : β < ω := (opow_lt_opow_iff_right one_lt_omega0).mp hy_lt
    obtain ⟨k, rfl⟩ := lt_omega0.mp hβ_lt
    have hk_v : k ≤ V.length := hv.1 k rfl
    have ha_lt_ωω : a < (ω : O) ^ (ω : O) := le_self_add.trans_lt (hb_eq ▸ hl)
    have ha_lt_ε0 : a < ε₀ :=
      ha_lt_ωω.trans (((opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 0)).trans_eq
        (Compose.Tm.eps_fix 0))
    obtain ⟨a₀, ha₀⟩ := Compose.Tm.note_exists ha_lt_ε0
    have ha_u : 3 + wN eC a₀.1 ≤ U.length :=
      hu.2 a₀ (ha₀.symm ▸ ha_lt_ωω) (ha₀.symm ▸ le_rfl)
        (ha₀.symm ▸ base_step.normal.strictMono (lt_add_one a))
    haveI hk_nf : (ONote.ofNat k).NF := by
      cases k with
      | zero => exact ONote.NF.zero
      | succ m => exact ONote.NF.oadd ONote.NF.zero ⟨m + 1, Nat.succ_pos m⟩ ONote.NFBelow.zero
    haveI hek_nf : (ONote.oadd (ONote.ofNat k) 1 .zero).NF :=
      ONote.NF.oadd hk_nf 1 ONote.NFBelow.zero
    have hek_repr : (ONote.oadd (ONote.ofNat k) 1 .zero).repr = (ω : O) ^ (k : O) := by
      simp [ONote.repr, ONote.repr_ofNat]
    have hb_sum : b.1 = a₀.1 + ONote.oadd (ONote.ofNat k) 1 .zero := by
      haveI := b.2
      haveI := a₀.2
      refine ONote.repr_inj.mp ?_
      rw [ONote.repr_add]
      have h1 : (a₀.1).repr = a := ha₀
      have h2 : (b.1).repr = a + (ω : O) ^ (k : O) := hb_eq
      rw [h1, h2, hek_repr]
    have hek_cost : wN eC (ONote.oadd (ONote.ofNat k) 1 .zero) = 2 + k := by
      simp only [wN, PNat.val_ofNat, one_mul, add_zero]
      cases k with
      | zero => decide
      | succ m =>
        have hne : ONote.ofNat (m + 1) ≠ omegaNote.1 := by intro h; cases h
        rw [eC, if_neg hne]
        simp [ONote.ofNat, nN]
    have hw : wN eC b.1 ≤ wN eC a₀.1 + (2 + k) := by
      rw [hb_sum, ← hek_cost]
      exact wN_add eC a₀.1 _
    omega

theorem blocks_bound : ∀ {l : Label} {x : O},
    blocks.Builds l → ValueBlock l.1 l.2 x → BlockBound l.1 x := by
  intro l x hb
  induction hb generalizing x with
  | @leaf i v p =>
    obtain ⟨U, j⟩ := v
    intro hv
    change Trial.Hits (blockStart i) (U, j) at p
    rw [blockStart] at p
    split at p
    · -- pureBlock
      unfold pureBlock at p
      split at p
      next hcond =>
        obtain ⟨_, hpure⟩ := Bool.and_eq_true_iff.mp hcond
        obtain ⟨hval, hpur⟩ := pureOK_iff.mp hpure
        obtain ⟨rfl, _⟩ := Prod.mk.inj ((Trial.ret_hits _).unique p)
        have hx_lt_ε0 : x < ε₀ := by
          have := hasRankRaw_unique (PointerCover.Stack.score_exact hval hpur) hv.block.rank
          rw [← this]; exact note_small (PointerCover.Stack.score _).val
        refine ⟨fun k hk => pure_opow_nat_len hval hpur (hk ▸ hv.block.rank), ?_⟩
        intro b _ hlo _
        exfalso
        exact hx_lt_ε0.not_ge ((base_step.normal.monotone zero_le).trans hlo)
      next => exact p.impossible.elim
    · -- pathBlock
      unfold pathBlock at p
      obtain ⟨k, hp, ht⟩ := p.split
      split at ht
      next hcond =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj ((Trial.ret_hits _).unique ht)
        obtain ⟨n, hreach⟩ := (endpoint_iff epsilon_jump).mp ⟨k, hp⟩
        refine ⟨fun m hm => pathBlock_opow_nat_len hreach (hm ▸ hv.block.rank), ?_⟩
        intro b hl hlo hhi
        exact pathBlock_eps_interval_len hreach hv.block hl hlo hhi
      next => exact ht.impossible.elim
  | @join i u v w hu hv hjoin ihu ihv =>
    obtain ⟨U, ij⟩ := u
    obtain ⟨V, kl⟩ := v
    obtain ⟨W, mn⟩ := w
    intro hw
    obtain ⟨x₁, vx⟩ := blocks_ok hu
    obtain ⟨x₂, vy⟩ := blocks_ok hv
    have bx := ihu vx
    have by_ := ihv vy
    cases i with
    | zero =>
      have hg := vx.mul vy
      obtain ⟨k', hk', vk'⟩ := hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk'.unique hjoin)
      have hx_eq : x = x₁ * x₂ := hasRankRaw_unique hw.block.rank vk'.block.rank
      subst hx_eq
      exact mul_blockBound vx.block vy.block bx by_
    | succ i => cases i with
      | zero =>
        change Trial.Hits (if 0 < U.length then emitPow false (U, ij) (V, kl) else Trial.fail _) (W, mn) at hjoin
        split at hjoin
        next hpos =>
          have hg := vx.pow vy hpos false (by simp)
          obtain ⟨k', hk', vk'⟩ := hg
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk'.unique hjoin)
          have hx_eq : x = x₁ ^ x₂ := hasRankRaw_unique hw.block.rank vk'.block.rank
          subst hx_eq
          exact pow_blockBound (d := false) vx.block vy.block hpos (by simp) bx by_
        next => exact hjoin.impossible.elim
      | succ i => cases i with
        | zero =>
          change Trial.Hits (if 0 < U.length then emitPow true (U, ij) (U, ij) else Trial.fail _) (W, mn) at hjoin
          split at hjoin
          next hpos =>
            have hg := vx.pow vx hpos true (fun _ => rfl)
            obtain ⟨k', hk', vk'⟩ := hg
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk'.unique hjoin)
            have hx_eq : x = x₁ ^ x₁ := hasRankRaw_unique hw.block.rank vk'.block.rank
            subst hx_eq
            exact pow_blockBound (d := true) vx.block vx.block hpos (fun _ => rfl) bx bx
          next => exact hjoin.impossible.elim
        | succ i => cases i with
          | zero =>
            change Trial.Hits (if 0 < U.length then emitNext (U, ij) else Trial.fail _) (W, mn) at hjoin
            split at hjoin
            next hpos =>
              have hg := vx.next hpos
              obtain ⟨k', hk', vk'⟩ := hg
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk'.unique hjoin)
              have hx_eq : x = endHeight x₁ := hasRankRaw_unique hw.block.rank vk'.block.rank
              subst hx_eq
              exact next_blockBound vx.block hpos bx
            next => exact hjoin.impossible.elim
          | succ i =>
            change Trial.Hits (emitIndex (U, ij) (V, kl)) (W, mn) at hjoin
            unfold emitIndex at hjoin
            split at hjoin
            next hcond =>
              obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hcond
              obtain ⟨a, ha, _⟩ := (fixedGuard_iff epsilon_jump (ij := ij)).mp hs
              obtain ⟨y', hy', hy_lt⟩ := (indexGuard_iff epsilon_jump (ij := kl)).mp ht
              have hx1 : x₁ = ε_ a := qi_same vx.name ha
              have hx2 : x₂ = y' := qi_same vy.name hy'
              subst hx1; subst hx2
              have hg := vx.index vy hy_lt
              obtain ⟨k', hk', vk'⟩ := hg
              unfold emitIndex at hk'
              rw [if_pos hcond] at hk'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hk'.unique hjoin)
              have hx_eq : x = ε_ (a + x₂) := hasRankRaw_unique hw.block.rank vk'.block.rank
              subst hx_eq
              exact index_blockBound vx.block vy.block hy_lt bx by_
            next => exact hjoin.impossible.elim

/-- **Factor-1 lower bound for all assembled blocks (`OrdZ.block`)** at any rank in
`[ε_ f.repr, ε_ (f.repr + 1))` with `f.repr < ω^ω`. -/
theorem assembled_low_bound {U : Pat} {x : O} {f : NONote} (h : Assembled U x)
    (hl : f.repr < (ω : O) ^ (ω : O)) (hlo : ε_ f.repr ≤ x) (hhi : x < ε_ (f.repr + 1)) :
    6 + wN eC f.1 ≤ (stem ++ U).length := by
  obtain ⟨ij, hb, hv⟩ := h
  have hbb := (blocks_bound hb hv).2 f hl hlo hhi
  dsimp only at hbb
  have hs : stem.length = 3 := by decide
  rw [List.length_append, hs]
  omega

/-- **`ThirdOn` holds (with factor 1) for all `OrdZ.block` tapes.** -/
theorem third_assembled : ThirdOn fun P => ∃ U x, P = stem ++ U ∧ Assembled U x := by
  intro f _ h8 P ⟨U, x, hP, ha⟩ _ r
  subst hP
  have hx : x = ε_ f.repr := hasRankRaw_unique ha.block.rank r
  subst hx
  have hl : f.repr < (ω : O) ^ (ω : O) :=
    base_step.normal.strictMono.lt_iff_lt.mp ha.bound
  have h1 := assembled_low_bound ha hl le_rfl (base_step.normal.strictMono (lt_add_one f.repr))
  omega

/-! ## Section 3: `OrdZNoBack`, `OrdZFlat`, and exact reduction of `Open.ThirdJoint` -/

theorem clear_lt_eps0 {P : Pat} {x : O} (v : Valid P) (c : Clear P) (r : HasRankRaw P x) :
    x < ε₀ := by
  obtain ⟨_, _, rm⟩ := noteFor_sound (noteFor_complete v c)
  rw [hasRankRaw_unique r rm]
  exact note_small _

theorem wN_ge_eight_eps_gt_eps0 {f : NONote} (h8 : 8 ≤ wN eC f.1) : ε₀ < ε_ f.repr := by
  have hne : f.repr ≠ 0 := by
    intro h0
    haveI := f.2
    haveI : ONote.zero.NF := ONote.NF.zero
    have hf0 : f.1 = .zero := ONote.repr_inj.mp (by simpa [ONote.repr] using (show (f.1).repr = 0 from h0))
    rw [hf0] at h8
    simp [wN] at h8
  exact base_step.normal.strictMono (pos_iff_ne_zero.mpr hne)

/-- All 5 non-`back` constructors of `OrdZ`: `base`, `block`, `clear`, `add`, `times`. -/
inductive OrdZNoBack : Pat → Prop
  | base {U : Pat} (h : TreeBase U) : OrdZNoBack (stem ++ U)
  | block {U : Pat} {x : O} (h : Assembled U x) : OrdZNoBack (stem ++ U)
  | clear {P : Pat} (v : Valid P) (c : Clear P) : OrdZNoBack P
  | add {U D : Pat} (u : OrdZNoBack U) (v : OrdZNoBack (base ++ D))
      (s : Stable U) (h : Isolated D) : OrdZNoBack (inflate U D)
  | times {D : Pat} (u : OrdZNoBack (base ++ D)) (s : Stable (base ++ D))
      (h : Isolated D) (l : 0 < D.length) : OrdZNoBack (omegaPointer D)

theorem OrdZNoBack.toOrdZ {P : Pat} (h : OrdZNoBack P) : OrdZ P := by
  induction h with
  | base h => exact .base h
  | block h => exact .block h
  | clear v c => exact .clear v c
  | add _ _ s d ihu ihv => exact .add ihu ihv s d
  | times _ s d l ihu => exact .times ihu s d l

theorem inflate_len_ge_left (U D : Pat) : U.length ≤ (inflate U D).length := by
  simp [inflate, Walk.lift_len]

theorem inflate_len_ge_right {U D : Pat} (v : Valid U) : (base ++ D).length ≤ (inflate U D).length := by
  have hb := v.base_len
  simp only [inflate, List.length_append, Walk.lift_len, show base.length = 2 from rfl]
  omega

theorem omegaPointer_len_ge (D : Pat) : (base ++ D).length ≤ (omegaPointer D).length := by
  simp [omegaPointer]

/-- **Factor-1 lower bound on all 5 non-`back` constructors of `OrdZ`.** -/
theorem third_noBack_one {f : NONote} (att : Att (.low f)) (h8 : 8 ≤ wN eC f.1)
    {P : Pat} (h : OrdZNoBack P) (r : HasRankRaw P (ε_ f.repr)) :
    6 + wN eC f.1 ≤ P.length := by
  induction h with
  | @base U hb =>
    obtain ⟨Q₀, _, _, _, lQ₀, hmin⟩ := class_flat att
    exact lQ₀ ▸ hmin (stem ++ U) ⟨U, rfl, hb⟩ r
  | @block U x ha =>
    have hx : x = ε_ f.repr := hasRankRaw_unique ha.block.rank r
    subst hx
    have hl : f.repr < (ω : O) ^ (ω : O) := base_step.normal.strictMono.lt_iff_lt.mp ha.bound
    exact assembled_low_bound ha hl le_rfl (base_step.normal.strictMono (lt_add_one f.repr))
  | clear v c =>
    exfalso
    exact (wN_ge_eight_eps_gt_eps0 h8).not_gt (clear_lt_eps0 v c r)
  | @add U D u v s d ihu ihv =>
    obtain ⟨a, b, ra, rb, hab⟩ := Joint.sum_parts u.toOrdZ.valid s v.toOrdZ.valid d r
    by_cases ha : a = ε_ f.repr
    · exact (ihu (ha ▸ ra)).trans (inflate_len_ge_left U D)
    · by_cases hb : b = ε_ f.repr
      · exact (ihv (hb ▸ rb)).trans (inflate_len_ge_right u.toOrdZ.valid)
      · exfalso
        have ha_lt : a < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_self_add) ha
        have hb_lt : b < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_add_self) hb
        have hp := isPrincipal_add_omega0_opow (ε_ f.repr)
        rw [Compose.Tm.eps_fix] at hp
        exact (hp ha_lt hb_lt).ne hab.symm
  | @times D u s d l ihu =>
    obtain ⟨a, ra, haω⟩ := Joint.omega_part u.toOrdZ.valid s d l r
    have ha : a = ε_ f.repr := by
      by_contra hne
      have ha_lt : a < ε_ f.repr :=
        lt_of_le_of_ne (haω ▸ Ordinal.le_mul_left a omega0_pos) hne
      exact (mul_lt_eps ha_lt (omega0_lt_epsilon f.repr)).ne haω.symm
    exact (ihu (ha ▸ ra)).trans (omegaPointer_len_ge D)

/-- **`ThirdOn` holds on `OrdZNoBack` (immediate corollary of `third_noBack_one`).** -/
theorem third_noBack : ThirdOn OrdZNoBack := by
  intro f att h8 P h _ r
  have := third_noBack_one att h8 h r
  omega

/-- Closure of `OrdZNoBack` under arbitrary unary-call ancestors of flat `OrdZNoBack` tapes
(without `Stable P.dropLast`), plus `OrdZ.add` and `OrdZ.times` above them. -/
inductive OrdZFlat : Pat → Prop
  | noBack {P : Pat} (h : OrdZNoBack P) : OrdZFlat P
  | backFlat {P Q : Pat} (v : Valid P) (hU : Relation.ReflTransGen Calc.Unary P Q)
      (hQ : OrdZNoBack Q) (hF : FlatTape Q) : OrdZFlat P
  | add {U D : Pat} (u : OrdZFlat U) (v : OrdZFlat (base ++ D))
      (s : Stable U) (h : Isolated D) : OrdZFlat (inflate U D)
  | times {D : Pat} (u : OrdZFlat (base ++ D)) (s : Stable (base ++ D))
      (h : Isolated D) (l : 0 < D.length) : OrdZFlat (omegaPointer D)

theorem OrdZFlat.toOrdZ {P : Pat} (h : OrdZFlat P) : OrdZ P := by
  induction h with
  | noBack h => exact h.toOrdZ
  | @backFlat P Q v hU hQ _ =>
    induction hU using Relation.ReflTransGen.head_induction_on with
    | refl => exact hQ.toOrdZ
    | @head A B u hBC ih =>
      exact .back (ih (raw_call_valid v (Joint.unary_step u))) v u
  | add _ _ s d ihu ihv => exact .add ihu ihv s d
  | times _ s d l ihu => exact .times ihu s d l

/-- **`ThirdOn` holds unconditionally on `OrdZFlat`.** -/
theorem third_ordZFlat : ThirdOn OrdZFlat := by
  intro f att h8 P h _ r
  induction h with
  | noBack h =>
    have := third_noBack_one att h8 h r
    omega
  | @backFlat P Q v hU hQ hF =>
    have hlim : Order.IsSuccLimit (ε_ f.repr) := by
      rw [← Compose.Tm.eps_fix f.repr]
      refine isSuccLimit_opow_left isSuccLimit_omega0 ?_
      exact ((opow_pos (ε_ f.repr) omega0_pos).trans_eq (Compose.Tm.eps_fix f.repr)).ne'
    have rQ : HasRankRaw Q (ε_ f.repr) := reflTransGen_unary_rank_limit hlim hU r
    have hlen : 6 + wN eC f.1 ≤ Q.length := third_noBack_one att h8 hQ rQ
    rcases calls_bound_unstab hF v hU with h1 | h2 | h3 <;> omega
  | @add U D u v s d ihu ihv =>
    obtain ⟨a, b, ra, rb, hab⟩ := Joint.sum_parts u.toOrdZ.valid s v.toOrdZ.valid d r
    by_cases ha : a = ε_ f.repr
    · have := ihu u.toOrdZ.valid (ha ▸ ra); have := inflate_len_ge_left U D; omega
    · by_cases hb : b = ε_ f.repr
      · have := ihv v.toOrdZ.valid (hb ▸ rb); have := @inflate_len_ge_right U D u.toOrdZ.valid; omega
      · exfalso
        have ha_lt : a < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_self_add) ha
        have hb_lt : b < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_add_self) hb
        have hp := isPrincipal_add_omega0_opow (ε_ f.repr)
        rw [Compose.Tm.eps_fix] at hp
        exact (hp ha_lt hb_lt).ne hab.symm
  | @times D u s d l ihu =>
    obtain ⟨a, ra, haω⟩ := Joint.omega_part u.toOrdZ.valid s d l r
    have ha : a = ε_ f.repr := by
      by_contra hne
      have ha_lt : a < ε_ f.repr :=
        lt_of_le_of_ne (haω ▸ Ordinal.le_mul_left a omega0_pos) hne
      exact (mul_lt_eps ha_lt (omega0_lt_epsilon f.repr)).ne haω.symm
    have := ihu u.toOrdZ.valid (ha ▸ ra); have := omegaPointer_len_ge D; omega

/-- A non-`back` head of an `OrdZ` derivation. -/
def OrdZHead (Q : Pat) : Prop :=
  (∃ U, Q = stem ++ U ∧ TreeBase U) ∨
  (∃ U x, Q = stem ++ U ∧ Assembled U x) ∨
  (Valid Q ∧ Clear Q) ∨
  (∃ U D, Q = inflate U D ∧ OrdZ U ∧ OrdZ (base ++ D) ∧ Stable U ∧ Isolated D) ∨
  (∃ D, Q = omegaPointer D ∧ OrdZ (base ++ D) ∧ Stable (base ++ D) ∧ Isolated D ∧ 0 < D.length)

theorem OrdZHead.toOrdZ {Q : Pat} (h : OrdZHead Q) : OrdZ Q := by
  rcases h with ⟨U, rfl, hb⟩ | ⟨U, x, rfl, ha⟩ | ⟨v, c⟩ | ⟨U, D, rfl, u, v, s, d⟩ | ⟨D, rfl, u, s, d, l⟩
  · exact .base hb
  · exact .block ha
  · exact .clear v c
  · exact .add u v s d
  · exact .times u s d l

theorem ordZ_peel_back {P : Pat} (h : OrdZ P) :
    ∃ Q, Relation.ReflTransGen Calc.Unary P Q ∧ OrdZHead Q := by
  induction h with
  | base h => exact ⟨_, .refl, Or.inl ⟨_, rfl, h⟩⟩
  | block h => exact ⟨_, .refl, Or.inr (Or.inl ⟨_, _, rfl, h⟩)⟩
  | clear v c => exact ⟨_, .refl, Or.inr (Or.inr (Or.inl ⟨v, c⟩))⟩
  | add u v s d _ _ => exact ⟨_, .refl, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, u, v, s, d⟩)))⟩
  | times u s d l _ => exact ⟨_, .refl, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, u, s, d, l⟩)))⟩
  | back _ _ w ih =>
    obtain ⟨Q, hU, hH⟩ := ih
    exact ⟨Q, .head w hU, hH⟩

/-- **Exact reduction of `RoadCrossRoot.Open.ThirdJoint`**:
`ThirdJoint` holds if and only if it holds on unary-call chains `ReflTransGen Calc.Unary P Q`
ending at a non-`back` `OrdZ` head `Q` that is not a flat `OrdZNoBack` tape. -/
theorem thirdJoint_of_back
    (hBack : ∀ f : NONote, Att (.low f) → 8 ≤ wN eC f.1 →
      ∀ P Q, Valid P → Relation.ReflTransGen Calc.Unary P Q →
        OrdZHead Q → ¬ (OrdZNoBack Q ∧ FlatTape Q) →
        HasRankRaw P (ε_ f.repr) → 6 + wN eC f.1 + 16 ≤ 3 * P.length) :
    Open.ThirdJoint := by
  intro f att h8 P h _ r
  induction h with
  | base hb =>
    have := third_noBack_one att h8 (.base hb) r
    omega
  | block ha =>
    have := third_noBack_one att h8 (.block ha) r
    omega
  | clear v c =>
    exfalso
    exact (wN_ge_eight_eps_gt_eps0 h8).not_gt (clear_lt_eps0 v c r)
  | @add U D u v s d ihu ihv =>
    obtain ⟨a, b, ra, rb, hab⟩ := Joint.sum_parts u.valid s v.valid d r
    by_cases ha : a = ε_ f.repr
    · have := ihu u.valid (ha ▸ ra); have := inflate_len_ge_left U D; omega
    · by_cases hb : b = ε_ f.repr
      · have := ihv v.valid (hb ▸ rb); have := @inflate_len_ge_right U D u.valid; omega
      · exfalso
        have ha_lt : a < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_self_add) ha
        have hb_lt : b < ε_ f.repr := lt_of_le_of_ne (hab ▸ le_add_self) hb
        have hp := isPrincipal_add_omega0_opow (ε_ f.repr)
        rw [Compose.Tm.eps_fix] at hp
        exact (hp ha_lt hb_lt).ne hab.symm
  | @times D u s d l ihu =>
    obtain ⟨a, ra, haω⟩ := Joint.omega_part u.valid s d l r
    have ha : a = ε_ f.repr := by
      by_contra hne
      have ha_lt : a < ε_ f.repr :=
        lt_of_le_of_ne (haω ▸ Ordinal.le_mul_left a omega0_pos) hne
      exact (mul_lt_eps ha_lt (omega0_lt_epsilon f.repr)).ne haω.symm
    have := ihu u.valid (ha ▸ ra); have := omegaPointer_len_ge D; omega
  | @back P Q q v w _ =>
    obtain ⟨R, hUR, hH⟩ := ordZ_peel_back q
    have hPR : Relation.ReflTransGen Calc.Unary P R := .head w hUR
    by_cases hflat : OrdZNoBack R ∧ FlatTape R
    · exact third_ordZFlat f att h8 P (.backFlat v hPR hflat.1 hflat.2) v r
    · exact hBack f att h8 P R v hPR hH hflat r

end LogicUnity.CrossRepo.GeminiCrossRootThirdJoint

#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.calls_bound_unstab
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_calls_unstab
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.assembled_low_bound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_assembled
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_noBack_one
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_noBack
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_ordZFlat
#print axioms LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.thirdJoint_of_back
