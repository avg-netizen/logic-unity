import LogicUnity.CrossRepo.ClaudeRank2Sum

/-!
# RANK (W): Arbitrary-width `NodeFree` finiteness collapse and exact isolated-shell width calibration

For Active 2 (RANK (W), components 4, 6, 8), this file establishes:

1. **Arbitrary-width `NodeFree` finiteness collapse (no `Stable`, no width bound)**:
   Let `HighOrRoot r` mean that `r` is either `High r.1` (all entries `≥ 3`, arbitrary length) or a
   native root `([0, 1, 2] ++ z, 2)` with `z.length = 2` and `High z`, and let `NodeFree D` mean
   `∀ r ∈ D, HighOrRoot r`. Even under arbitrary width and active `fullcomp` completions, `NodeFree`
   is preserved by `.del`, `.succ`, and `M`, forbids `.limit`, and forces
   `HasRankRaw (base ++ D) a → a < ω`.
   Similarly, `HighOnly D` (`∀ r ∈ D, High r.1`) is preserved by `.del` and `M`, forbids `.succ`
   and `.limit`, and forces `HasRankRaw (base ++ D) a → a = 0`.

2. **Exact isolated-shell width calibration (`isoSup n`, unconditional in ZFC)**:
   - `n ≤ 4`: `isoSup n = 0`.
   - `n = 5`: `isoSup 5 = ω` (exact equality; upper bound from `NodeFree`, lower bound from
     repeated `Above.leaf` via `RawIsolatedProduct.repeated_isolated`).
   - Sharp unconditional width-5 trichotomy:
     `1 = linkedSup 5 < ω = isoSup 5 < ε₀ ≤ narrowSup 5`.
   - Seam-crossing necessity at width 5: every valid width-5 tape `base ++ D` of rank `a ≥ ω`
     must contain a row `r ∈ D` with `¬ Shell r`.

3. **Width `n ≥ 6` isolated-shell and narrow closure laws**:
   - Unconditional `× ω` closure for `isoSup n` (`n ≥ 6`): `x < isoSup n → x * ω < isoSup n`
     (via `RawIsolatedProduct.omegaPointer`, which stays within width `max 6 n = n` and `Isolated`).
   - Unconditional `blockSup n ≤ isoSup n ≤ narrowSup n` (`n ≥ 6`), yielding
     `nextOf (top ε) coreBound ≤ isoSup 6` and `ω < isoSup 6`.
   - Under `LinkedRankedAt n` (`n ≥ 6`): `isoSup n = narrowSup n`, and `narrowSup n` is closed
     under `x ↦ x * ω` (extending `ClaudeRank2Sum.narrow_principal`).
-/

namespace LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport
open RawAncestrySignatures RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Product
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open RoadRankA RoadRankB RoadRankC ClaudeRank2Linked ClaudeRank2Sum
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {P Q D E : Pat} {r s t : Row × ℕ} {i j k m n : ℕ} {a b c x y : O}

/-! ### 1. `HighOnly` and `NodeFree` predicates -/

/-- A row after `base` that is either entirely `High` (entries `≥ 3`, arbitrary length) or a
native root `([0, 1, 2] ++ z, 2)` of length 5. -/
def HighOrRoot (r : Row × ℕ) : Prop :=
  High r.1 ∨ ∃ z : Row, z.length = 2 ∧ High z ∧ r = ([0, 1, 2] ++ z, 2)

/-- Suffix invariant: every row after `base` is `High` or a native root (no `Shell.node` or
`Shell.mixed` rows, and no seam-crossing rows). -/
def NodeFree (D : Pat) : Prop := ∀ r ∈ D, HighOrRoot r

/-- Stronger suffix invariant: every row after `base` is `High` (all entries `≥ 3`). -/
def HighOnly (D : Pat) : Prop := ∀ r ∈ D, High r.1

theorem HighOnly.toNodeFree (h : HighOnly D) : NodeFree D :=
  fun r hr => Or.inl (h r hr)

theorem HighOrRoot.toShell (h : HighOrRoot r) : Shell r := by
  rcases h with hi | ⟨z, len, hz, rfl⟩
  · exact .high hi
  · exact .root len hz

theorem NodeFree.toIsolated (h : NodeFree D) : Isolated D :=
  fun r hr => (h r hr).toShell

theorem NodeFree.of_isolated_width5 (iso : Isolated D) (w : ∀ r ∈ D, r.1.length ≤ 5) :
    NodeFree D := by
  intro r hr
  have len := w r hr
  cases iso r hr with
  | high hi => exact Or.inl hi
  | root l hz => exact Or.inr ⟨_, l, hz, rfl⟩
  | node l _ => simp [l] at len
  | mixed _ fit _ => simp at len; omega

theorem HighOnly.of_isolated_width4 (iso : Isolated D) (w : ∀ r ∈ D, r.1.length ≤ 4) :
    HighOnly D := by
  intro r hr
  have len := w r hr
  cases iso r hr with
  | high hi => exact hi
  | root l _ => simp [l] at len
  | node l _ => simp [l] at len
  | mixed _ fit _ => simp at len; omega

/-! ### 2. Preservation of `NodeFree` and `HighOnly` under copying -/

private theorem high_optMap_apEntry {i : ℕ} {t : Row × ℕ} (u : RowAt i t) (ht : High t.1) :
    ∀ {xs ys : Row}, High xs → optMap (apEntry t.1 t.2) xs = some ys →
      ys.length = xs.length ∧ High ys
  | [], ys, _, h => by
    simp [optMap] at h
    subst h
    exact ⟨rfl, fun _ m => by simp at m⟩
  | x :: xs, ys, hx, h => by
    simp only [optMap] at h
    cases e1 : apEntry t.1 t.2 x with
    | none => simp [e1] at h
    | some y =>
      rw [e1] at h
      cases e2 : optMap (apEntry t.1 t.2) xs with
      | none => simp [e2] at h
      | some zs =>
        rw [e2] at h
        simp only [Option.some.injEq] at h
        subst h
        have hy : 3 ≤ y := sends_high u ht (hx x (by simp)) e1
        obtain ⟨hl, hz⟩ := high_optMap_apEntry u ht (fun a ha => hx a (by simp [ha])) e2
        refine ⟨by simp [hl], ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hy
        · exact hz a ha

private theorem remap_high {i : ℕ} {t : Row × ℕ} (u : RowAt i t) (ht : High t.1)
    {s q : Row × ℕ} (hs : High s.1) (hq : remap t s = some q) : High q.1 := by
  unfold remap at hq
  cases ea : ap s.1 t.1 t.2 with
  | none => simp [ea] at hq
  | some ys =>
    rw [ea] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    subst hq
    unfold ap at ea
    split at ea
    · simp at ea
    · exact (high_optMap_apEntry u ht hs ea).2

private theorem remap_highOrRoot {i : ℕ} {t : Row × ℕ} (u : RowAt i t) (ht : High t.1)
    {s q : Row × ℕ} (hs : HighOrRoot s) (hq : remap t s = some q) : HighOrRoot q := by
  rcases hs with hi | ⟨z, len, hz, rfl⟩
  · exact Or.inl (remap_high u ht hi hq)
  · unfold remap at hq
    cases ea : ap ([0, 1, 2] ++ z) t.1 t.2 with
    | none =>
      rw [ea] at hq
      simp at hq
    | some ys =>
      rw [ea] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      unfold ap at ea
      split at ea
      · simp at ea
      · simp only [List.cons_append, List.nil_append, optMap,
          keep_low u ht (by decide : 0 < 3), keep_low u ht (by decide : 1 < 3),
          keep_low u ht (by decide : 2 < 3)] at ea
        cases ez : optMap (apEntry t.1 t.2) z with
        | none => simp [ez] at ea
        | some z' =>
          rw [ez] at ea
          simp only [Option.some.injEq] at ea
          subst ea
          obtain ⟨hl, hz'⟩ := high_optMap_apEntry u ht hz ez
          exact Or.inr ⟨z', by omega, hz', rfl⟩

private theorem optMap_forall {α β : Type} {f : α → Option β} {P : α → Prop} {Q : β → Prop}
    (hf : ∀ x y, P x → f x = some y → Q y) :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, P x) → optMap f xs = some ys → ∀ y ∈ ys, Q y
  | [], ys, _, h => by
    simp [optMap] at h
    subst h
    intro _ m; simp at m
  | x :: xs, ys, hp, h => by
    simp only [optMap] at h
    cases e1 : f x with
    | none => simp [e1] at h
    | some y =>
      rw [e1] at h
      cases e2 : optMap f xs with
      | none => simp [e2] at h
      | some zs =>
        rw [e2] at h
        simp only [Option.some.injEq] at h
        subst h
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hf x b (hp x (by simp)) e1
        · exact optMap_forall hf (fun a ha => hp a (by simp [ha])) e2 b hb

private theorem mem_spanRows_suffix {D : Pat} {t : Row × ℕ} (lo : 3 ≤ cutLo t)
    {s : Row × ℕ} (hs : s ∈ spanRows (base ++ D) t) : s ∈ D := by
  unfold spanRows at hs
  have h1 : s ∈ (base ++ D).drop (cutLo t - 1) := List.mem_of_mem_take hs
  rw [List.drop_append, List.drop_of_length_le (by simp [base]; omega), List.nil_append] at h1
  exact List.mem_of_mem_drop h1

theorem copiedBody_nodeFree {D W : Pat} {t : Row × ℕ} (v : Valid (base ++ D ++ [t]))
    (ht : High t.1) (hd : NodeFree D) (h : copiedBody D t = some W) : NodeFree W := by
  have u := rowAt_last v
  have lo : 3 ≤ cutLo t := high_fromEnd ht (by omega) u.step_fits
  exact optMap_forall (fun s q hs hq => remap_highOrRoot u ht hs hq)
    (fun s hs => hd s (mem_spanRows_suffix lo hs)) h

theorem copiedBody_highOnly {D W : Pat} {t : Row × ℕ} (v : Valid (base ++ D ++ [t]))
    (ht : High t.1) (hd : HighOnly D) (h : copiedBody D t = some W) : HighOnly W := by
  have u := rowAt_last v
  have lo : 3 ≤ cutLo t := high_fromEnd ht (by omega) u.step_fits
  exact optMap_forall (fun s q hs hq => remap_high u ht hs hq)
    (fun s hs => hd s (mem_spanRows_suffix lo hs)) h

/-! ### 3. Preservation of `NodeFree` and `HighOnly` under `fullcomp`, `finish`, and `M` -/

private theorem high_append {s t : Row} (hs : High s) (ht : High t) : High (s ++ t) :=
  fun x m => (List.mem_append.mp m).elim (hs x) (ht x)

private theorem compBlock_highOnly {r : Row × ℕ} {S : Row} {i : ℕ}
    (hr : High r.1) (hs : High S) (hi : 3 ≤ i) : HighOnly (compBlock r i S) := by
  have h (T : Row) (ht : High T) (k : ℕ) :
      High (completedCore r T ++ List.range' (i + 1) k) := by
    apply high_append
    · unfold completedCore
      apply high_append
      · apply high_append
        · exact fun x m => hr _ (List.mem_of_mem_take m)
        · exact ht
      · exact fun x m => hr _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast m))
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hx
      omega
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with drawn | last
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp drawn
    exact h _ (fun x m => hs _ (List.mem_of_mem_take m)) _
  · obtain rfl := List.mem_singleton.mp last
    exact h S hs _

private theorem later_high {r : Row × ℕ} (hr : High r.1) (i n : ℕ) (hi : 3 ≤ i) :
    High (laterRow i n r).1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have gy := hr y hy
  unfold bump
  split <;> omega

private theorem later_highOrRoot {r : Row × ℕ} (hr : HighOrRoot r) (i n : ℕ) (hi : 3 ≤ i) :
    HighOrRoot (laterRow i n r) := by
  rcases hr with h | ⟨z, len, hz, rfl⟩
  · exact Or.inl (later_high h i n hi)
  · have low : ([0, 1, 2] : Row).map (bump i n) = [0, 1, 2] := by
      simp [bump, show ¬ i < 0 by omega, show ¬ i < 1 by omega, show ¬ i < 2 by omega]
    have hz' : High (z.map (bump i n)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have gy := hz y hy
      unfold bump
      split <;> omega
    refine Or.inr ⟨z.map (bump i n), by simpa using len, hz', ?_⟩
    simp [laterRow, bump, show ¬ i < 0 by omega, show ¬ i < 1 by omega, show ¬ i < 2 by omega]

private def mySuffixSplice (D : Pat) (k : ℕ) (r : Row × ℕ) (S : Row) : Pat :=
  D.take k ++ compBlock r (k + 3) S ++ (D.drop (k + 1)).map (laterRow (k + 3) S.length)

private theorem splice_base_eq (D : Pat) (k : ℕ) (r : Row × ℕ) (S : Row) :
    splice (base ++ D) (2 + k) r S = base ++ mySuffixSplice D k r S := by
  have tk : (base ++ D).take (2 + k) = base ++ D.take k := by
    rw [List.take_append, List.take_of_length_le (by simp [base])]
    simp [base]
  have dp : (base ++ D).drop (2 + k + 1) = D.drop (k + 1) := by
    rw [List.drop_append, List.drop_of_length_le (by simp [base]; omega), List.nil_append]
    simp [base]
    congr 1; omega
  unfold splice mySuffixSplice
  rw [tk, dp, show 2 + k + 1 = k + 3 by omega]
  simp [List.append_assoc]

private theorem root_gap_empty {P : Pat} (v : Valid P) (z : Row) :
    inserted P (gapLo ([0, 1, 2] ++ z, 2)) (gapHi ([0, 1, 2] ++ z, 2)) = [] := by
  have e := v.starts.getElem (i := 1) (show 1 < base.length by decide)
  have pred : predecessor P 2 = 1 := by
    unfold predecessor
    rw [show 2 - 1 = 1 by decide, List.getD_eq_getElem _ _ (by have := v.base_len; omega)]
    exact congrArg (fun t : Row × ℕ => fromEnd t.1 3) e.symm
  exact triv_of_predecessor (r := ([0, 1, 2] ++ z, 2)) (show 1 < 2 by decide)
    (show predecessor P 2 ≤ 1 by omega)

theorem fullcomp_nodeFree {D : Pat} {k : ℕ} (v : Valid (base ++ D)) (nf : NodeFree D)
    (hk : k < D.length) (good : suitable D[k].1 = true) :
    ∃ Y, fullcomp (base ++ D) (k + 3) = base ++ Y ∧ NodeFree Y := by
  let r := D[k]
  have rr : RowAt (k + 3) r := by
    have h := v.rows (base.length + k) (by simp only [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left] at h
    have hh : base.length + k + 1 = k + 3 := by simp [base]; omega
    rwa [hh] at h
  have rr₁ : (base ++ D)[k + 2]? = some r := by
    rw [List.getElem?_append_right (by change 2 ≤ k + 2; omega),
      show k + 2 - base.length = k by simp [base]]
    exact List.getElem?_eq_getElem hk
  rcases nf r (List.getElem_mem hk) with hr | ⟨z, _, _, eq⟩
  · let T := inserted (base ++ D) (gapLo r) (gapHi r)
    by_cases emp : T = []
    · exact ⟨D, insertion_empty rr₁ emp, nf⟩
    · have bounds := gap_bounds rr good
      have fit : gapHi r ≤ (base ++ D).length := by simp [base]; omega
      let S := T.insertionSort (· ≤ ·)
      have g1 := splice_relation (k + 2) rr₁ emp
      have fc : fullcomp (base ++ D) (k + 3) = comp (base ++ D) (k + 3) T := by
        unfold fullcomp
        rw [show k + 3 - 1 = k + 2 by omega, rr₁]
        rfl
      have eq' : fullcomp (base ++ D) (k + 3) = base ++ mySuffixSplice D k r S := by
        rw [fc, g1, show k + 2 = 2 + k by omega]
        exact splice_base_eq D k r S
      have highS : High S := by
        intro x hx
        have gl : 3 ≤ gapLo r := by
          obtain ⟨len, _⟩ := suitable_size rr good
          have hlo : gapLo r = cutLo r := by
            unfold gapLo cutLo fromEnd
            rw [len, show 2 * r.2 + 1 - (r.2 + 2) = r.2 - 1 by omega]
          rw [hlo]
          exact high_fromEnd hr (by omega) rr.step_fits
        exact gl.trans ((inserted_sort v (lo := gapLo r) fit).2 x hx).1.le
      refine ⟨mySuffixSplice D k r S, eq', ?_⟩
      intro p mp
      unfold mySuffixSplice at mp
      rcases List.mem_append.mp mp with mp | mp
      · rcases List.mem_append.mp mp with mp | mp
        · exact nf p (List.mem_of_mem_take mp)
        · exact Or.inl (compBlock_highOnly hr highS (by omega) p mp)
      · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
        exact later_highOrRoot (nf q (List.mem_of_mem_drop mq)) (k + 3) S.length (by omega)
  · rw [eq] at rr₁
    exact ⟨D, insertion_empty rr₁ (root_gap_empty v z), nf⟩

theorem fullcomp_highOnly {D : Pat} {k : ℕ} (v : Valid (base ++ D)) (ho : HighOnly D)
    (hk : k < D.length) (good : suitable D[k].1 = true) :
    ∃ Y, fullcomp (base ++ D) (k + 3) = base ++ Y ∧ HighOnly Y := by
  let r := D[k]
  have rr : RowAt (k + 3) r := by
    have h := v.rows (base.length + k) (by simp only [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left] at h
    have hh : base.length + k + 1 = k + 3 := by simp [base]; omega
    rwa [hh] at h
  have rr₁ : (base ++ D)[k + 2]? = some r := by
    rw [List.getElem?_append_right (by change 2 ≤ k + 2; omega),
      show k + 2 - base.length = k by simp [base]]
    exact List.getElem?_eq_getElem hk
  have hr : High r.1 := ho r (List.getElem_mem hk)
  let T := inserted (base ++ D) (gapLo r) (gapHi r)
  by_cases emp : T = []
  · exact ⟨D, insertion_empty rr₁ emp, ho⟩
  · have bounds := gap_bounds rr good
    have fit : gapHi r ≤ (base ++ D).length := by simp [base]; omega
    let S := T.insertionSort (· ≤ ·)
    have g1 := splice_relation (k + 2) rr₁ emp
    have fc : fullcomp (base ++ D) (k + 3) = comp (base ++ D) (k + 3) T := by
      unfold fullcomp
      rw [show k + 3 - 1 = k + 2 by omega, rr₁]
      rfl
    have eq' : fullcomp (base ++ D) (k + 3) = base ++ mySuffixSplice D k r S := by
      rw [fc, g1, show k + 2 = 2 + k by omega]
      exact splice_base_eq D k r S
    have highS : High S := by
      intro x hx
      have gl : 3 ≤ gapLo r := by
        obtain ⟨len, _⟩ := suitable_size rr good
        have hlo : gapLo r = cutLo r := by
          unfold gapLo cutLo fromEnd
          rw [len, show 2 * r.2 + 1 - (r.2 + 2) = r.2 - 1 by omega]
        rw [hlo]
        exact high_fromEnd hr (by omega) rr.step_fits
      exact gl.trans ((inserted_sort v (lo := gapLo r) fit).2 x hx).1.le
    refine ⟨mySuffixSplice D k r S, eq', ?_⟩
    intro p mp
    unfold mySuffixSplice at mp
    rcases List.mem_append.mp mp with mp | mp
    · rcases List.mem_append.mp mp with mp | mp
      · exact ho p (List.mem_of_mem_take mp)
      · exact compBlock_highOnly hr highS (by omega) p mp
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
      exact later_high (ho q (List.mem_of_mem_drop mq)) (k + 3) S.length (by omega)

private theorem schedule_base_eq (D : Pat) :
    schedule (base ++ D) = (schedule D).map (2 + ·) := by
  have e := schedule_inflated base D 0
  have a : base ++ Lift 0 D = base ++ D := by
    simpa [inflate, show base.length = 2 from rfl] using RawFrozenSuffixCopy.inflate_base D
  simpa only [a, show schedule base = [] by decide, List.append_nil,
    show base.length = 2 from rfl] using e

private theorem finish_nodeFree_aux {D : Pat} (v : Valid (base ++ D)) (nf : NodeFree D)
    {is : List ℕ} (desc : List.Pairwise (· > ·) is)
    (ready : ∀ k ∈ is, ∃ hk : k < D.length, suitable D[k].1 = true) :
    ∃ Y, finish (base ++ D) (is.map (2 + ·)) = base ++ Y ∧ NodeFree Y := by
  induction is generalizing D with
  | nil => exact ⟨D, rfl, nf⟩
  | cons k rest ih =>
    obtain ⟨hk, h⟩ := ready k (List.mem_cons_self ..)
    obtain ⟨Y, first, nfY⟩ := fullcomp_nodeFree v nf hk h
    have pos : k + 2 < (base ++ D).length := by simp [base]; omega
    have su : suitable (base ++ D)[k + 2].1 = true := by
      rw [List.getElem_append_right (by change 2 ≤ k + 2; omega)]
      simpa only [show k + 2 - base.length = k by simp [base]] using h
    have o := fullcomp_post v pos su
    rw [show k + 2 + 1 = k + 3 by omega, first] at o
    have tail : ∀ j ∈ rest, ∃ hj : j < Y.length, suitable Y[j].1 = true := by
      intro j mj
      have before := (List.pairwise_cons.mp desc).1 j mj
      obtain ⟨jD, q⟩ := ready j (List.mem_cons_of_mem _ mj)
      have jY : j < Y.length := by simp only [List.length_append] at o; omega
      have jp : j + 2 < ((base ++ D).take (k + 2)).length := by
        simp only [List.length_take]; omega
      have same := o.2.1.getElem jp
      rw [List.getElem_take, List.getElem_append_right (by change 2 ≤ j + 2; omega),
        List.getElem_append_right (by change 2 ≤ j + 2; omega)] at same
      refine ⟨jY, ?_⟩
      have e : D[j] = Y[j] := by
        simpa only [show j + 2 - base.length = j by simp [base]] using same
      exact e ▸ q
    obtain ⟨Q, ra, nfQ⟩ := ih o.1 nfY (List.pairwise_cons.mp desc).2 tail
    refine ⟨Q, ?_, nfQ⟩
    unfold finish at ra ⊢
    simpa only [List.map_cons, List.foldl_cons, show 2 + k + 1 = k + 3 by omega, first] using ra

private theorem finish_highOnly_aux {D : Pat} (v : Valid (base ++ D)) (ho : HighOnly D)
    {is : List ℕ} (desc : List.Pairwise (· > ·) is)
    (ready : ∀ k ∈ is, ∃ hk : k < D.length, suitable D[k].1 = true) :
    ∃ Y, finish (base ++ D) (is.map (2 + ·)) = base ++ Y ∧ HighOnly Y := by
  induction is generalizing D with
  | nil => exact ⟨D, rfl, ho⟩
  | cons k rest ih =>
    obtain ⟨hk, h⟩ := ready k (List.mem_cons_self ..)
    obtain ⟨Y, first, hoY⟩ := fullcomp_highOnly v ho hk h
    have pos : k + 2 < (base ++ D).length := by simp [base]; omega
    have su : suitable (base ++ D)[k + 2].1 = true := by
      rw [List.getElem_append_right (by change 2 ≤ k + 2; omega)]
      simpa only [show k + 2 - base.length = k by simp [base]] using h
    have o := fullcomp_post v pos su
    rw [show k + 2 + 1 = k + 3 by omega, first] at o
    have tail : ∀ j ∈ rest, ∃ hj : j < Y.length, suitable Y[j].1 = true := by
      intro j mj
      have before := (List.pairwise_cons.mp desc).1 j mj
      obtain ⟨jD, q⟩ := ready j (List.mem_cons_of_mem _ mj)
      have jY : j < Y.length := by simp only [List.length_append] at o; omega
      have jp : j + 2 < ((base ++ D).take (k + 2)).length := by
        simp only [List.length_take]; omega
      have same := o.2.1.getElem jp
      rw [List.getElem_take, List.getElem_append_right (by change 2 ≤ j + 2; omega),
        List.getElem_append_right (by change 2 ≤ j + 2; omega)] at same
      refine ⟨jY, ?_⟩
      have e : D[j] = Y[j] := by
        simpa only [show j + 2 - base.length = j by simp [base]] using same
      exact e ▸ q
    obtain ⟨Q, ra, hoQ⟩ := ih o.1 hoY (List.pairwise_cons.mp desc).2 tail
    refine ⟨Q, ?_, hoQ⟩
    unfold finish at ra ⊢
    simpa only [List.map_cons, List.foldl_cons, show 2 + k + 1 = k + 3 by omega, first] using ra

theorem nodeFree_ne_limit (nf : NodeFree D) : Raw.case (base ++ D) ≠ .limit := by
  intro hc
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp [base, Raw.case] at hc
  · rw [← List.append_assoc] at hc
    have hk : kind (base ++ D' ++ [t]) = .limit := (kind_of_case (.inr hc)).trans hc
    rw [kind_concat (by simp [base])] at hk
    split at hk
    · rename_i h
      obtain ⟨h3, hlen, _⟩ := h
      rcases nf t (by simp) with ht | ⟨z, lz, _, rfl⟩
      · have h0 : 0 ∈ t.1 := by
          have : 0 ∈ t.1.take 3 := by rw [h3]; simp
          exact List.mem_of_mem_take this
        have := ht 0 h0
        omega
      · simp [lz] at hlen
    · split at hk <;> contradiction

theorem highOnly_ne_succ (ho : HighOnly D) : Raw.case (base ++ D) ≠ .successor := by
  intro hc
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp [base, Raw.case] at hc
  · rw [← List.append_assoc] at hc
    have hk : kind (base ++ D' ++ [t]) = .successor := (kind_of_case (.inl hc)).trans hc
    rw [kind_concat (by simp [base])] at hk
    split at hk
    · contradiction
    · split at hk
      · rename_i h
        have h0 : 0 ∈ t.1 := by
          have : 0 ∈ t.1.take 3 := by rw [h.1]; simp
          exact List.mem_of_mem_take this
        have := ho t (by simp) 0 h0
        omega
      · contradiction

theorem M_nodeFree {D Q : Pat} (v : Valid (base ++ D)) (nf : NodeFree D)
    (hc : Raw.case (base ++ D) = .M) (hm : M (base ++ D) = some Q) :
    ∃ E, Q = base ++ E ∧ NodeFree E := by
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp [base, Raw.case] at hc
  · rw [← List.append_assoc] at v hc hm
    have ht : High t.1 := by
      rcases nf t (by simp) with h | ⟨z, lz, _, rfl⟩
      · exact h
      · exfalso
        have ne : copied (base ++ D' ++ [([0, 1, 2] ++ z, 2)]) ≠ none := by
          intro h
          unfold Raw.case at hc
          rw [if_neg (by simp [base]), if_pos h] at hc
          exact absurd hc (by decide)
        unfold Raw.case at hc
        rw [if_neg (by simp [base]), if_neg ne, kind_concat (by simp [base])] at hc
        simp [lz] at hc
    have lo : 3 ≤ cutLo t := high_fromEnd ht (by omega) (rowAt_last v).step_fits
    have cb := copy_at_base v lo
    unfold M at hm
    rw [cb] at hm
    cases e : copiedBody D' t with
    | none => simp [e] at hm
    | some W =>
      rw [e] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      have nfD' : NodeFree D' := fun r hr => nf r (by simp [hr])
      have nfW : NodeFree W := copiedBody_nodeFree v ht nfD' e
      have nfDW : NodeFree (D' ++ W) := fun r hr =>
        (List.mem_append.mp hr).elim (nfD' r) (nfW r)
      have vDW : Valid (base ++ (D' ++ W)) := by
        rw [e] at cb
        simpa only [List.append_assoc] using copied_valid v cb
      obtain ⟨Y, hfin, nfY⟩ :=
        finish_nodeFree_aux vDW nfDW (schedule_desc (D' ++ W)) (fun _ => schedule_hit)
      rw [← schedule_base_eq] at hfin
      refine ⟨Y, ?_, nfY⟩
      rw [← hm, List.append_assoc]
      exact hfin

theorem M_highOnly {D Q : Pat} (v : Valid (base ++ D)) (ho : HighOnly D)
    (hc : Raw.case (base ++ D) = .M) (hm : M (base ++ D) = some Q) :
    ∃ E, Q = base ++ E ∧ HighOnly E := by
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp [base, Raw.case] at hc
  · rw [← List.append_assoc] at v hc hm
    have ht : High t.1 := ho t (by simp)
    have lo : 3 ≤ cutLo t := high_fromEnd ht (by omega) (rowAt_last v).step_fits
    have cb := copy_at_base v lo
    unfold M at hm
    rw [cb] at hm
    cases e : copiedBody D' t with
    | none => simp [e] at hm
    | some W =>
      rw [e] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      have hoD' : HighOnly D' := fun r hr => ho r (by simp [hr])
      have hoW : HighOnly W := copiedBody_highOnly v ht hoD' e
      have hoDW : HighOnly (D' ++ W) := fun r hr =>
        (List.mem_append.mp hr).elim (hoD' r) (hoW r)
      have vDW : Valid (base ++ (D' ++ W)) := by
        rw [e] at cb
        simpa only [List.append_assoc] using copied_valid v cb
      obtain ⟨Y, hfin, hoY⟩ :=
        finish_highOnly_aux vDW hoDW (schedule_desc (D' ++ W)) (fun _ => schedule_hit)
      rw [← schedule_base_eq] at hfin
      refine ⟨Y, ?_, hoY⟩
      rw [← hm, List.append_assoc]
      exact hfin

/-! ### 4. Main arbitrary-width collapse theorems (no `Stable`, no width bound) -/

private theorem dropLast_base_append (D : Pat) (hne : D ≠ []) :
    (base ++ D).dropLast = base ++ D.dropLast := by
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · exact absurd rfl hne
  · rw [← List.append_assoc, List.dropLast_concat, List.dropLast_concat]

private theorem nodeFree_dropLast (nf : NodeFree D) : NodeFree D.dropLast := by
  intro r hr
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp at hr
  · rw [List.dropLast_concat] at hr
    exact nf r (by simp [hr])

private theorem highOnly_dropLast (ho : HighOnly D) : HighOnly D.dropLast := by
  intro r hr
  rcases nil_or_last D with rfl | ⟨D', t, rfl⟩
  · simp at hr
  · rw [List.dropLast_concat] at hr
    exact ho r (by simp [hr])

/-- **Arbitrary-width `NodeFree` finiteness collapse (unconditional, no `Stable` needed):**
every valid ranked tape `base ++ D` whose suffix rows are `High` (of arbitrary length) or
native roots `([0, 1, 2] ++ z, 2)` has finite rank `< ω`. -/
theorem nodeFree_rank_lt_omega :
    ∀ {P : Pat} {a : O}, HasRankRaw P a →
      ∀ {D : Pat}, P = base ++ D → Valid P → NodeFree D → a < ω := by
  intro P a hr
  induction hr with
  | zero _ =>
    intro _ _ _ _
    exact omega0_pos
  | del hc _ ih =>
    intro D eq v nf
    subst eq
    have hne : D ≠ [] := by
      rintro rfl; simp [base, Raw.case] at hc
    have hdl : (base ++ D).dropLast = base ++ D.dropLast := dropLast_base_append D hne
    have hlen : 2 < (base ++ D).length := by
      cases D with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [base]
    exact ih hdl (v.dropLast hlen) (nodeFree_dropLast nf)
  | @succ P b hc _ ih =>
    intro D eq v nf
    subst eq
    have hne : D ≠ [] := by
      rintro rfl; simp [base, Raw.case] at hc
    have hdl : (base ++ D).dropLast = base ++ D.dropLast := dropLast_base_append D hne
    have hlen : 2 < (base ++ D).length := by
      cases D with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [base]
    have hb : b < ω := ih hdl (v.dropLast hlen) (nodeFree_dropLast nf)
    exact (Ordinal.lt_omega0.mp hb).elim fun m hm => by
      rw [hm, ← Nat.cast_succ]
      exact natCast_lt_omega0 (m + 1)
  | trans hc hm _ ih =>
    intro D eq v nf
    subst eq
    obtain ⟨E, hQ, nfE⟩ := M_nodeFree v nf hc hm
    exact ih hQ (M_valid v hm) nfE
  | lim _ _ hc _ _ _ =>
    intro D eq _ nf
    subst eq
    exact absurd hc (nodeFree_ne_limit nf)

/-- **Arbitrary-width `HighOnly` zero collapse (unconditional, no `Stable` needed):**
every valid ranked tape `base ++ D` whose suffix rows are all `High` has rank `0`. -/
theorem highOnly_rank_eq_zero :
    ∀ {P : Pat} {a : O}, HasRankRaw P a →
      ∀ {D : Pat}, P = base ++ D → Valid P → HighOnly D → a = 0 := by
  intro P a hr
  induction hr with
  | zero _ =>
    intro _ _ _ _
    rfl
  | del hc _ ih =>
    intro D eq v ho
    subst eq
    have hne : D ≠ [] := by
      rintro rfl; simp [base, Raw.case] at hc
    have hdl : (base ++ D).dropLast = base ++ D.dropLast := dropLast_base_append D hne
    have hlen : 2 < (base ++ D).length := by
      cases D with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [base]
    exact ih hdl (v.dropLast hlen) (highOnly_dropLast ho)
  | succ hc _ _ =>
    intro D eq _ ho
    subst eq
    exact absurd hc (highOnly_ne_succ ho)
  | trans hc hm _ ih =>
    intro D eq v ho
    subst eq
    obtain ⟨E, hQ, hoE⟩ := M_highOnly v ho hc hm
    exact ih hQ (M_valid v hm) hoE
  | lim _ _ hc _ _ _ =>
    intro D eq _ ho
    subst eq
    exact absurd hc (nodeFree_ne_limit ho.toNodeFree)

/-! ### 5. Exact calibration of `isoSup n` for `n ≤ 4` and `n = 5` -/

theorem isoRanks_le_four_eq_zero (hn : n ≤ 4) (ha : a ∈ isoRanks n) : a = 0 := by
  obtain ⟨D, iso, v, _, w, r⟩ := ha
  have ho : HighOnly D := HighOnly.of_isolated_width4 iso fun t ht =>
    (w t (List.mem_append_right _ ht)).trans hn
  exact highOnly_rank_eq_zero r rfl v ho

theorem isoSup_le_four (hn : n ≤ 4) : isoSup n = 0 := by
  apply le_antisymm _ zero_le
  exact csSup_le' fun a ha => (isoRanks_le_four_eq_zero hn ha).le

theorem isoRanks_five_lt_omega (ha : a ∈ isoRanks 5) : a < ω := by
  obtain ⟨D, iso, v, _, w, r⟩ := ha
  have nf : NodeFree D := NodeFree.of_isolated_width5 iso fun t ht =>
    w t (List.mem_append_right _ ht)
  exact nodeFree_rank_lt_omega r rfl v nf

private theorem copies_isolated (iso : Isolated D) (k : ℕ) :
    Isolated (RawTransientClosure.copies 3 D k) := by
  induction k with
  | zero => intro _ m; simp [RawTransientClosure.copies] at m
  | succ k ih =>
    apply isolated_append ih
    exact ClaudeRank2Sum.lift_isolated iso _

private theorem copies_width (w : ∀ r ∈ D, r.1.length ≤ n) (k : ℕ) :
    ∀ r ∈ RawTransientClosure.copies 3 D k, r.1.length ≤ n := by
  induction k with
  | zero => intro _ m; simp [RawTransientClosure.copies] at m
  | succ k ih =>
    intro r mr
    rcases List.mem_append.mp mr with m1 | m2
    · exact ih r m1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp m2
      simpa [mapRow] using w s hs

theorem natCast_mem_isoRanks_five (k : ℕ) : (k : O) ∈ isoRanks 5 := by
  obtain ⟨v, st, r⟩ := repeated_isolated leaf_solid.ok leaf_solid.st leaf_solid.iso leaf_solid.rank k
  rw [one_mul] at r
  refine ⟨RawTransientClosure.copies 3 Above.leaf k, copies_isolated leaf_solid.iso k, v, st, ?_, r⟩
  intro s hs
  rcases List.mem_append.mp hs with hb | hc
  · simp [base] at hb
    rcases hb with rfl | rfl <;> decide
  · exact copies_width (fun t ht => by simp [Above.leaf, nodeRow] at ht; subst ht; decide) k s hc

/-- **Exact value of `isoSup 5` (unconditional in ZFC):** `isoSup 5 = ω`. -/
theorem isoSup_five : isoSup 5 = ω := by
  apply le_antisymm
  · exact csSup_le' fun a ha => (isoRanks_five_lt_omega ha).le
  · rw [← iSup_natCast]
    exact Ordinal.iSup_le fun k => le_csSup ⟨_, iso_upper 5⟩ (natCast_mem_isoRanks_five k)

/-- **Seam-crossing necessity at width 5 (unconditional in ZFC):**
any valid width-5 tape `base ++ D` of infinite rank (`ω ≤ a`) must violate `Isolated D`, i.e.
must contain a seam-crossing row `r ∈ D` with `¬ Shell r`. -/
theorem width_five_infinite_needs_seam_crossing {D : Pat} {a : O}
    (v : Valid (base ++ D)) (w : ∀ r ∈ base ++ D, r.1.length ≤ 5)
    (r : HasRankRaw (base ++ D) a) (inf : ω ≤ a) :
    ∃ s ∈ D, ¬ Shell s := by
  by_contra h
  push Not at h
  have nf : NodeFree D := NodeFree.of_isolated_width5 h fun s hs =>
    w s (List.mem_append_right _ hs)
  exact not_lt_of_ge inf (nodeFree_rank_lt_omega r rfl v nf)

/-! ### 6. Width `n ≥ 6` isolated-shell and narrow closure laws -/

private theorem omegaPointer_valid {D : Pat} (v : Valid (base ++ D)) (pos : 0 < D.length) :
    Valid (omegaPointer D) := by
  unfold omegaPointer
  apply valid_snoc v
  refine ⟨?_, by simp [nodeRow], by simp [nodeRow, fromEnd], by simp [nodeRow, fromEnd],
    by simp [nodeRow, StepAllowed]⟩
  simp [Increasing, nodeRow, base]
  omega

private theorem omegaPointer_stable {D : Pat} (s : Stable (base ++ D)) :
    Stable (omegaPointer D) :=
  stable_snoc s (by simp [nodeRow, suitable])

private theorem omegaPointer_isolated {D : Pat} (iso : Isolated D) (pos : 0 < D.length) :
    Isolated (D ++ [nodeRow 3 ((base ++ D).length + 1)]) := by
  apply isolated_append iso
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  have eq : nodeRow 3 ((base ++ D).length + 1) =
      ([0, 1, 2] ++ [3, (base ++ D).length + 1, (base ++ D).length + 2], 3) := rfl
  rw [eq]
  exact .node rfl (by intro x hx; simp [base] at hx; rcases hx with rfl | rfl | rfl <;> omega)

theorem isoRanks_mul_omega (six : 6 ≤ n) (ha : a ∈ isoRanks n) (pos : 0 < a) :
    a * ω ∈ isoRanks n := by
  obtain ⟨D, iso, v, s, w, r⟩ := ha
  have hpos : 0 < D.length := by
    by_contra h
    have hd : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hd
    simp only [List.append_nil] at r
    have h0 : a = 0 := hasRankRaw_unique r (.zero (by decide))
    exact pos.ne' h0
  refine ⟨D ++ [nodeRow 3 ((base ++ D).length + 1)], omegaPointer_isolated iso hpos, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc]; exact omegaPointer_valid v hpos
  · rw [← List.append_assoc]; exact omegaPointer_stable s
  · rw [← List.append_assoc]
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact w t h1
    · obtain rfl := List.mem_singleton.mp h2
      exact (show (nodeRow 3 ((base ++ D).length + 1)).1.length = 6 by simp [nodeRow]).le.trans six
  · rw [← List.append_assoc]; exact omega_pointer_rank hpos v s iso r

/-- **Unconditional `× ω` closure of `isoSup n` for `n ≥ 6`:**
for every `n ≥ 6` and every `x < isoSup n`, `x * ω < isoSup n`. -/
theorem isoSup_mul_omega (six : 6 ≤ n) (hx : x < isoSup n) : x * ω < isoSup n := by
  obtain ⟨a, ha, xa⟩ := exists_lt_of_lt_csSup' hx
  have apos : 0 < a := zero_le.trans_lt xa
  have hmul : a * ω ∈ isoRanks n := isoRanks_mul_omega six ha apos
  have hsucc : a * ω + 1 ∈ isoRanks n := by
    obtain ⟨D, iso, v, s, w, r⟩ := hmul
    obtain ⟨vt, stt, rt⟩ := ClaudeRank2Sum.attach v s r leaf_solid.iso leaf_solid.ok
      leaf_solid.st leaf_solid.rank
    have wt : ∀ t ∈ inflate (base ++ D) Above.leaf, t.1.length ≤ n := by
      intro t mt
      rcases List.mem_append.mp mt with h | h
      · exact w t h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        simp [Above.leaf, nodeRow] at hq
        subst hq
        simp [mapRow]
        omega
    rw [ClaudeRank2Sum.inflate_base] at vt stt rt wt
    exact ⟨D ++ Lift D.length Above.leaf,
      isolated_append iso (ClaudeRank2Sum.lift_isolated leaf_solid.iso _), vt, stt, wt, rt⟩
  have hlt : x * ω < a * ω + 1 := (mul_le_mul' xa.le le_rfl).trans_lt (lt_add_one (a * ω))
  exact hlt.trans_le (le_csSup ⟨_, iso_upper n⟩ hsucc)

theorem isoRanks_subset_narrowRanks (n : ℕ) : isoRanks n ⊆ narrowRanks n := by
  rintro _ ⟨D, _, v, s, w, r⟩
  exact ⟨base ++ D, v, s, w, r⟩

theorem isoSup_le_narrowSup (n : ℕ) : isoSup n ≤ narrowSup n :=
  csSup_le' fun _ ha => le_csSup ⟨_, narrow_upper n⟩ (isoRanks_subset_narrowRanks n ha)

theorem top_le_isoSup_six : nextOf (top fun a : O => ε_ a) coreBound ≤ isoSup 6 := by
  rw [top_next epsilon_jump]
  apply Ordinal.iSup_le
  intro i
  have b := forest_block (path i) epsilon_jump
  have hmem : nextOf (fn (path i) fun a : O => ε_ a) coreBound ∈ isoRanks 6 := by
    refine ⟨Above.leaf ++ (factorRows ++ (forest (path i)).op epsStep (slot factorRows)),
      isolated_append leaf_solid.iso (fun r m => (b.linked r m).shell), ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact b.root.valid
    · rw [← List.append_assoc]; exact b.root.stable
    · rw [← List.append_assoc]
      intro r m
      rcases List.mem_append.mp m with m | m
      · exact RoadRankB.stem_len r m
      rcases List.mem_append.mp m with m | m
      · exact RoadRankB.factor_len r m
      · exact (thin_forest (path i)).op RoadRankB.thin_eps _ r m
    · rw [← List.append_assoc]; exact b.rank
  exact le_csSup ⟨_, iso_upper 6⟩ hmem

theorem omega0_lt_isoSup_six : ω < isoSup 6 := by
  have h1 : ω < coreBound := (omega0_lt_epsilon 0).trans Series.core_large
  have h2 : coreBound < nextOf (top fun a : O => ε_ a) coreBound :=
    (next_spec (isNormal_derivFamily _) coreBound).1.1
  exact (h1.trans h2).trans_le top_le_isoSup_six

/-- Under `LinkedRankedAt n` (`6 ≤ n`), `isoSup n` already equals `narrowSup n`. -/
theorem isoSup_eq_narrowSup (six : 6 ≤ n) (H : LinkedRankedAt n) :
    isoSup n = narrowSup n := by
  apply le_antisymm (isoSup_le_narrowSup n)
  apply csSup_le'
  rintro a ⟨P, v, st, w, r⟩
  have wl := lam_width six w
  obtain ⟨c, rl⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st) wl
  obtain ⟨d, dc, rd⟩ := le_lam v st rl
  rw [hasRankRaw_unique r rd]
  refine dc.trans (le_csSup ⟨_, iso_upper n⟩ ⟨body P, body_isolated v, ?_, ?_, ?_, ?_⟩)
  · rw [← lam_body]; exact lam_valid v
  · rw [← lam_body]; exact lam_stable v st
  · rw [← lam_body]; exact wl
  · rw [← lam_body]; exact rl

/-- Under `LinkedRankedAt n` (`6 ≤ n`), `narrowSup n` is closed under `x ↦ x * ω`. -/
theorem narrowSup_mul_omega (six : 6 ≤ n) (H : LinkedRankedAt n) (hx : x < narrowSup n) :
    x * ω < narrowSup n := by
  rw [← isoSup_eq_narrowSup six H] at hx ⊢
  exact isoSup_mul_omega six hx

end LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse

#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.nodeFree_rank_lt_omega
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.highOnly_rank_eq_zero
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_le_four
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.width_five_infinite_needs_seam_crossing
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_mul_omega
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.top_le_isoSup_six
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.omega0_lt_isoSup_six
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_eq_narrowSup
#print axioms LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.narrowSup_mul_omega
