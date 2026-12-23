import LogicUnity.CrossRepo.RoadCrossRootOpsClass

/-!
# CROSS-ROOT: the first limit tape of a tape over a block

Resolves item #16 of `lanes/main/BLOCKED-OPUS56.md`:
1. Exact characterization and uniqueness of rule-5 runs (`MRun`, `FirstLimit`) over blocks.
2. Length monotonicity (`m_length_le`) and prefix persistence (`m_dropLast_prefix`) under rule 5.
3. Exact call counts and row growth for `layer`, `Calc.ready`, and iterated self-powers `readyIter n U`
   (`n` calls, `(n + 1) * U.length + n * (n - 1) / 2` rows in the first limit block).
4. Failure to depend on description or rank alone (`not_determined_by_desc`).
5. Joinability characterization (`same_firstLimit_iff_joinable`), prefix-comparability obstruction
   (`same_firstLimit_prefix_comparable`), and same-rank / same-description tapes with distinct
   first limit tapes (`same_rank_diff_firstLimit`).
6. Computable rule-5 normal form (`firstLimitFuel`) and sound-but-incomplete equal-rank test
   (`eqByFirstLimit`).
-/

namespace LogicUnity.CrossRepo.GeminiFirstLimitBlock

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {P Q R L L₁ L₂ U V W : Pat} {x y : O} {k k₁ k₂ n p : ℕ}

/-! ## 1. Rule-5 runs and the first non-`M` tape -/

/-- `MRun k P Q`: `P` reaches `Q` in exactly `k` calls by rule 5 (`M`). -/
inductive MRun : ℕ → Pat → Pat → Prop
  | refl (P : Pat) : MRun 0 P P
  | step {k : ℕ} {P Q R : Pat} (c : Raw.case P = .M) (e : M P = some Q) (h : MRun k Q R) :
      MRun (k + 1) P R

/-- `FirstLimit P L k`: `P` reaches `L` in `k` rule-5 calls, and rule 5 no longer applies to `L`. -/
def FirstLimit (P L : Pat) (k : ℕ) : Prop :=
  MRun k P L ∧ Raw.case L ≠ .M

theorem mrun_trans (h₁ : MRun k₁ P Q) (h₂ : MRun k₂ Q R) : MRun (k₁ + k₂) P R := by
  induction h₁ with
  | refl => simpa using h₂
  | step c e _ ih =>
    rw [Nat.add_right_comm]
    exact .step c e (ih h₂)

theorem mrun_det : ∀ {k P Q₁ Q₂}, MRun k P Q₁ → MRun k P Q₂ → Q₁ = Q₂
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step _ e₁ h₁, .step _ e₂ h₂ => by
    rw [e₁] at e₂
    obtain rfl := Option.some.inj e₂
    exact mrun_det h₁ h₂

theorem mrun_stop_zero {k : ℕ} (h : MRun k P Q) (nc : Raw.case P ≠ .M) : k = 0 ∧ P = Q := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step c _ _ => exact absurd c nc

theorem firstLimit_unique (h₁ : FirstLimit P L₁ k₁) (h₂ : FirstLimit P L₂ k₂) :
    L₁ = L₂ ∧ k₁ = k₂ := by
  obtain ⟨r₁, nc₁⟩ := h₁
  obtain ⟨r₂, nc₂⟩ := h₂
  induction r₁ generalizing k₂ with
  | refl P =>
    obtain ⟨rfl, rfl⟩ := mrun_stop_zero r₂ nc₁
    exact ⟨rfl, rfl⟩
  | step c e _ ih =>
    cases r₂ with
    | refl => exact absurd c nc₂
    | step _ e' r₂' =>
      rw [e] at e'
      obtain rfl := Option.some.inj e'
      obtain ⟨rfl, rfl⟩ := ih nc₁ r₂'
      exact ⟨rfl, rfl⟩

theorem firstLimit_idempotent (h : FirstLimit P L k) : FirstLimit L L 0 :=
  ⟨.refl L, h.2⟩

theorem firstLimit_m_step (c : Raw.case P = .M) (e : M P = some Q) :
    FirstLimit P L (k + 1) ↔ FirstLimit Q L k := by
  constructor
  · rintro ⟨r, nc⟩
    cases r with
    | step _ e' r' =>
      rw [e] at e'
      obtain rfl := Option.some.inj e'
      exact ⟨r', nc⟩
  · rintro ⟨r, nc⟩
    exact ⟨.step c e r, nc⟩

theorem mrun_rank (h : MRun k P Q) (r : HasRankRaw P x) : HasRankRaw Q x := by
  induction h with
  | refl => exact r
  | step c e _ ih =>
    obtain ⟨Q', e', r'⟩ := rank_m c r
    rw [e] at e'
    obtain rfl := Option.some.inj e'
    exact ih r'

theorem mrun_unary (h : MRun k P Q) : Relation.ReflTransGen RoadCrossRoot.Calc.Unary P Q := by
  induction h with
  | refl => exact .refl
  | step c e _ ih => exact .head (.inr (.inl ⟨c, e⟩)) ih

theorem mrun_reaches (h : MRun k P Q) : Reaches P Q := by
  induction h with
  | refl => exact .refl _
  | step c e _ ih =>
    exact Relation.ReflTransGen.tail ih ⟨0, by rw [rawStep, c]; exact e⟩

theorem firstLimit_exists (r : Ranked P) : ∃ L k, FirstLimit P L k := by
  obtain ⟨x, hx⟩ := r
  have acc := raw_calls_accessible hx
  induction acc generalizing x with
  | intro P _ ih =>
    by_cases c : Raw.case P = .M
    · obtain ⟨Q, e, hq⟩ := rank_m c hx
      have step : StepR rawStep Q P := ⟨0, by rw [rawStep, c]; exact e⟩
      obtain ⟨L, k, rL, nc⟩ := ih Q step x hq
      exact ⟨L, k + 1, .step c e rL, nc⟩
    · exact ⟨P, 0, .refl P, c⟩

/-! ## 2. Length monotonicity, prefix persistence, and block closure -/

theorem comp_length_ge (P : Pat) (i : ℕ) (T : List ℕ) : P.length ≤ (comp P i T).length := by
  unfold comp
  dsimp only
  split
  · exact le_rfl
  · next h =>
    cases hi : P[i - 1]? with
    | none => exact le_rfl
    | some sl =>
      have hi' : i - 1 < P.length := by
        by_contra! hle
        rw [List.getElem?_eq_none hle] at hi
        cases hi
      simp only [List.length_append, List.length_take, List.length_map, List.length_range,
        List.length_singleton, List.length_drop]
      omega

theorem fullcomp_length_ge (P : Pat) (i : ℕ) : P.length ≤ (fullcomp P i).length := by
  unfold fullcomp
  cases P[i - 1]? with
  | none => exact le_rfl
  | some _ => exact comp_length_ge ..

theorem foldl_fullcomp_length_ge (is : List ℕ) (P : Pat) :
    P.length ≤ (is.foldl (fun acc k => fullcomp acc (k + 1)) P).length := by
  induction is generalizing P with
  | nil => exact le_rfl
  | cons j js ih => exact (fullcomp_length_ge P (j + 1)).trans (ih _)

private theorem optMap_length {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, optMap f xs = some ys → ys.length = xs.length
  | [], ys, h => by simp [optMap] at h; subst h; rfl
  | a :: as, ys, h => by
    unfold optMap at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      cases hbs : optMap f as with
      | none => rw [hbs] at h; cases h
      | some bs =>
        rw [hbs] at h
        cases h
        rw [List.length_cons, List.length_cons, optMap_length f hbs]

theorem copied_length_ge {P C : Pat} (v : Valid P) (h : copied P = some C) :
    P.length ≤ C.length := by
  rcases RawTransientClosure.nil_or_last P with rfl | ⟨Z, t, rfl⟩
  · simp [copied] at h
  · have z := RawAffineTransient.rowAt_last v
    have b := RawBLPWellFormed.cuts z
    unfold copied at h
    split at h
    · cases h
    · simp only [List.getLast?_concat] at h
      unfold copiedWith at h
      split at h
      · cases h
      · obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.mp h
        have hlen := optMap_length _ hW
        have hcut1 : fromEnd t.1 (t.2 + 2) < fromEnd t.1 (t.2 + 1) := b.1
        have hcut2 : fromEnd t.1 (t.2 + 1) ≤ Z.length + 1 := b.2
        simp only [List.length_append, List.dropLast_concat, List.length_singleton]
        rw [hlen, List.length_take, List.length_drop]
        simp only [List.length_append, List.length_singleton]
        omega

theorem m_length_le {P Q : Pat} (v : Valid P) (h : M P = some Q) : P.length ≤ Q.length := by
  unfold M at h
  obtain ⟨C, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (copied_length_ge v hc).trans (foldl_fullcomp_length_ge _ C)

theorem prefix_dropLast_of_lt {A B : Pat} (h : A <+: B) (lt : A.length < B.length) :
    A <+: B.dropLast := by
  obtain ⟨R, rfl⟩ := h
  cases R with
  | nil => simp at lt
  | cons r rs =>
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil r rs)]
    exact List.prefix_append A (r :: rs).dropLast

theorem m_dropLast_prefix {P Q : Pat} (v : Valid P) (s : Stable P) (h : M P = some Q) :
    P.dropLast <+: Q.dropLast := by
  have hp : P.dropLast <+: Q := RawStablePrefixAccess.M_keeps_stable_prefix v s h
  have hl : P.length ≤ Q.length := m_length_le v h
  have hpos : 0 < P.length := by
    rcases RawTransientClosure.nil_or_last P with rfl | ⟨_, _, rfl⟩
    · simp [M, copied] at h
    · simp
  exact prefix_dropLast_of_lt hp (by simp; omega)

theorem block_case_trichotomy (h : Block U x) (ne : U ≠ []) :
    Raw.case (stem ++ U) = .limit ∨ Raw.case (stem ++ U) = .M ∨ Raw.case (stem ++ U) = .del := by
  obtain ⟨D, t, rfl⟩ := (RawTransientClosure.nil_or_last U).resolve_left ne
  have vx := h.root.valid
  rw [← List.append_assoc] at vx
  rcases Form.view (RawAffineTransient.rowAt_last vx) (h.linked t (by simp)) with hi | ⟨q, lo, _, rfl⟩
  · have tag := (active_tags (pivot := 0) Product.unit.root.valid vx hi).1
    rw [List.append_assoc] at tag
    rw [tag]
    split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · have big : 4 ≤ (stem ++ D).length + 1 := by
      have : stem.length = 3 := rfl
      rw [List.length_append, this]; omega
    exact .inl (node_tags (pivot := 0) (U := []) (D := D) lo big).1

theorem block_m_step (h : Block U x) (c : Raw.case (stem ++ U) = .M) :
    ∃ U', M (stem ++ U) = some (stem ++ U') ∧ Block U' x ∧ U' ≠ [] ∧
      U.length ≤ U'.length ∧ U.dropLast <+: U'.dropLast := by
  have ne : U ≠ [] := by
    rintro rfl
    exact absurd c (by decide)
  obtain ⟨D, t, rfl⟩ := (RawTransientClosure.nil_or_last U).resolve_left ne
  have vx := h.root.valid
  rw [← List.append_assoc] at vx
  rcases Form.view (RawAffineTransient.rowAt_last vx) (h.linked t (by simp)) with hi | ⟨q, lo, _, rfl⟩
  · obtain ⟨out, e1, _, lout⟩ := active_moves_at_cut (pivot := 0) Product.unit.root.valid
      Product.unit.root.stable vx (Linked.cat.mp h.linked).1 hi
    obtain ⟨Q, eQ, rQ⟩ := rank_m c h.rank
    rw [List.append_assoc] at e1
    rw [e1] at eQ
    obtain ⟨U', hU', rfl⟩ := Option.map_eq_some_iff.mp eQ
    have hm : M (stem ++ (D ++ [t])) = some (stem ++ U') := by rw [e1, hU']; rfl
    have hstep : rawStep (stem ++ (D ++ [t])) 0 = some (stem ++ U') := by rw [rawStep, c]; exact hm
    have hreach : Reaches (stem ++ (D ++ [t])) (stem ++ U') := Relation.ReflTransGen.single ⟨0, hstep⟩
    have hblk : Block U' x := ⟨lout U' hU', h.root.reached hreach, rQ⟩
    have ne' : U' ≠ [] := by
      rintro rfl
      have eq1 := hasRankRaw_unique rQ Product.unit.rank
      exact (h.large (List.length_pos_iff.mpr ne)).ne' eq1
    have hlen : (stem ++ (D ++ [t])).length ≤ (stem ++ U').length := m_length_le h.root.valid hm
    have hpre : (stem ++ (D ++ [t])).dropLast <+: (stem ++ U').dropLast :=
      m_dropLast_prefix h.root.valid h.root.stable hm
    rw [List.dropLast_append_of_ne_nil ne, List.dropLast_append_of_ne_nil ne'] at hpre
    refine ⟨U', hm, hblk, ne', ?_, (List.prefix_append_right_inj stem).mp hpre⟩
    simp only [List.length_append] at hlen ⊢
    omega
  · have big : 4 ≤ (stem ++ D).length + 1 := by
      have : stem.length = 3 := rfl
      rw [List.length_append, this]; omega
    rw [(node_tags (pivot := 0) (U := []) (D := D) lo big).1] at c
    cases c

theorem block_mrun (h : Block U x) (r : MRun k (stem ++ U) Q) :
    ∃ U', Q = stem ++ U' ∧ Block U' x ∧
      (U ≠ [] → U' ≠ [] ∧ U.length ≤ U'.length ∧ U.dropLast <+: U'.dropLast) := by
  induction k generalizing U with
  | zero =>
    cases r
    exact ⟨U, rfl, h, fun ne => ⟨ne, le_rfl, List.prefix_refl _⟩⟩
  | succ k ih =>
    cases r with
    | step c e r' =>
      obtain ⟨U₁, hm, hblk₁, ne₁, hlen₁, hpre₁⟩ := block_m_step h c
      rw [hm] at e
      obtain rfl := Option.some.inj e
      obtain ⟨U', rfl, hblk', hrest⟩ := ih hblk₁ r'
      obtain ⟨ne', hlen', hpre'⟩ := hrest ne₁
      exact ⟨U', rfl, hblk', fun _ => ⟨ne', hlen₁.trans hlen', hpre₁.trans hpre'⟩⟩

/-- The last row has the form `(0,1,2,p,i,i+1)/3`. -/
def LE (U : Pat) : Prop := ∃ D w, w.length = 3 ∧ U = D ++ [([0, 1, 2] ++ w, 3)]

theorem LE.not_m (h : LE U) (A : Pat) : Raw.case (A ++ U) ≠ .M := by
  obtain ⟨D, w, l, rfl⟩ := h
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp l
  intro h
  unfold Raw.case at h
  split at h
  · cases h
  next n =>
  split at h
  · cases h
  unfold Raw.kind at h
  rw [if_neg n, ← List.append_assoc, List.getLast?_concat] at h
  simp at h

theorem LE.relabel (h : LE U) (p d : ℕ) : LE (relabel p d U) := by
  obtain ⟨D, w, l, rfl⟩ := h
  refine ⟨Product.relabel p d D, w.map (jump p d), by rw [List.length_map]; exact l, ?_⟩
  rw [Product.relabel, List.map_append]
  simp [Product.relabel, mapRow, jump, sh]

theorem LE.app (h : LE U) (A : Pat) : LE (A ++ U) := by
  obtain ⟨D, w, l, rfl⟩ := h
  exact ⟨A ++ D, w, l, (List.append_assoc ..).symm⟩

theorem le_firstLimit (h : LE U) : FirstLimit (stem ++ U) (stem ++ U) 0 :=
  ⟨.refl _, h.not_m stem⟩

theorem le_layer (h : LE V) (p : ℕ) (U : Pat) : LE (layer p U V) :=
  (h.relabel p U.length).app U

/-! ## 3. Exact call counts and row growth for `layer`, `ready`, and `readyIter` -/

theorem layer_case_eq (ha : Block A x) (hb : Block B y) (ne : B ≠ []) :
    Raw.case (stem ++ layer p A B) = Raw.case (stem ++ B) := by
  obtain ⟨D, t, rfl⟩ := (RawTransientClosure.nil_or_last B).resolve_left ne
  have vx := hb.root.valid
  rw [← List.append_assoc] at vx
  rw [as_layer]
  rcases Form.view (RawAffineTransient.rowAt_last vx) (hb.linked t (by simp)) with hi | ⟨q, lo, _, rfl⟩
  · obtain ⟨e1, e2⟩ := active_tags (pivot := p) ha.root.valid vx hi
    rw [List.append_assoc] at e1
    rw [e1, e2]
  · have big : 4 ≤ (stem ++ D).length + 1 := by
      have : stem.length = 3 := rfl
      rw [List.length_append, this]; omega
    obtain ⟨e1, e2⟩ := node_tags (pivot := p) (U := A) (D := D) lo big
    rw [e1, e2]

theorem layer_m_step (ha : Block A x) (hb : Block B y) (ne : B ≠ [])
    (c : Raw.case (stem ++ B) = .M) (e : M (stem ++ B) = some (stem ++ B')) :
    Raw.case (stem ++ layer p A B) = .M ∧
      M (stem ++ layer p A B) = some (stem ++ layer p A B') := by
  have c' : Raw.case (stem ++ layer p A B) = .M := by rw [layer_case_eq ha hb ne, c]
  refine ⟨c', ?_⟩
  obtain ⟨D, t, rfl⟩ := (RawTransientClosure.nil_or_last B).resolve_left ne
  have vx := hb.root.valid
  rw [← List.append_assoc] at vx
  rcases Form.view (RawAffineTransient.rowAt_last vx) (hb.linked t (by simp)) with hi | ⟨q, lo, _, rfl⟩
  · obtain ⟨out, e1, e2, _⟩ := active_moves_at_cut (pivot := p) ha.root.valid ha.root.stable
      vx (Linked.cat.mp hb.linked).1 hi
    rw [List.append_assoc] at e1
    rw [e1] at e
    obtain ⟨Y, hY, eqY⟩ := Option.map_eq_some_iff.mp e
    obtain rfl := List.append_cancel_left eqY
    rw [as_layer, as_layer, e2, hY]
    rfl
  · have big : 4 ≤ (stem ++ D).length + 1 := by
      have : stem.length = 3 := rfl
      rw [List.length_append, this]; omega
    rw [(node_tags (pivot := p) (U := A) (D := D) lo big).1] at c
    cases c

theorem mrun_layer (ha : Block A x) (hb : Block B y) (ne : B ≠ [])
    (h : MRun k (stem ++ B) (stem ++ B')) :
    MRun k (stem ++ layer p A B) (stem ++ layer p A B') := by
  induction k generalizing B with
  | zero =>
    cases h
    exact .refl _
  | succ k ih =>
    cases h with
    | step c e r' =>
      obtain ⟨B₁, hm, hblk₁, ne₁, _, _⟩ := block_m_step hb c
      rw [hm] at e
      obtain rfl := Option.some.inj e
      obtain ⟨c', e'⟩ := layer_m_step ha hb ne c hm
      exact .step c' e' (ih hblk₁ ne₁ r')

theorem firstLimit_layer (ha : Block A x) (hb : Block B y) (ne : B ≠ [])
    (h : FirstLimit (stem ++ B) (stem ++ B') k) :
    FirstLimit (stem ++ layer p A B) (stem ++ layer p A B') k := by
  obtain ⟨r, nc⟩ := h
  obtain ⟨B'', eqB, hblk', hrest⟩ := block_mrun hb r
  obtain rfl := List.append_cancel_left eqB
  obtain ⟨ne', _, _⟩ := hrest ne
  refine ⟨mrun_layer ha hb ne r, ?_⟩
  rw [layer_case_eq ha hblk' ne']
  exact nc

theorem layer_length (p : ℕ) (A B : Pat) : (layer p A B).length = A.length + B.length := by
  simp [layer, relabel]

theorem layer_added_rows (p : ℕ) (A B B' : Pat) :
    (layer p A B').length - (layer p A B).length = B'.length - B.length := by
  simp only [layer_length]
  omega

theorem ready_length (U : Pat) : (RoadCrossRoot.Calc.ready U).length = U.length + 1 := by
  simp [RoadCrossRoot.Calc.ready]

theorem ready_case_M (h : Block U x) (ne : U ≠ []) :
    Raw.case (stem ++ RoadCrossRoot.Calc.ready U) = .M ∧
      M (stem ++ RoadCrossRoot.Calc.ready U) = some (stem ++ layer 1 U U) := by
  have n : 0 < U.length := List.length_pos_iff.mpr ne
  have cp := diagonal_copy h.root.valid n
  rw [List.append_assoc] at cp
  have hm : M (stem ++ RoadCrossRoot.Calc.ready U) = some (stem ++ layer 1 U U) :=
    M_of_triv cp (fun r m z => by simpa using (h.opow h n).root.stable [] r m z)
  have c : Raw.case (stem ++ RoadCrossRoot.Calc.ready U) = .M := by
    have hlen : (stem ++ (U ++ [BOGainMultiplication.stub (slot U)])).length ≠ 2 := by
      simp only [List.length_append, List.length_singleton, stem_len]
      omega
    change Raw.case (stem ++ (U ++ [BOGainMultiplication.stub (slot U)])) = .M
    unfold Raw.case
    rw [if_neg hlen, cp]
    simp only [reduceCtorEq, if_false]
    unfold Raw.kind
    rw [if_neg hlen, ← List.append_assoc, List.getLast?_concat]
    have hstub : (BOGainMultiplication.stub (slot U)).1.length = 4 := by
      simp [BOGainMultiplication.stub]
    simp [hstub]
  exact ⟨c, hm⟩

theorem firstLimit_ready (h : Block U x) (ne : U ≠ [])
    (fl : FirstLimit (stem ++ U) (stem ++ U') k) :
    FirstLimit (stem ++ RoadCrossRoot.Calc.ready U) (stem ++ layer 1 U U') (k + 1) := by
  obtain ⟨c, hm⟩ := ready_case_M h ne
  exact .step c hm (firstLimit_layer h h ne fl).1 |> fun r => ⟨r, (firstLimit_layer h h ne fl).2⟩

/-- `n`-fold iterated self-power `ready^[n] U`. -/
def readyIter : ℕ → Pat → Pat
  | 0, U => U
  | n + 1, U => RoadCrossRoot.Calc.ready (readyIter n U)

/-- Explicit first limit block of `readyIter n U` when `U` is a limit block. -/
def readyLimit : ℕ → Pat → Pat
  | 0, U => U
  | n + 1, U => layer 1 (readyIter n U) (readyLimit n U)

/-- `n`-fold iterated self-exponentiation `x ↦ x^x`. -/
noncomputable def selfPow : ℕ → O → O
  | 0, x => x
  | n + 1, x => selfPow n x ^ selfPow n x

theorem readyIter_length (n : ℕ) (U : Pat) : (readyIter n U).length = U.length + n := by
  induction n with
  | zero => simp [readyIter]
  | succ n ih => simp [readyIter, ready_length, ih, Nat.add_assoc]

theorem readyIter_ne (n : ℕ) (ne : U ≠ []) : readyIter n U ≠ [] := by
  intro e
  have h1 := congrArg List.length e
  rw [readyIter_length, List.length_nil] at h1
  have h2 : 0 < U.length := List.length_pos_iff.mpr ne
  omega

theorem readyLimit_length_mul2 (n : ℕ) (U : Pat) :
    2 * (readyLimit n U).length = 2 * (n + 1) * U.length + n * (n - 1) := by
  induction n with
  | zero => simp [readyLimit]
  | succ n ih =>
    simp only [readyLimit, layer_length, readyIter_length]
    cases n with
    | zero => simp [readyLimit]; ring
    | succ m =>
      have h1 : 2 * (readyLimit (m + 1) U).length = 2 * (m + 2) * U.length + (m + 1) * m := ih
      simp only [Nat.add_sub_cancel] at h1 ⊢
      linarith

theorem readyLimit_length (n : ℕ) (U : Pat) :
    (readyLimit n U).length = (n + 1) * U.length + n * (n - 1) / 2 := by
  have h := readyLimit_length_mul2 n U
  have heven : 2 ∣ n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  have h2 : 2 * (readyLimit n U).length = 2 * ((n + 1) * U.length + n * (n - 1) / 2) := by
    calc 2 * (readyLimit n U).length
        = 2 * (n + 1) * U.length + n * (n - 1) := h
      _ = 2 * (n + 1) * U.length + 2 * (n * (n - 1) / 2) := by rw [hdiv]
      _ = 2 * ((n + 1) * U.length + n * (n - 1) / 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

theorem readyIter_added_rows (n : ℕ) (ne : U ≠ []) :
    (readyLimit n U).length - (readyIter n U).length = n * (U.length - 1) + n * (n - 1) / 2 := by
  rw [readyLimit_length, readyIter_length]
  have hpos : 1 ≤ U.length := List.length_pos_iff.mpr ne
  have : (n + 1) * U.length = U.length + n * U.length := by ring
  have : n * U.length = n * (U.length - 1) + n := by
    have hU : U.length = (U.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [hU]
    ring
  omega

theorem readyIter_assembled (h : RoadCrossRoot.Calc.Assembled U x) (ne : U ≠ []) (n : ℕ) :
    RoadCrossRoot.Calc.Assembled (readyIter n U) (selfPow n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih.diag (List.length_pos_iff.mpr (readyIter_ne n ne))

theorem readyLimit_assembled (h : RoadCrossRoot.Calc.Assembled U x) (ne : U ≠ []) (n : ℕ) :
    RoadCrossRoot.Calc.Assembled (readyLimit n U) (selfPow n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (readyIter_assembled h ne n).pow ih (List.length_pos_iff.mpr (readyIter_ne n ne))

theorem readyLimit_le (h : LE U) (n : ℕ) : LE (readyLimit n U) := by
  induction n with
  | zero => exact h
  | succ n ih => exact le_layer ih 1 (readyIter n U)

/-- **Exact first limit tape of `readyIter n U`**:
takes exactly `n` rule-5 calls and lands on `stem ++ readyLimit n U`. -/
theorem firstLimit_readyIter (h : RoadCrossRoot.Calc.Assembled U x) (ne : U ≠ []) (hle : LE U) (n : ℕ) :
    FirstLimit (stem ++ readyIter n U) (stem ++ readyLimit n U) n := by
  induction n with
  | zero => exact le_firstLimit hle
  | succ n ih =>
    exact firstLimit_ready (readyIter_assembled h ne n).block (readyIter_ne n ne) ih

/-! ## 4. Concrete witnesses (`atomRows`, `atom2`) and non-dependence on rank or description -/

theorem atom_le : LE RoadCrossRoot.Calc.atomRows :=
  ⟨[], [3, 4, 5], rfl, by simp [RoadCrossRoot.Calc.atomRows, nodeRow]⟩

theorem atom_ne : RoadCrossRoot.Calc.atomRows ≠ [] := by decide

theorem atom_assembled : RoadCrossRoot.Calc.Assembled RoadCrossRoot.Calc.atomRows ω :=
  .pure RoadCrossRoot.Calc.atom_block.linked RoadCrossRoot.Calc.atom_block.root.valid
    (by unfold RawNodeProjection.Pure; decide) RoadCrossRoot.Calc.atom_block.rank

/-- Tightness of `m_length_le`: a genuine rule-5 step on an assembled block can add `0` rows
(replacing the 1-row stub with a 1-row shifted copy of `atomRows`). -/
theorem zero_added_rows_witness :
    let U := readyIter 1 RoadCrossRoot.Calc.atomRows
    let L := readyLimit 1 RoadCrossRoot.Calc.atomRows
    RoadCrossRoot.Calc.Assembled U (ω ^ ω) ∧
    FirstLimit (stem ++ U) (stem ++ L) 1 ∧
    U.length = 2 ∧ L.length = 2 ∧ L.length - U.length = 0 := by
  refine ⟨readyIter_assembled atom_assembled atom_ne 1,
    firstLimit_readyIter atom_assembled atom_ne atom_le 1, ?_, ?_, ?_⟩
  · rw [readyIter_length]; rfl
  · rw [readyLimit_length]; rfl
  · rw [readyIter_added_rows 1 atom_ne]; rfl

/-- Base 2-row assembled block `atom2 = layer 1 atomRows atomRows` of rank `ω ^ ω`. -/
def atom2 : Pat := layer 1 RoadCrossRoot.Calc.atomRows RoadCrossRoot.Calc.atomRows

theorem atom2_len : atom2.length = 2 := by
  simp [atom2, layer_length, RoadCrossRoot.Calc.atomRows]

theorem atom2_ne : atom2 ≠ [] := by
  intro h; have := atom2_len; simp [h] at this

theorem atom2_le : LE atom2 := le_layer atom_le 1 RoadCrossRoot.Calc.atomRows

theorem atom2_assembled : RoadCrossRoot.Calc.Assembled atom2 (ω ^ ω) :=
  atom_assembled.pow atom_assembled (by decide)

/-- Two assembled blocks of the same rank have the exact same `OrdP` leaf term (`leafP`). -/
theorem assembled_same_rank_same_leafP (hU : RoadCrossRoot.Calc.Assembled U x)
    (hV : RoadCrossRoot.Calc.Assembled V x) :
    ∃ t, leafP (stem ++ U) = some t ∧ leafP (stem ++ V) = some t := by
  have isU : (leafP (stem ++ U)).isSome = true :=
    leafP_iff.mpr (.inr ⟨U, rfl, .asm hU⟩)
  have isV : (leafP (stem ++ V)).isSome = true :=
    leafP_iff.mpr (.inr ⟨V, rfl, .asm hV⟩)
  obtain ⟨t₁, e₁⟩ := Option.isSome_iff_exists.mp isU
  obtain ⟨t₂, e₂⟩ := Option.isSome_iff_exists.mp isV
  have r₁ := leafP_sound e₁
  have r₂ := leafP_sound e₂
  have eqv : vl t₁ = vl t₂ :=
    (hasRankRaw_unique r₁.rank hU.block.rank).trans (hasRankRaw_unique hV.block.rank r₂.rank)
  have eqt : t₁ = t₂ := RoadCrossRoot.Compose.Te.val_inj r₁.nf r₂.nf eqv
  exact ⟨t₁, e₁, eqt ▸ e₂⟩

/-- **Same rank and same `leafP` term, arbitrary call count `n` vs `0`**:
for every `n`, `readyIter n atom2` and `readyLimit n atom2` are both assembled
(hence in `OrdZ` and `OrdP`), have the exact same rank `selfPow n (ω ^ ω)` and the same
`leafP` normal term, yet take `n` vs `0` rule-5 calls and add `n + n * (n - 1) / 2` vs `0` rows. -/
theorem call_count_not_rank_invariant (n : ℕ) :
    ∃ U₁ U₂ : Pat,
      RoadCrossRoot.Calc.Assembled U₁ (selfPow n (ω ^ ω)) ∧
      RoadCrossRoot.Calc.Assembled U₂ (selfPow n (ω ^ ω)) ∧
      OrdZ (stem ++ U₁) ∧ OrdZ (stem ++ U₂) ∧
      OrdP (stem ++ U₁) ∧ OrdP (stem ++ U₂) ∧
      (∃ t, leafP (stem ++ U₁) = some t ∧ leafP (stem ++ U₂) = some t) ∧
      FirstLimit (stem ++ U₁) (stem ++ U₂) n ∧
      FirstLimit (stem ++ U₂) (stem ++ U₂) 0 ∧
      U₁.length = 2 + n ∧
      U₂.length = 2 * (n + 1) + n * (n - 1) / 2 ∧
      U₂.length - U₁.length = n + n * (n - 1) / 2 := by
  have h₁ := readyIter_assembled atom2_assembled atom2_ne n
  have h₂ := readyLimit_assembled atom2_assembled atom2_ne n
  refine ⟨readyIter n atom2, readyLimit n atom2, h₁, h₂,
    .block h₁, .block h₂, .block (.asm h₁), .block (.asm h₂),
    assembled_same_rank_same_leafP h₁ h₂,
    firstLimit_readyIter atom2_assembled atom2_ne atom2_le n,
    le_firstLimit (readyLimit_le atom2_le n), ?_, ?_, ?_⟩
  · rw [readyIter_length, atom2_len]
  · rw [readyLimit_length, atom2_len]; omega
  · rw [readyIter_added_rows n atom2_ne, atom2_len]; omega

/-! ## 5. Joinability, prefix obstruction, and same-rank tapes with different limit tapes -/

/-- Two ranked tapes reach the same first limit tape iff they are joinable under `MRun`. -/
theorem same_firstLimit_iff_joinable (rP : Ranked P) (_ : Ranked Q) :
    (∃ L k₁ k₂, FirstLimit P L k₁ ∧ FirstLimit Q L k₂) ↔
      (∃ R k₁ k₂, MRun k₁ P R ∧ MRun k₂ Q R) := by
  constructor
  · rintro ⟨L, k₁, k₂, h₁, h₂⟩
    exact ⟨L, k₁, k₂, h₁.1, h₂.1⟩
  · rintro ⟨R, k₁, k₂, h₁, h₂⟩
    obtain ⟨x, hx⟩ := rP
    have hR : Ranked R := ⟨x, mrun_rank h₁ hx⟩
    obtain ⟨L, k, hL⟩ := firstLimit_exists hR
    exact ⟨L, k₁ + k, k₂ + k, ⟨mrun_trans h₁ hL.1, hL.2⟩, ⟨mrun_trans h₂ hL.1, hL.2⟩⟩

theorem prefixes_comparable {A B C : Pat} (hA : A <+: C) (hB : B <+: C) :
    A <+: B ∨ B <+: A := by
  obtain ⟨R₁, rfl⟩ := hA
  obtain ⟨R₂, hEq⟩ := hB
  rcases le_total A.length B.length with hle | hle
  · left
    have : A = B.take A.length := by
      have h1 := congrArg (List.take A.length) hEq
      rw [List.take_left, List.take_append_of_le_length hle] at h1
      exact h1.symm
    rw [this]
    exact List.take_prefix _ _
  · right
    have : B = A.take B.length := by
      have h1 := congrArg (List.take B.length) hEq.symm
      rw [List.take_left, List.take_append_of_le_length hle] at h1
      exact h1.symm
    rw [this]
    exact List.take_prefix _ _

/-- **Necessary prefix condition**: if two nonempty blocks reach the same first limit tape,
their `dropLast` prefixes must be prefix-comparable. -/
theorem same_firstLimit_prefix_comparable (hU : Block U x) (hV : Block V y)
    (neU : U ≠ []) (neV : V ≠ [])
    (flU : FirstLimit (stem ++ U) L k₁) (flV : FirstLimit (stem ++ V) L k₂) :
    U.dropLast <+: V.dropLast ∨ V.dropLast <+: U.dropLast := by
  obtain ⟨W₁, eq₁, _, hrest₁⟩ := block_mrun hU flU.1
  obtain ⟨W₂, eq₂, _, hrest₂⟩ := block_mrun hV flV.1
  have eqW : W₁ = W₂ := List.append_cancel_left (eq₁.symm.trans eq₂)
  subst eqW
  exact prefixes_comparable (hrest₁ neU).2.2 (hrest₂ neV).2.2

/-- **Same rank and same `leafP` term, different first limit tapes** (even with both tapes in
`Assembled` / `OrdZ` / `OrdP` and both calling for rule 5): `readyIter 2 atom2` vs
`layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)`. -/
theorem same_rank_diff_firstLimit :
    let U₁ := readyIter 2 atom2
    let U₂ := layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)
    let L₁ := readyLimit 2 atom2
    let L₂ := layer 1 (layer 1 atom2 atom2) (layer 1 atom2 atom2)
    RoadCrossRoot.Calc.Assembled U₁ (selfPow 2 (ω ^ ω)) ∧
    RoadCrossRoot.Calc.Assembled U₂ (selfPow 2 (ω ^ ω)) ∧
    OrdZ (stem ++ U₁) ∧ OrdZ (stem ++ U₂) ∧
    OrdP (stem ++ U₁) ∧ OrdP (stem ++ U₂) ∧
    (∃ t, leafP (stem ++ U₁) = some t ∧ leafP (stem ++ U₂) = some t) ∧
    Raw.case (stem ++ U₁) = .M ∧
    Raw.case (stem ++ U₂) = .M ∧
    FirstLimit (stem ++ U₁) (stem ++ L₁) 2 ∧
    FirstLimit (stem ++ U₂) (stem ++ L₂) 1 ∧
    stem ++ L₁ ≠ stem ++ L₂ := by
  have h1 : RoadCrossRoot.Calc.Assembled (layer 1 atom2 atom2) (selfPow 1 (ω ^ ω)) :=
    atom2_assembled.pow atom2_assembled (List.length_pos_iff.mpr atom2_ne)
  have h2 : RoadCrossRoot.Calc.Assembled (readyIter 1 atom2) (selfPow 1 (ω ^ ω)) :=
    readyIter_assembled atom2_assembled atom2_ne 1
  have hU₁ : RoadCrossRoot.Calc.Assembled (readyIter 2 atom2) (selfPow 2 (ω ^ ω)) :=
    readyIter_assembled atom2_assembled atom2_ne 2
  have hU₂ : RoadCrossRoot.Calc.Assembled (layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2))
      (selfPow 2 (ω ^ ω)) :=
    h1.pow h2 (by simp [layer_length, atom2_len])
  have fl₁ : FirstLimit (stem ++ readyIter 2 atom2) (stem ++ readyLimit 2 atom2) 2 :=
    firstLimit_readyIter atom2_assembled atom2_ne atom2_le 2
  have fl_r1 : FirstLimit (stem ++ readyIter 1 atom2) (stem ++ layer 1 atom2 atom2) 1 :=
    firstLimit_readyIter atom2_assembled atom2_ne atom2_le 1
  have fl₂ : FirstLimit (stem ++ layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2))
      (stem ++ layer 1 (layer 1 atom2 atom2) (layer 1 atom2 atom2)) 1 :=
    firstLimit_layer h1.block h2.block (readyIter_ne 1 atom2_ne) fl_r1
  have c₁ : Raw.case (stem ++ readyIter 2 atom2) = .M :=
    (ready_case_M (readyIter_assembled atom2_assembled atom2_ne 1).block (readyIter_ne 1 atom2_ne)).1
  have c₂ : Raw.case (stem ++ layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)) = .M := by
    rw [layer_case_eq h1.block h2.block (readyIter_ne 1 atom2_ne)]
    exact (ready_case_M atom2_assembled.block atom2_ne).1
  refine ⟨hU₁, hU₂, .block hU₁, .block hU₂, .block (.asm hU₁), .block (.asm hU₂),
    assembled_same_rank_same_leafP hU₁ hU₂, c₁, c₂, fl₁, fl₂, ?_⟩
  intro hEq
  have hlen := congrArg List.length hEq
  simp only [List.length_append, readyLimit, layer_length, readyIter_length] at hlen
  have hf : atom2.length = 2 := atom2_len
  omega

/-! ## 6. Computable rule-5 normal form and sound-but-incomplete equal-rank test -/

/-- Fuel-bounded computation of the first non-`M` tape under rule 5. -/
def firstLimitFuel : ℕ → Pat → Option Pat
  | 0, P => if Raw.case P = .M then none else some P
  | n + 1, P => if Raw.case P = .M then (M P).bind (firstLimitFuel n) else some P

theorem firstLimitFuel_sound : ∀ {n P L}, firstLimitFuel n P = some L →
    ∃ k ≤ n, FirstLimit P L k
  | 0, P, L, h => by
    unfold firstLimitFuel at h
    split at h
    · cases h
    · next nc =>
      obtain rfl := Option.some.inj h
      exact ⟨0, le_rfl, .refl P, nc⟩
  | n + 1, P, L, h => by
    unfold firstLimitFuel at h
    split at h
    · next c =>
      obtain ⟨Q, e, hQ⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, hk, rQ, nc⟩ := firstLimitFuel_sound hQ
      exact ⟨k + 1, Nat.succ_le_succ hk, .step c e rQ, nc⟩
    · next nc =>
      obtain rfl := Option.some.inj h
      exact ⟨0, Nat.zero_le _, .refl P, nc⟩

theorem firstLimitFuel_of_firstLimit : ∀ {k n P L}, k ≤ n → FirstLimit P L k →
    firstLimitFuel n P = some L
  | 0, n, P, L, _, ⟨r, nc⟩ => by
    cases r
    cases n <;> simp [firstLimitFuel, nc]
  | k + 1, n, P, L, hle, ⟨r, nc⟩ => by
    cases n with
    | zero => omega
    | succ n =>
      cases r with
      | step c e r' =>
        simp only [firstLimitFuel, c, if_true, e, Option.bind_some]
        exact firstLimitFuel_of_firstLimit (Nat.le_of_succ_le_succ hle) ⟨r', nc⟩

theorem firstLimitFuel_complete (r : Ranked P) :
    ∃ L k, FirstLimit P L k ∧ ∀ n ≥ k, firstLimitFuel n P = some L := by
  obtain ⟨L, k, fl⟩ := firstLimit_exists r
  exact ⟨L, k, fl, fun _ hle => firstLimitFuel_of_firstLimit hle fl⟩

/-- Equal-rank test by comparing rule-5 first limit tapes. -/
def eqByFirstLimit (n : ℕ) (P Q : Pat) : Bool :=
  match firstLimitFuel n P, firstLimitFuel n Q with
  | some L₁, some L₂ => decide (L₁ = L₂)
  | _, _ => false

/-- **Soundness**: whenever `eqByFirstLimit` returns `true`, the two tapes have the same rank. -/
theorem eqByFirstLimit_sound (h : eqByFirstLimit n P Q = true)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q y) : x = y := by
  unfold eqByFirstLimit at h
  cases h₁ : firstLimitFuel n P with
  | none => rw [h₁] at h; cases h
  | some L₁ =>
    cases h₂ : firstLimitFuel n Q with
    | none => rw [h₁, h₂] at h; cases h
    | some L₂ =>
      rw [h₁, h₂] at h
      have eqL : L₁ = L₂ := of_decide_eq_true h
      subst eqL
      obtain ⟨k₁, _, fl₁⟩ := firstLimitFuel_sound h₁
      obtain ⟨k₂, _, fl₂⟩ := firstLimitFuel_sound h₂
      exact hasRankRaw_unique (mrun_rank fl₁.1 rP) (mrun_rank fl₂.1 rQ)

/-- **Incompleteness**: two assembled blocks of the same rank and same `leafP` normal term for
which `eqByFirstLimit` returns `false` at every fuel `n`. -/
theorem eqByFirstLimit_incomplete :
    ∃ U₁ U₂ : Pat, ∃ x : O,
      RoadCrossRoot.Calc.Assembled U₁ x ∧
      RoadCrossRoot.Calc.Assembled U₂ x ∧
      (∃ t, leafP (stem ++ U₁) = some t ∧ leafP (stem ++ U₂) = some t) ∧
      ∀ n, eqByFirstLimit n (stem ++ U₁) (stem ++ U₂) = false := by
  let U₁ := readyIter 2 atom2
  let U₂ := layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)
  obtain ⟨hU₁, hU₂, _, _, _, _, hLeaf, _, _, fl₁, fl₂, hne⟩ := same_rank_diff_firstLimit
  refine ⟨U₁, U₂, selfPow 2 (ω ^ ω), hU₁, hU₂, hLeaf, fun n => ?_⟩
  by_contra h
  have ht : eqByFirstLimit n (stem ++ U₁) (stem ++ U₂) = true := by
    cases eq : eqByFirstLimit n (stem ++ U₁) (stem ++ U₂) <;> simp_all
  unfold eqByFirstLimit at ht
  cases h₁ : firstLimitFuel n (stem ++ U₁) with
  | none => rw [h₁] at ht; cases ht
  | some L₁ =>
    cases h₂ : firstLimitFuel n (stem ++ U₂) with
    | none => rw [h₁, h₂] at ht; cases ht
    | some L₂ =>
      rw [h₁, h₂] at ht
      have eqL : L₁ = L₂ := of_decide_eq_true ht
      obtain ⟨k₁, _, fl₁'⟩ := firstLimitFuel_sound h₁
      obtain ⟨k₂, _, fl₂'⟩ := firstLimitFuel_sound h₂
      obtain ⟨rfl, _⟩ := firstLimit_unique fl₁ fl₁'
      obtain ⟨rfl, _⟩ := firstLimit_unique fl₂ fl₂'
      exact hne eqL

end LogicUnity.CrossRepo.GeminiFirstLimitBlock

#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_unique
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_idempotent
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_m_step
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_exists
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.m_length_le
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.m_dropLast_prefix
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.block_case_trichotomy
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.block_mrun
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_layer
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_ready
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_readyIter
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.zero_added_rows_witness
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.call_count_not_rank_invariant
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_firstLimit_iff_joinable
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_firstLimit_prefix_comparable
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_rank_diff_firstLimit
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimitFuel_sound
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimitFuel_complete
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.eqByFirstLimit_sound
#print axioms LogicUnity.CrossRepo.GeminiFirstLimitBlock.eqByFirstLimit_incomplete

