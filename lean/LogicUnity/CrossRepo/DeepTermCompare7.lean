import LogicUnity.CrossRepo.DeepTermCompare7Next

/-! # The fragment `InV`: copy chains of transfinite depth, read at a unit

`InU` (A-R1026) reads a copy head over the empty body with nodes under it. Its leaf limit nests
the heads (`DeepTermCompare6.nested_is_call`): `copy (copy nil k₁) k₁`, outside `InU`.
`InV ⊇ InU` (`inU_inV`) adds

* **chain bodies** (`ChainOK`): copy chains over the empty body (each head over a body of
  count `0`; nodes of any `InV` value under each head), then node sums on top (a count
  `v`). The stem is `lit γ`, `γ = g₀ + n` with `g₀` zero or a limit (`ch`);
* **chain forests** (`MarkOK`): one chain marker over the empty forest, or several markers
  whose bodies have the same stem; the forest operator is `it (lit γ) A (action 0)` with `A`
  the sum of the `ω^v` (`mc`);
* a unit over a chain forest, read by `nextPt` (`chainRead`): the least value of
  `Sec γ F A` above the argument (γ a limit, or `A` a limit), or of `Sec (γ-1) F (ω^ω^x)`
  (γ a successor, one marker of count `0`); `chainRead_spec`, from `it_lit_lim_all`,
  `it_lit_limit`, `lit_succ_val`.

Results: `nfV_spec`, `cmpV_spec`, **`cmpV_rank`**, `inU_inV`, **`nested_inV`** (the call that
left `InU` is inside), closure lemmas for the calls of chain units (`copyLeaf_inV`,
`moveCopy_inV`, `deep_inV`, `countNode_inV`, `markLeaf_inV`), and the exact next obstacle
(`DeepTermCompare7Obstacle`). -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.Lanes.AstraA (action calibrates)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one iter_add)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root root_val)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC InU nfU nfU_spec nfUc nfUc_spec secCode
  secCode_spec svoC svoC_spec om_val)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_zero lit_raises deepStem_lit deepStem_congr
  iter_congr)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (Code F F_normal F_pos good_zero good_node
  eval_zero eval_node power power_spec plus plus_spec one one_spec one_ne_zero'
  eval_pos_of_pre pre_of_good eval_eq_zero_iff)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-! ## 1. Codes -/

def natC : ℕ → TC
  | 0 => .zero
  | n+1 => .node .zero (n+1) .zero

theorem natC_spec (n : ℕ) : (natC n).Good ∧ tev (natC n) = n := by
  cases n with
  | zero => exact ⟨good_zero, by simp [natC, eval_zero]⟩
  | succ m =>
    refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.succ_pos m, ?_, ?_⟩, ?_⟩
    · rw [eval_zero, opow_zero]; exact zero_lt_one
    · simp [Code.IsAtom]
    · rw [natC, eval_node, eval_zero, opow_zero, one_mul, add_zero]

theorem power_ne_zero (t : TC) : power t ≠ .zero := by
  cases t <;> simp [power]

theorem code_ne_zero {t : TC} (ht : t.Good) (h : tev t ≠ 0) : t ≠ .zero := by
  rintro rfl; exact h eval_zero

theorem val_ne_zero {t : TC} (ht : t.Good) (h : t ≠ .zero) : tev t ≠ 0 :=
  (eval_pos_of_pre (pre_of_good ht) h).ne'

/-! ## 2. Chain bodies and chain forests -/

/-- A body (or any term built by `nil`, `node`, `copy`) whose stem is `lit (g₀ + n)` on
expansive operators and whose value is `v`; `g₀` is zero or a limit. -/
def ChainOK (g0 : TC) (n : ℕ) (v : TC) (t : Term z) : Prop :=
  g0.Good ∧ v.Good ∧ (tev g0 = 0 ∨ IsSuccLimit (tev g0)) ∧ t.eval.val = tev v ∧
    ∀ g, Exp g → t.eval.stem g = lit (tev g0 + n) g

/-- A forest operator `it (lit (g₀ + n)) A (action 0)` with `A ≠ 0`, made of `cnt` markers, the
last of count `lv`. -/
def MarkOK (g0 : TC) (n : ℕ) (A : TC) (cnt : ℕ) (lv : TC) (op : O → O) : Prop :=
  0 < cnt ∧ g0.Good ∧ A.Good ∧ lv.Good ∧ A ≠ .zero ∧ (tev g0 = 0 ∨ IsSuccLimit (tev g0)) ∧
    (lv ≠ .zero → IsSuccLimit (tev A)) ∧ (lv = .zero → cnt = 1 → tev A = 1) ∧
    op = it (lit (tev g0 + n)) (tev A) (action 0)

/-- Reading a unit over a chain forest. -/
def chainRead (g0 : TC) (n : ℕ) (A : TC) (cnt : ℕ) (lv a : TC) : Option TC :=
  match n with
  | 0 => if g0 = .zero then none else some (nextPt g0 A a)
  | m+1 =>
    if lv ≠ .zero then some (nextPt (plus g0 (natC (m+1))) A a)
    else if cnt = 1 then some (nextPt (plus g0 (natC m)) (power (power a)) a)
    else none

theorem scale0 : LogicUnity.Lanes.AstraA.scale 0 = F := rfl

/-- **The reading is correct.** -/
theorem chainRead_spec {g0 A lv a c : TC} {n cnt : ℕ} {op : O → O}
    (M : MarkOK g0 n A cnt lv op) (ha : a.Good) (h : chainRead g0 n A cnt lv a = some c) :
    c.Good ∧ tev c = op (tev a) := by
  obtain ⟨-, g0g, Ag, lvg, A0, glim, Alim, A1, rfl⟩ := M
  have cal := LogicUnity.Lanes.AstraA.calibrates 0
  have Apos : tev A ≠ 0 := val_ne_zero Ag A0
  cases n with
  | zero =>
    simp only [chainRead] at h
    split_ifs at h with hg
    cases h
    have lγ : IsSuccLimit (tev g0) := glim.resolve_left (val_ne_zero g0g hg)
    obtain ⟨cg, cl⟩ := nextPt_spec g0g Ag A0 ha
    refine ⟨cg, cl.unique ?_⟩
    have H := it_lit_lim_all lγ cal Apos (tev a)
    rw [Nat.cast_zero, add_zero]
    exact H
  | succ m =>
    simp only [chainRead] at h
    split_ifs at h with hl hc
    · cases h
      obtain ⟨pg, pv⟩ := plus_spec g0 (natC (m+1)) g0g (natC_spec _).1
      rw [(natC_spec _).2] at pv
      obtain ⟨cg, cl⟩ := nextPt_spec pg Ag A0 ha
      refine ⟨cg, cl.unique ?_⟩
      have one : (1 : O) ≤ tev g0 + ((m+1 : ℕ) : O) :=
        le_add_left (by exact_mod_cast Nat.succ_pos m)
      have H := it_lit_limit one cal (Alim hl) (tev a)
      rw [pv]
      exact H
    · cases h
      have hl' : lv = .zero := by simpa using hl
      have At : tev A = 1 := A1 hl' hc
      obtain ⟨pg, pv⟩ := plus_spec g0 (natC m) g0g (natC_spec _).1
      rw [(natC_spec _).2] at pv
      obtain ⟨g1, e1⟩ := power_spec ha
      obtain ⟨g2, e2⟩ := power_spec g1
      obtain ⟨cg, cl⟩ := nextPt_spec pg g2 (power_ne_zero _) ha
      refine ⟨cg, cl.unique ?_⟩
      rw [At, iter_one, pv, e2, e1, show tev g0 + ((m+1 : ℕ) : O) = (tev g0 + m) + 1 by
        push_cast; rw [add_assoc]]
      exact lit_succ_val (tev g0 + m) cal (tev a)

/-! ## 3. The normal form -/

structure NV where
  val : Option TC
  ch : Option (TC × ℕ × TC)
  mc : Option (TC × ℕ × TC × ℕ × TC)

def copyCh (ch : Option (TC × ℕ × TC)) (kv : Option TC) : Option (TC × ℕ × TC) :=
  match ch, kv with
  | some (g0, n, v), some kc =>
    if v = .zero then
      (if kc = .zero then some (g0, n+1, .zero)
       else some (plus (plus g0 (natC n)) (power kc), 0, .zero))
    else none
  | _, _ => none

def markMc (first : Bool) (lmc : Option (TC × ℕ × TC × ℕ × TC)) (ch : Option (TC × ℕ × TC)) :
    Option (TC × ℕ × TC × ℕ × TC) :=
  if first then ch.map fun e => (e.1, e.2.1, power e.2.2, 1, e.2.2)
  else match lmc, ch with
    | some (g0, n, A, cnt, _), some (g0', n', v) =>
      if g0' = g0 ∧ n' = n then some (g0, n, plus A (power v), cnt+1, v) else none
    | _, _ => none

def isNil : Term z → Bool
  | .nil => true
  | _ => false

def nfV : Term z → NV
  | .nil => ⟨some .zero, some (.zero, 0, .zero), none⟩
  | .node i k =>
    ⟨match (nfV i).val, (nfV k).val with
      | some a, some b => some (plus a (power b))
      | _, _ => none,
     match (nfV i).ch, (nfV k).val with
      | some (g0, n, v), some b => some (g0, n, plus v (power b))
      | _, _ => none,
     none⟩
  | .unit i l =>
    ⟨if InU (Term.unit i l) then some (nfUc (Term.unit i l)) else
      match (nfV l).mc, (nfV i).val with
      | some (g0, n, A, cnt, lv), some a => chainRead g0 n A cnt lv a
      | _, _ => none,
     none, none⟩
  | .mark l b =>
    ⟨if (markMc (isNil l) (nfV l).mc (nfV b).ch).isSome then some .zero else nfU (Term.mark l b),
     none, markMc (isNil l) (nfV l).mc (nfV b).ch⟩
  | .copy b k =>
    ⟨if (copyCh (nfV b).ch (nfV k).val).isSome then some .zero else nfU (Term.copy b k),
     copyCh (nfV b).ch (nfV k).val, none⟩
  | .om i => ⟨(nfV i).val.map fun a => secCode (power (power a)), none, none⟩
  | .omega => ⟨some svoC, none, none⟩
  | .kf => ⟨none, none, none⟩

theorem copyCh_spec {b : Body} {k : Term .kids} {g0 v : TC} {n : ℕ}
    (hb : ChainOK g0 n v b) {kc : TC} (hk : kc.Good ∧ tev kc = k.eval.val)
    {e : TC × ℕ × TC} (h : copyCh (some (g0, n, v)) (some kc) = some e) :
    ChainOK e.1 e.2.1 e.2.2 (Term.copy b k) := by
  obtain ⟨g0g, vg, glim, bv, bs⟩ := hb
  simp only [copyCh] at h
  split_ifs at h with hv hk0 <;> cases h
  all_goals subst hv
  all_goals have b0 : b.eval.val = 0 := by rw [bv, eval_zero]
  all_goals
    have st : ∀ g, Exp g → (Term.copy b k).eval.stem g = lit (tev g0 + n + ω ^ k.eval.val) g := by
      intro g hg
      change LogicUnity.CrossRepo.DeepStem.deepStem k.eval.val b.eval.stem b.eval.val g = _
      rw [b0, deepStem_congr _ (Term.expansive b).2 (lit_raises _) bs 0 hg,
        deepStem_lit _ _ hg]
  · subst hk0
    refine ⟨g0g, good_zero, glim, by rw [eval_zero]; rfl, fun g hg => ?_⟩
    rw [st g hg, ← hk.2, eval_zero, opow_zero]
    push_cast; rw [add_assoc]
  · obtain ⟨ng, nv⟩ := natC_spec n
    obtain ⟨p1g, p1v⟩ := plus_spec g0 (natC n) g0g ng
    obtain ⟨pkg, pkv⟩ := power_spec hk.1
    obtain ⟨p2g, p2v⟩ := plus_spec _ _ p1g pkg
    refine ⟨p2g, good_zero, Or.inr ?_, by rw [eval_zero]; rfl, fun g hg => ?_⟩
    · rw [p2v, pkv]
      exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 (val_ne_zero hk.1 hk0))
    · rw [st g hg, p2v, pkv, p1v, nv, hk.2, Nat.cast_zero, add_zero]

/-- **Value theorem** for `InV`. -/
theorem nfV_spec : ∀ {z} (t : Term z),
    (∀ c, (nfV t).val = some c → c.Good ∧ tev c = t.eval.val) ∧
    (∀ g0 n v, (nfV t).ch = some (g0, n, v) → ChainOK g0 n v t) ∧
    (∀ g0 n A cnt lv, (nfV t).mc = some (g0, n, A, cnt, lv) → MarkOK g0 n A cnt lv t.eval.op) := by
  intro z t
  induction t with
  | nil =>
    refine ⟨fun c h => ?_, fun g0 n v h => ?_, fun _ _ _ _ _ h => by simp [nfV] at h⟩
    · simp only [nfV, Option.some.injEq] at h; subst h; exact ⟨good_zero, eval_zero⟩
    · simp only [nfV, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨good_zero, good_zero, Or.inl eval_zero, eval_zero.symm, fun g _ => ?_⟩
      rw [eval_zero, Nat.cast_zero, add_zero, lit_zero]; rfl
  | node i k hi hk =>
    refine ⟨fun c h => ?_, fun g0 n v h => ?_, fun _ _ _ _ _ h => by simp [nfV] at h⟩
    · simp only [nfV] at h
      split at h
      next a b ea eb =>
        cases h
        obtain ⟨ga, va⟩ := hi.1 a ea
        obtain ⟨gb, vb⟩ := hk.1 b eb
        obtain ⟨pg, pv⟩ := power_spec gb
        obtain ⟨g, e⟩ := plus_spec a (power b) ga pg
        refine ⟨g, ?_⟩
        change _ = i.eval.val + ω ^ k.eval.val
        rw [e, pv, va, vb]
      next => simp at h
    · simp only [nfV] at h
      split at h
      next g0' n' v' b ec eb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨g0g, vg, glim, iv, is⟩ := hi.2.1 _ _ _ ec
        obtain ⟨gb, vb⟩ := hk.1 b eb
        obtain ⟨pg, pv⟩ := power_spec gb
        obtain ⟨g, e⟩ := plus_spec v' (power b) vg pg
        refine ⟨g0g, g, glim, ?_, is⟩
        change i.eval.val + ω ^ k.eval.val = _
        rw [e, pv, iv, vb]
      next => simp at h
  | unit i l hi hl =>
    refine ⟨fun c h => ?_, fun _ _ _ h => by simp [nfV] at h, fun _ _ _ _ _ h => by
      simp [nfV] at h⟩
    simp only [nfV] at h
    split_ifs at h with hu
    · cases h; exact nfUc_spec hu
    · split at h
      next g0 n A cnt lv a em ea =>
        obtain ⟨ga, va⟩ := hi.1 a ea
        have M := hl.2.2 _ _ _ _ _ em
        obtain ⟨cg, cv⟩ := chainRead_spec M ga h
        refine ⟨cg, ?_⟩
        rw [cv, va]; rfl
      next => simp at h
  | mark l b hl hb =>
    have MC : ∀ g0 n A cnt lv, markMc (isNil l) (nfV l).mc (nfV b).ch = some (g0, n, A, cnt, lv) →
        MarkOK g0 n A cnt lv (Term.mark l b).eval.op := by
      intro g0 n A cnt lv h
      have op : (Term.mark l b).eval.op = it b.eval.stem (ω ^ b.eval.val) l.eval.op := rfl
      cases l with
      | nil =>
        simp only [markMc, isNil, if_true, Option.map_eq_some_iff] at h
        obtain ⟨⟨g0', n', v⟩, ec, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨g0g, vg, glim, bv, bs⟩ := hb.2.1 _ _ _ ec
        obtain ⟨pg, pv⟩ := power_spec vg
        refine ⟨Nat.one_pos, g0g, pg, vg, power_ne_zero _, glim, fun h0 => ?_, fun h0 _ => ?_, ?_⟩
        · rw [pv]; exact isSuccLimit_opow_left isSuccLimit_omega0 (val_ne_zero vg h0)
        · rw [pv, h0, eval_zero, opow_zero]
        · rw [op, pv, ← bv]
          exact iter_congr (lit_raises _) bs (LogicUnity.Lanes.AstraA.calibrates 0).expansive _
      | mark l' b' =>
        simp only [markMc, isNil, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        next g0' n' A' cnt' lv' g0'' n'' v em ec =>
          split_ifs at h with he
          obtain ⟨rfl, rfl⟩ := he
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨cpos, g0g, Ag, -, A0, glim, -, -, lop⟩ := hl.2.2 _ _ _ _ _ em
          obtain ⟨-, vg, -, bv, bs⟩ := hb.2.1 _ _ _ ec
          obtain ⟨pg, pv⟩ := power_spec vg
          obtain ⟨sg, sv⟩ := plus_spec A' (power v) Ag pg
          refine ⟨Nat.succ_pos _, g0g, sg, vg, code_ne_zero sg ?_, glim, fun h0 => ?_,
            fun _ h1 => ?_, ?_⟩
          · rw [sv]; exact (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.2 (val_ne_zero Ag A0))
              zero_le).ne'
          · rw [sv, pv]
            exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 (val_ne_zero vg h0))
          · omega
          · rw [op, sv, pv, ← bv, lop, iter_congr (lit_raises _) bs, iter_add (lit_raises _)
              (LogicUnity.Lanes.AstraA.calibrates 0).expansive]
            exact it_exp (lit_raises _) (LogicUnity.Lanes.AstraA.calibrates 0).expansive _
        next => simp at h
      | _ => simp [markMc, isNil, nfV] at h
    refine ⟨fun c h => ?_, fun _ _ _ h => by simp [nfV] at h, fun g0 n A cnt lv h => MC _ _ _ _ _ h⟩
    simp only [nfV] at h
    split_ifs at h with hm
    · cases h
      exact ⟨good_zero, eval_zero⟩
    · exact nfU_spec _ h
  | copy b k hb hk =>
    have CH : ∀ g0 n v, copyCh (nfV b).ch (nfV k).val = some (g0, n, v) →
        ChainOK g0 n v (Term.copy b k) := by
      intro g0 n v h
      cases ec : (nfV b).ch with
      | none => simp [copyCh, ec] at h
      | some e =>
        obtain ⟨g0', n', v'⟩ := e
        cases ek : (nfV k).val with
        | none => simp [copyCh, ec, ek] at h
        | some kc =>
          rw [ec, ek] at h
          exact copyCh_spec (hb.2.1 _ _ _ ec) (hk.1 kc ek) h
    refine ⟨fun c h => ?_, fun g0 n v h => CH _ _ _ h, fun _ _ _ _ _ h => by simp [nfV] at h⟩
    simp only [nfV] at h
    split_ifs at h with hm
    · cases h
      exact ⟨good_zero, eval_zero⟩
    · exact nfU_spec _ h
  | omega =>
    refine ⟨fun c h => ?_, fun _ _ _ h => by simp [nfV] at h, fun _ _ _ _ _ h => by
      simp [nfV] at h⟩
    simp only [nfV, Option.some.injEq] at h
    subst h
    exact svoC_spec
  | om i hi =>
    refine ⟨fun c h => ?_, fun _ _ _ h => by simp [nfV] at h, fun _ _ _ _ _ h => by
      simp [nfV] at h⟩
    simp only [nfV, Option.map_eq_some_iff] at h
    obtain ⟨a, ea, rfl⟩ := h
    obtain ⟨ga, va⟩ := hi.1 a ea
    obtain ⟨g1, e1⟩ := power_spec ga
    obtain ⟨g2, e2⟩ := power_spec g1
    obtain ⟨g, e⟩ := secCode_spec g2
    refine ⟨g, ?_⟩
    have lt : i.eval.val < LogicUnity.CrossRepo.longMinimum 1 :=
      va ▸ TransfiniteVeblenCodeBridge.eval_lt_L1 a ga
    rw [e, e2, e1, va, om_val i lt]
  | kf =>
    exact ⟨fun c h => by simp [nfV] at h, fun _ _ _ h => by simp [nfV] at h,
      fun _ _ _ _ _ h => by simp [nfV] at h⟩

/-! ## 4. The comparison -/

def InV (t : Term z) : Bool := (nfV t).val.isSome

def nfVc (t : Term z) : TC := (nfV t).val.getD .zero

theorem nfVc_spec {t : Term z} (h : InV t = true) : (nfVc t).Good ∧ tev (nfVc t) = t.eval.val := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfVc, hc, Option.getD_some]
  exact (nfV_spec t).1 c hc

def cmpV (t u : Term z) : Ordering :=
  LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nfVc t) (nfVc u)

/-- **Correctness of the comparison.** -/
theorem cmpV_spec {t u : Term z} (ht : InV t = true) (hu : InV u = true) :
    cmpV t u = compare t.eval.val u.eval.val := by
  unfold cmpV
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nfVc_spec ht).1 (nfVc_spec hu).1,
    (nfVc_spec ht).2, (nfVc_spec hu).2]

/-- **`cmpV` decides how the exact ranks of the literal patterns of fragment roots compare.** -/
theorem cmpV_rank {t u : Roots} (ht : InV t = true) (hu : InV u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmpV t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmpV_spec ht hu

/-! ## 5. `InV ⊇ InU` -/

theorem node_inV {i : Term z} {k : Term z.under} (hi : InV i = true) (hk : InV k = true) :
    InV (Term.node i k) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hk
  simp [InV, nfV, ea, eb]

theorem root_inV {i : Items} (h : InV i = true) : InV (root i) = true :=
  node_inV rfl (node_inV rfl h)

theorem inU_inV : ∀ {z} (t : Term z), InU t = true → InV t = true := by
  intro z t
  induction t with
  | nil => intro _; rfl
  | node i k hi hk =>
    intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    simp only [nfU] at hc
    split at hc
    next a b ea eb =>
      exact node_inV (hi (by simp [InU, ea])) (hk (by simp [InU, eb]))
    next => simp at hc
  | unit i l _ _ => intro h; simp [InV, nfV, h]
  | mark l b _ _ =>
    intro h
    simp only [InV, nfV]
    split_ifs
    · rfl
    · exact h
  | copy b k _ _ =>
    intro h
    simp only [InV, nfV]
    split_ifs
    · rfl
    · exact h
  | omega => intro _; rfl
  | om i hi =>
    intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    simp only [nfU, Option.map_eq_some_iff] at hc
    obtain ⟨a, ea, -⟩ := hc
    have := hi (by simp [InU, ea])
    obtain ⟨a', ea'⟩ := Option.isSome_iff_exists.1 this
    simp [InV, nfV, ea']
  | kf => intro h; simp [InU, nfU] at h

/-! ## 6. Chain units and their calls -/

/-- A chain body with a positive stem, read at a unit, is in the fragment. -/
theorem chainUnit_inV {i : Items} {b : Body} {g0 v : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, v)) (hγ : g0 ≠ .zero ∨ n ≠ 0) :
    InV (Term.unit i (.mark .nil b)) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  simp only [InV, nfV]
  split_ifs
  · rfl
  · simp only [markMc, isNil, if_true, hb, Option.map_some, ea]
    cases n with
    | zero =>
      have : g0 ≠ .zero := hγ.resolve_right (by simp)
      simp [chainRead, this]
    | succ m =>
      simp only [chainRead]
      split_ifs <;> simp_all

/-- Adding a head with nodes under it to a chain of count `0`. -/
theorem copy_ch {b : Body} {k : Term .kids} {g0 : TC} {n : ℕ} (hb : (nfV b).ch = some (g0, n, .zero))
    (hk : InV k = true) : ∃ g0', (nfV (Term.copy b k)).ch = some (g0', 0, .zero) ∧ g0' ≠ .zero ∨
      (nfV (Term.copy b k)).ch = some (g0, n+1, .zero) := by
  obtain ⟨kc, ek⟩ := Option.isSome_iff_exists.1 hk
  by_cases k0 : kc = .zero
  · exact ⟨g0, Or.inr (by simp [nfV, copyCh, hb, ek, k0])⟩
  · refine ⟨plus (plus g0 (natC n)) (power kc), Or.inl ⟨by simp [nfV, copyCh, hb, ek, k0], ?_⟩⟩
    have C := (nfV_spec b).2.1 _ _ _ hb
    obtain ⟨p1g, -⟩ := plus_spec g0 (natC n) C.1 (natC_spec n).1
    have kg := ((nfV_spec k).1 kc ek).1
    obtain ⟨pkg, pkv⟩ := power_spec kg
    obtain ⟨p2g, p2v⟩ := plus_spec _ _ p1g pkg
    refine code_ne_zero p2g ?_
    rw [p2v, pkv]
    exact (add_pos_of_nonneg_of_pos zero_le (opow_pos _ omega0_pos)).ne'

/-- **The nested copy heads are in the fragment** (the call that left `InU`). -/
theorem nested_inV :
    InV (root (.unit .nil (.mark .nil (.copy (.copy .nil DeepTermCompare6.k1)
      DeepTermCompare6.k1)) : Items)) = true := by
  apply root_inV
  have k1v : InV DeepTermCompare6.k1 = true := rfl
  have h0 : (nfV (.nil : Body)).ch = some (.zero, 0, .zero) := rfl
  obtain ⟨g1, h1 | h1⟩ := copy_ch h0 k1v
  · obtain ⟨g2, h2 | h2⟩ := copy_ch h1.1 k1v
    · exact chainUnit_inV rfl h2.1 (Or.inl h2.2)
    · exact chainUnit_inV rfl h2 (Or.inr (by simp))
  · obtain ⟨g2, h2 | h2⟩ := copy_ch h1 k1v
    · exact chainUnit_inV rfl h2.1 (Or.inl h2.2)
    · exact chainUnit_inV rfl h2 (Or.inr (by simp))

/-- Iterated heads keep a chain of count `0` with a positive stem. -/
theorem rep_copy_ch {b : Body} {k : Term .kids} {g0 : TC} {n : ℕ}
    (hb : (nfV b).ch = some (g0, n, .zero)) (hk : InV k = true) :
    ∀ N, 0 < N → ∃ g0' n', (nfV (Term.rep (fun x => Term.copy x k) N b)).ch = some (g0', n', .zero) ∧
      (g0' ≠ .zero ∨ n' ≠ 0) := by
  intro N hN
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ N ih =>
    rw [Term.rep_succ]
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · rw [Term.rep_zero]
      obtain ⟨g1, h1 | h1⟩ := copy_ch hb hk
      · exact ⟨g1, 0, h1.1, Or.inl h1.2⟩
      · exact ⟨g0, n+1, h1, Or.inr (by simp)⟩
    · obtain ⟨g1, n1, h1, -⟩ := ih pos
      obtain ⟨g2, h2 | h2⟩ := copy_ch h1 hk
      · exact ⟨g2, 0, h2.1, Or.inl h2.2⟩
      · exact ⟨g1, n1+1, h2, Or.inr (by simp)⟩

/-- **Closure under the leaf limit of a chain head** (`Lim.copyLeaf`). -/
theorem copyLeaf_inV {i : Items} {b : Body} {k : Term .kids} {g0 : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, .zero)) (hk : InV k = true) (m : ℕ) :
    InV (Term.unit i (.mark .nil (Term.rep (fun x => Term.copy x k) (2^m) b))) = true := by
  obtain ⟨g1, n1, h1, h1'⟩ := rep_copy_ch hb hk (2^m) (Nat.two_pow_pos m)
  exact chainUnit_inV hi h1 h1'

/-- **Closure under moves and limits inside the kids of the outer head** (`Move.deep`,
`Lim.deep`): the outer head over a chain of count `0` with kids in the fragment. -/
theorem deep_inV {i : Items} {b : Body} {k : Term .kids} {g0 : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, .zero)) (hk : InV k = true) :
    InV (Term.unit i (.mark .nil (Term.copy b k))) = true := by
  have := copyLeaf_inV (b := b) (k := k) hi hb hk 0
  simpa [Term.rep] using this

/-- **Closure under the move of a bare outer head** (`Move.copy`: `copy b nil ↦ node b i`). -/
theorem moveCopy_inV {i : Items} {b : Body} {g0 v : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, v)) (hγ : g0 ≠ .zero ∨ n ≠ 0) :
    InV (Term.unit i (.mark .nil (Term.node b i))) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  have ea' : (nfV (z := LogicUnity.Lanes.AstraA3.Zone.body.under) i).val = some a := ea
  have hc : (nfV (Term.node b i)).ch = some (g0, n, plus v (power a)) := by
    simp [nfV, hb, ea']
  exact chainUnit_inV hi hc hγ

/-- **Closure under moves and limits inside a count** (`Move.node`, `Lim.node`, `nodeLeaf` on
the right child of a count body). -/
theorem countNode_inV {i : Items} {b : Body} {s : Items} {g0 v : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, v)) (hs : InV s = true) (hγ : g0 ≠ .zero ∨ n ≠ 0) :
    InV (Term.unit i (.mark .nil (Term.node b s))) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hs
  have ea' : (nfV (z := LogicUnity.Lanes.AstraA3.Zone.body.under) s).val = some a := ea
  have hc : (nfV (Term.node b s)).ch = some (g0, n, plus v (power a)) := by
    simp [nfV, hb, ea']
  exact chainUnit_inV hi hc hγ

/-- Repeated markers with one chain body. -/
theorem rep_mark_mc {b : Body} {g0 v : TC} {n : ℕ} (hb : (nfV b).ch = some (g0, n, v)) :
    ∀ N, 0 < N → ∃ A, (nfV (Term.rep (fun j => Term.mark j b) N (.nil : Forest))).mc =
      some (g0, n, A, N, v) := by
  intro N hN
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ N ih =>
    rw [Term.rep_succ]
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · rw [Term.rep_zero]
      exact ⟨power v, by simp [nfV, markMc, isNil, hb]⟩
    · obtain ⟨A, hA⟩ := ih pos
      refine ⟨plus A (power v), ?_⟩
      have nn : isNil (Term.rep (fun j => Term.mark j b) N (.nil : Forest)) = false := by
        obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        rw [Term.rep_succ]; rfl
      simp [nfV, markMc, nn, hA, hb]

/-- **Closure under the leaf limit of a marker** (`Lim.markLeaf` over the empty forest), when the
repeated body has a limit stem or a positive count: the markers form one block. -/
theorem markLeaf_inV {i : Items} {b : Body} {g0 v : TC} {n : ℕ} (hi : InV i = true)
    (hb : (nfV b).ch = some (g0, n, v))
    (hγ : (n = 0 ∧ g0 ≠ .zero) ∨ (n ≠ 0 ∧ v ≠ .zero)) (m : ℕ) :
    InV (Term.unit i (Term.rep (fun j => Term.mark j b) (2^m) (.nil : Forest))) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨A, hA⟩ := rep_mark_mc hb (2^m) (Nat.two_pow_pos m)
  simp only [InV, nfV]
  split_ifs
  · rfl
  · rw [hA, ea]
    rcases hγ with ⟨rfl, g⟩ | ⟨n0, v0⟩
    · simp [chainRead, g]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
      simp [chainRead, v0]

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.chainRead_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.nfV_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.cmpV_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.cmpV_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.inU_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.nested_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.copyLeaf_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.deep_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.moveCopy_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.countNode_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.markLeaf_inV
