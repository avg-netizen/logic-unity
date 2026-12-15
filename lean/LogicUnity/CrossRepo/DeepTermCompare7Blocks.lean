import LogicUnity.CrossRepo.DeepTermCompare7Obstacle
import LogicUnity.CrossRepo.DeepTermCompare7NextK

/-! # Multi-entry forest states for limit stems: the fragment `InW`

A forest of chain markers whose stems are limits `γ₁ > γ₂ > ⋯` (equal neighbours merge)
leaves an operator stepping in the range of the Klammersymbol `[(γ₁,α₁), …, (γₖ,αₖ)]`
(`WInv.next`, from `it_lit_lim_all` and `lit_over_next`). A unit over it reads `nextK`.

`InW ⊇ InV` (`inV_inW`): `nfW_spec`, `cmpW_spec`, **`cmpW_rank`**; the two-stem witness of
`DeepTermCompare7Obstacle` is inside (**`two_inW`**).

**The next obstacle (`succ_is_call`, `succ_not_inW`, `succ_val`, PROVED):** two markers of a
*successor* stem. `u₀ = unit nil (mark nil (node C nil))`, `C = copy (copy nil k₁) nil` (stem
`lit (ω+1)`), is in `InV`; its leaf limit `u₁ = unit nil (mark (mark nil C) C)` is outside
`InW`, and its value is the first value of `Sec ω (Sec (ω+1) F 1) ω`, i.e. of the two-entry
Klammersymbol `[(ω+1, 1), (ω, ω)]`. The proof needs the base change `sec_deriv`: the inner
marker is calibrated over `D (ω+1) F`, whose fixed-point enumeration is `Sec (ω+1) F 1`
(`fix_D_iff`). So the forest state must carry calibrated bases up to `deriv` (the transfinite
`VeblenLinkBlocks.Base`/`block`/`unitB`). -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order
open LogicUnity.TrackA (Delta)
open LogicUnity.TrackA.Raw (HasRankRaw)
open LogicUnity.Lanes.AstraA (action calibrates Calibrates)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one iter_add)
open LogicUnity.Lanes.AstraA5 (NextRange)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (root TermCall lim_call)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC InU secCode secCode_spec svoC svoC_spec om_val)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_zero lit_raises lit_E lit_mono lit_lt_succ
  deepStem_lit deepStem_congr iter_congr)
open LogicUnity.CrossRepo.DepthHierarchy (D E good_depth)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll V Entry Dec W sec_normal sec_pos)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (Code F F_normal F_pos good_zero power power_spec
  plus plus_spec one one_spec less less_spec eq_spec eval_zero)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval
local notation "tev2" => LogicUnity.CrossRepo.TransfiniteVeblenCode.ev

/-! ## 1. Appending an entry -/

theorem W_eq_V : ∀ (L : List Entry) (f : O → O), W f L = V f L
  | [], _ => rfl
  | _ :: L, _ => W_eq_V L _

theorem AK_append (K : List (TC × TC)) (e : TC × TC) :
    AK (K ++ [e]) = Sec (tev e.1) (AK K) (tev e.2) := by
  unfold AK
  rw [List.map_append, TransfiniteVeblenCodeSem.V_append, W_eq_V, List.map_singleton,
    TransfiniteVeblenCodeSem.V_cons, TransfiniteVeblenCodeSem.V_nil]
  rfl

theorem AK_nil : AK [] = F := rfl

theorem AK_pos (K : List (TC × TC)) : 0 < AK K 0 := TransfiniteVeblenCodeSem.V_pos F_normal F_pos _ _

theorem AK_eps {K : List (TC × TC)} (hK : KOK K) (z : O) (hz : AK K z = z) : ω ^ z = z := by
  have := AK_fix hK z
  rw [hz] at this
  exact this

/-! ## 2. Forest states -/

/-- Earlier blocks `K₀`, a last block of limit stem `γ` and count `α`. -/
def WInv (K0 : List (TC × TC)) (γ α : TC) (op : O → O) : Prop :=
  γ.Good ∧ α.Good ∧ α ≠ .zero ∧ IsSuccLimit (tev γ) ∧ KOK (K0 ++ [(γ, α)]) ∧
    ∃ op0, op = it (lit (tev γ)) (tev α) op0 ∧
      ((K0 = [] ∧ op0 = action 0) ∨ (KOK K0 ∧ NextRange (AK K0) op0))

theorem WInv.next {K0 : List (TC × TC)} {γ α : TC} {op : O → O} (H : WInv K0 γ α op) :
    NextRange (AK (K0 ++ [(γ, α)])) op := by
  obtain ⟨-, αg, α0, lγ, -, op0, rfl, h⟩ := H
  rw [AK_append]
  have αp : tev α ≠ 0 := val_ne_zero αg α0
  rcases h with ⟨rfl, rfl⟩ | ⟨hK, hg⟩
  · exact it_lit_lim_all lγ (calibrates 0) αp
  · exact lit_over_next (AK_normal K0) (AK_pos K0) (AK_eps hK) hg lγ αp

theorem WInv.exp {K0 : List (TC × TC)} {γ α : TC} {op : O → O} (H : WInv K0 γ α op) : Exp op :=
  fun s => (H.next s).1.1

theorem dec_append {K : List Entry} {e : Entry} (hK : Dec K) (he : ∀ d ∈ K, e.1 < d.1) :
    Dec (K ++ [e]) := by
  unfold Dec at *
  rw [List.pairwise_append]
  exact ⟨hK, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton.1 hb]; exact he a ha⟩

theorem kok_single {γ α : TC} (hγ : γ.Good) (hα : α.Good) (α0 : α ≠ .zero) : KOK [(γ, α)] :=
  ⟨fun e he => by rw [List.mem_singleton.1 he]; exact ⟨hγ, hα⟩, List.cons_ne_nil _ _,
    fun e he => by rw [List.mem_singleton.1 he]; exact α0, List.pairwise_singleton _ _⟩

/-- Changing the coefficient of the last entry. -/
theorem kok_last {K0 : List (TC × TC)} {γ α α' : TC} (h : KOK (K0 ++ [(γ, α)])) (hα : α'.Good)
    (α0 : α' ≠ .zero) : KOK (K0 ++ [(γ, α')]) := by
  obtain ⟨g, -, nz, dec⟩ := h
  refine ⟨fun e he => ?_, by simp, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact g e (List.mem_append_left _ he)
    · rw [List.mem_singleton.1 he]; exact ⟨(g (γ, α) (by simp)).1, hα⟩
  · rcases List.mem_append.1 he with he | he
    · exact nz e (List.mem_append_left _ he)
    · rw [List.mem_singleton.1 he]; exact α0
  · rw [List.map_append] at dec ⊢
    unfold Dec at dec ⊢
    rw [List.pairwise_append] at dec ⊢
    exact ⟨dec.1, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.map_singleton, List.mem_singleton] at hb
      subst hb
      exact dec.2.2 a ha (tev2 (γ, α)) (by simp)⟩

/-- Appending an entry with a smaller position. -/
theorem kok_push {K : List (TC × TC)} {γ γ' α' : TC} (h : KOK (K ++ [(γ, α')]))
    (hγ' : γ'.Good) {β : TC} (hβ : β.Good) (β0 : β ≠ .zero) (lt : tev γ' < tev γ) :
    KOK ((K ++ [(γ, α')]) ++ [(γ', β)]) := by
  obtain ⟨g, -, nz, dec⟩ := h
  refine ⟨fun e he => ?_, by simp, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact g e he
    · rw [List.mem_singleton.1 he]; exact ⟨hγ', hβ⟩
  · rcases List.mem_append.1 he with he | he
    · exact nz e he
    · rw [List.mem_singleton.1 he]; exact β0
  · have dd := dec
    rw [List.map_append, List.map_singleton] at dd
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    refine dec_append dd fun d hd => ?_
    have dd' := dd
    unfold Dec at dd'
    rw [List.pairwise_append] at dd'
    rcases List.mem_append.1 hd with hd | hd
    · exact lt.trans (dd'.2.2 d hd _ (List.mem_singleton_self _))
    · rw [List.mem_singleton.1 hd]; exact lt

/-- The forest state of a forest of limit-stem chain markers. -/
def wst : Term z → Option (List (TC × TC) × TC × TC)
  | .mark l b =>
    match (nfV b).ch with
    | some (g0, 0, v) =>
      if g0 = .zero then none
      else if isNil l then some ([], g0, power v)
      else (match wst l with
        | some (K0, γ, α) =>
          if g0 = γ then some (K0, γ, plus α (power v))
          else if less g0 γ then some (K0 ++ [(γ, α)], g0, power v) else none
        | none => none)
    | _ => none
  | _ => none

theorem wst_spec : ∀ {z} (t : Term z) {K0 : List (TC × TC)} {γ α : TC},
    wst t = some (K0, γ, α) → WInv K0 γ α t.eval.op := by
  intro z t
  induction t with
  | mark l b hl _ =>
    intro K0 γ α h
    have op : (Term.mark l b).eval.op = it b.eval.stem (ω ^ b.eval.val) l.eval.op := rfl
    simp only [wst] at h
    split at h
    next g0 v ec =>
      obtain ⟨g0g, vg, glim, bv, bs⟩ := (nfV_spec b).2.1 _ _ _ ec
      have st : ∀ g, Exp g → b.eval.stem g = lit (tev g0) g := by
        intro g hg; rw [bs g hg, Nat.cast_zero, add_zero]
      split_ifs at h with h0 hn
      · -- the first marker
        cases l with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have lγ : IsSuccLimit (tev g0) := glim.resolve_left (val_ne_zero g0g h0)
          obtain ⟨pg, pv⟩ := power_spec vg
          refine ⟨g0g, pg, power_ne_zero _, lγ, kok_single g0g pg (power_ne_zero _),
            action 0, ?_, Or.inl ⟨rfl, rfl⟩⟩
          rw [op, pv, ← bv]
          exact iter_congr (lit_raises _) st (calibrates 0).expansive _
        | _ => simp [isNil] at hn
      · split at h
        next K0' γ' α' ew =>
          have H := hl ew
          obtain ⟨γg, αg, α0, lγ, kok, op0, eop, h0'⟩ := H
          obtain ⟨pg, pv⟩ := power_spec vg
          split_ifs at h with he hlt
          · -- the same stem: merge
            subst he
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨sg, sv⟩ := plus_spec α' (power v) αg pg
            have s0 : plus α' (power v) ≠ .zero := code_ne_zero sg (by
              rw [sv]; exact (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.2 (val_ne_zero αg α0))
                zero_le).ne')
            refine ⟨γg, sg, s0, lγ, kok_last kok sg s0, op0, ?_, h0'⟩
            have ex0 : Exp op0 := by
              rcases h0' with ⟨-, rfl⟩ | ⟨-, hg⟩
              · exact (calibrates 0).expansive
              · exact fun s => (hg s).1.1
            rw [op, iter_congr (lit_raises _) st (WInv.exp ⟨γg, αg, α0, lγ, kok, op0, eop, h0'⟩),
              eop, iter_add (lit_raises _) ex0, sv, pv, bv]
          · -- a smaller stem: a new block
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have H' : WInv K0' γ' α' l.eval.op := ⟨γg, αg, α0, lγ, kok, op0, eop, h0'⟩
            have lt : tev g0 < tev γ' := (less_spec g0g γg).1 hlt
            have lγ0 : IsSuccLimit (tev g0) := glim.resolve_left (val_ne_zero g0g h0)
            refine ⟨g0g, pg, power_ne_zero _, lγ0, kok_push kok g0g pg (power_ne_zero _) lt,
              l.eval.op, ?_, Or.inr ⟨kok, H'.next⟩⟩
            rw [op, pv, ← bv]
            exact iter_congr (lit_raises _) st H'.exp _
        next => simp at h
    next => simp at h
  | _ => intro K0 γ α h; simp [wst] at h

/-! ## 3. The fragment -/

def nfW : Term z → Option TC
  | .nil => some .zero
  | .node i k =>
    match nfW i, nfW k with
    | some a, some b => some (plus a (power b))
    | _, _ => none
  | .unit i l =>
    if InV (Term.unit i l) then some (nfVc (Term.unit i l)) else
      match wst l, nfW i with
      | some (K0, γ, α), some a => some (nextK (K0 ++ [(γ, α)]) a)
      | _, _ => none
  | .om i => (nfW i).map fun a => secCode (power (power a))
  | .mark l b => if InV (Term.mark l b) then some (nfVc (Term.mark l b)) else none
  | .copy b k => if InV (Term.copy b k) then some (nfVc (Term.copy b k)) else none
  | .omega => some svoC
  | .kf => none

/-- **Value theorem** for `InW`. -/
theorem nfW_spec : ∀ {z} (t : Term z) {c : TC}, nfW t = some c → c.Good ∧ tev c = t.eval.val := by
  intro z t
  induction t with
  | nil => intro c h; simp only [nfW, Option.some.injEq] at h; subst h; exact ⟨good_zero, eval_zero⟩
  | node i k hi hk =>
    intro c h
    simp only [nfW] at h
    split at h
    next a b ea eb =>
      cases h
      obtain ⟨ga, va⟩ := hi ea
      obtain ⟨gb, vb⟩ := hk eb
      obtain ⟨pg, pv⟩ := power_spec gb
      obtain ⟨g, e⟩ := plus_spec a (power b) ga pg
      refine ⟨g, ?_⟩
      change _ = i.eval.val + ω ^ k.eval.val
      rw [e, pv, va, vb]
    next => simp at h
  | unit i l hi _ =>
    intro c h
    simp only [nfW] at h
    split_ifs at h with hv
    · cases h; exact nfVc_spec hv
    · split at h
      next K0 γ α a ew ea =>
        cases h
        have H := wst_spec l ew
        obtain ⟨ga, va⟩ := hi ea
        obtain ⟨ng, nl⟩ := nextK_spec H.2.2.2.2.1 ga
        refine ⟨ng, nl.unique ?_⟩
        rw [va]
        exact H.next _
      next => simp at h
  | mark l b _ _ =>
    intro c h; simp only [nfW] at h
    split_ifs at h with hv
    cases h; exact nfVc_spec hv
  | copy b k _ _ =>
    intro c h; simp only [nfW] at h
    split_ifs at h with hv
    cases h; exact nfVc_spec hv
  | omega => intro c h; simp only [nfW, Option.some.injEq] at h; subst h; exact svoC_spec
  | om i hi =>
    intro c h
    simp only [nfW, Option.map_eq_some_iff] at h
    obtain ⟨a, ea, rfl⟩ := h
    obtain ⟨ga, va⟩ := hi ea
    obtain ⟨g1, e1⟩ := power_spec ga
    obtain ⟨g2, e2⟩ := power_spec g1
    obtain ⟨g, e⟩ := secCode_spec g2
    refine ⟨g, ?_⟩
    have lt : i.eval.val < LogicUnity.CrossRepo.longMinimum 1 :=
      va ▸ TransfiniteVeblenCodeBridge.eval_lt_L1 a ga
    rw [e, e2, e1, va, om_val i lt]
  | kf => intro c h; simp [nfW] at h

def InW (t : Term z) : Bool := (nfW t).isSome

def nfWc (t : Term z) : TC := (nfW t).getD .zero

theorem nfWc_spec {t : Term z} (h : InW t = true) : (nfWc t).Good ∧ tev (nfWc t) = t.eval.val := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfWc, hc, Option.getD_some]
  exact nfW_spec t hc

def cmpW (t u : Term z) : Ordering :=
  LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nfWc t) (nfWc u)

theorem cmpW_spec {t u : Term z} (ht : InW t = true) (hu : InW u = true) :
    cmpW t u = compare t.eval.val u.eval.val := by
  unfold cmpW
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nfWc_spec ht).1 (nfWc_spec hu).1,
    (nfWc_spec ht).2, (nfWc_spec hu).2]

/-- **`cmpW` decides how the exact ranks of the literal patterns of fragment roots compare.** -/
theorem cmpW_rank {t u : Roots} (ht : InW t = true) (hu : InW u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmpW t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmpW_spec ht hu

theorem nodeW {i : Term z} {k : Term z.under} (hi : InW i = true) (hk : InW k = true) :
    InW (Term.node i k) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hk
  simp [InW, nfW, ea, eb]

/-- The fragment extends `InV`. -/
theorem inV_inW : ∀ {z} (t : Term z), InV t = true → InW t = true := by
  intro z t
  induction t with
  | nil => intro _; rfl
  | node i k hi hk =>
    intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    simp only [nfV] at hc
    split at hc
    next a b ea eb => exact nodeW (hi (by simp [InV, ea])) (hk (by simp [InV, eb]))
    next => simp at hc
  | unit i l _ _ => intro h; simp [InW, nfW, h]
  | mark l b _ _ => intro h; simp [InW, nfW, h]
  | copy b k _ _ => intro h; simp [InW, nfW, h]
  | omega => intro _; rfl
  | om i hi =>
    intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    simp only [nfV, Option.map_eq_some_iff] at hc
    obtain ⟨a, ea, -⟩ := hc
    obtain ⟨a', ea'⟩ := Option.isSome_iff_exists.1 (hi (by simp [InV, ea]))
    simp [InW, nfW, ea']
  | kf => intro h; simp [InV, nfV] at h

/-! ## 4. The two-stem witness is inside -/

theorem lit_inj {a b : O} (h : lit a (action 0) 0 = lit b (action 0) 0) : a = b := by
  have ex := (calibrates 0).expansive
  have strict : ∀ {a b : O}, a < b → lit a (action 0) 0 < lit b (action 0) 0 := fun {a b} ab =>
    (lit_lt_succ a ex 0).trans_le (lit_mono ex 0 b (Order.add_one_le_of_lt ab))
  rcases lt_trichotomy a b with ab | rfl | ba
  · exact absurd h (strict ab).ne
  · rfl
  · exact absurd h (strict ba).ne'

/-- The code of a chain is determined by its stem. -/
theorem chain_val {b : Body} {g0 : TC} {n : ℕ} {v : TC} (h : (nfV b).ch = some (g0, n, v)) {γ : O}
    (hs : ∀ g, Exp g → b.eval.stem g = lit γ g) : tev g0 + n = γ := by
  have C := (nfV_spec b).2.1 _ _ _ h
  have e := C.2.2.2.2 (action 0) (calibrates 0).expansive
  rw [hs _ (calibrates 0).expansive] at e
  exact (lit_inj (congrFun e 0)).symm

theorem K₂_ch : ∃ g2, (nfV (Term.copy .nil K₂ : Body)).ch = some (g2, 0, .zero) ∧ tev g2 = ω ^ (2 : O) := by
  obtain ⟨g2, h2 | h2⟩ := copy_ch (b := .nil) (k := K₂) rfl rfl
  · refine ⟨g2, h2.1, ?_⟩
    have := chain_val h2.1 K₂_stem
    rwa [Nat.cast_zero, add_zero] at this
  · exfalso
    have := chain_val h2 K₂_stem
    rw [eval_zero, zero_add, Nat.cast_one] at this
    have : (ω : O) ^ (2 : O) ≤ 1 := this.symm.le
    exact absurd this (not_le.2 (one_lt_omega0.trans_le (by
      simpa using (opow_le_opow_iff_right one_lt_omega0).2 (one_le_two : (1 : O) ≤ 2))))

theorem B₁_val : ∃ g0, (nfV B₁).ch = some (g0, 0, .zero) ∧ g0 ≠ .zero ∧ tev g0 = ω ^ ω := by
  obtain ⟨g0, h, ne⟩ := B₁_ch
  refine ⟨g0, h, ne, ?_⟩
  have := chain_val h B₁_stem
  rwa [Nat.cast_zero, add_zero] at this

theorem wst_first {b : Body} {g v : TC} (h : (nfV b).ch = some (g, 0, v)) (g0 : g ≠ .zero) :
    wst (Term.mark .nil b) = some ([], g, power v) := by
  simp [wst, h, g0, isNil]

theorem wst_push {l : Forest} {b : Body} {g v : TC} {K0 : List (TC × TC)} {γ α : TC}
    (h : (nfV b).ch = some (g, 0, v)) (g0 : g ≠ .zero) (hl : isNil l = false)
    (hw : wst l = some (K0, γ, α)) (ne : g ≠ γ) (lt : less g γ = true) :
    wst (Term.mark l b) = some (K0 ++ [(γ, α)], g, power v) := by
  simp [wst, h, g0, hl, hw, ne, lt]

/-- **The two-stem forest of `t₂` has a state.** -/
theorem t₂_wst : ∃ K0 γ α, wst (Term.mark (Term.mark .nil B₁) (Term.copy .nil K₂) : Forest) =
    some (K0, γ, α) := by
  obtain ⟨g0, h0, n0, v0⟩ := B₁_val
  obtain ⟨g2, h2, v2⟩ := K₂_ch
  have g0g := ((nfV_spec B₁).2.1 _ _ _ h0).1
  have g2g := ((nfV_spec (Term.copy .nil K₂ : Body)).2.1 _ _ _ h2).1
  have n2 : g2 ≠ .zero := code_ne_zero g2g (by rw [v2]; exact (opow_pos _ omega0_pos).ne')
  have lt : tev g2 < tev g0 := by
    rw [v2, v0]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (Ordinal.lt_omega0.2 ⟨2, rfl⟩)
  have ne : g2 ≠ g0 := fun e => (lt_irrefl _) (e ▸ lt)
  have ls : less g2 g0 = true := (less_spec g2g g0g).2 lt
  have w1 : wst (Term.mark .nil B₁ : Forest) = some ([], g0, power .zero) := wst_first h0 n0
  exact ⟨_, _, _, wst_push h2 n2 rfl w1 ne ls⟩

theorem t₂_inW : InW t₂ = true := by
  obtain ⟨K0, γ, α, hw⟩ := t₂_wst
  have hv : InV (Term.unit .nil (Term.mark (Term.mark .nil B₁) (Term.copy .nil K₂))) = false := by
    have := unit_val_none (i := .nil) (by decide) t₂_mc
    simp [InV, this]
  show (nfW (Term.unit .nil (Term.mark (Term.mark .nil B₁) (Term.copy .nil K₂)))).isSome = true
  simp only [nfW]
  rw [if_neg (by simp [hv]), hw]
  rfl

/-- **The call that left `InV` is inside `InW`.** -/
theorem two_inW : InW (root t₂) = true := nodeW rfl (nodeW rfl t₂_inW)

/-! ## 5. The next obstacle: two markers of a successor stem -/

/-- A chain of stem `lit (ω+1)`. -/
def C₁ : Body := .copy (.copy .nil DeepTermCompare6.k1) .nil

def u₀ : Items := .unit .nil (.mark .nil (.node C₁ .nil))

def u₁ : Items := .unit .nil (.mark (.mark .nil C₁) C₁)

theorem k1_val : DeepTermCompare6.k1.eval.val = 1 := by
  change (0 : O) + ω ^ (0 : O) = 1; simp

theorem C₁_stem : ∀ g, Exp g → C₁.eval.stem g = lit (ω + 1) g := by
  intro g hg
  have inner : ∀ g, Exp g → (Term.copy .nil DeepTermCompare6.k1 : Body).eval.stem g = lit ω g := by
    intro g hg
    change LogicUnity.CrossRepo.DeepStem.deepStem DeepTermCompare6.k1.eval.val Delta 0 g = _
    rw [← lit_zero, deepStem_lit _ _ hg, k1_val, zero_add, opow_one]
  change LogicUnity.CrossRepo.DeepStem.deepStem (Term.nil : Term .kids).eval.val
    (Term.copy .nil DeepTermCompare6.k1 : Body).eval.stem 0 g = _
  rw [deepStem_congr _ (Term.expansive _).2 (lit_raises ω) inner 0 hg, deepStem_lit _ _ hg]
  change lit (ω + ω ^ (0 : O)) g = _
  rw [opow_zero]

theorem copy_nil_ch {b : Body} {g : TC} {n : ℕ} (h : (nfV b).ch = some (g, n, .zero)) :
    (nfV (Term.copy b .nil)).ch = some (g, n+1, .zero) := by
  simp [nfV, copyCh, h]

theorem C₁_ch : ∃ g, (nfV C₁).ch = some (g, 1, .zero) := by
  obtain ⟨g1, h1 | h1⟩ := copy_ch (b := .nil) (k := DeepTermCompare6.k1) rfl rfl
  · exact ⟨g1, copy_nil_ch h1.1⟩
  · exfalso
    have := chain_val h1 (fun g hg => by
      change LogicUnity.CrossRepo.DeepStem.deepStem DeepTermCompare6.k1.eval.val Delta 0 g = _
      rw [← lit_zero, deepStem_lit _ _ hg, k1_val, zero_add, opow_one])
    rw [eval_zero, zero_add, Nat.cast_one] at this
    exact absurd this (ne_of_lt one_lt_omega0)

theorem u₀_inV : InV u₀ = true := by
  obtain ⟨g, h⟩ := C₁_ch
  exact countNode_inV (i := .nil) (s := .nil) rfl h rfl (Or.inr (by simp))

/-- `root u₀` calls `root u₁` (the leaf limit of the marker). -/
theorem succ_is_call : TermCall (root u₀) (root u₁) :=
  lim_call (f := fun m => root (.unit .nil (Term.rep (fun j => .mark j C₁) (2^m) .nil)))
    (.node (.node (.unit (.markLeaf .nil C₁)))) 0

theorem unit_val_chain {i : Items} {l : Forest} {g0 A lv a : TC} {n cnt : ℕ}
    (hu : InU (Term.unit i l) = false) (hm : (nfV l).mc = some (g0, n, A, cnt, lv))
    (hi : (nfV i).val = some a) : (nfV (Term.unit i l)).val = chainRead g0 n A cnt lv a := by
  simp [nfV, hu, hm, hi]

theorem nfW_node_none {i : Term z} {k : Term z.under} (h : nfW k = none) :
    nfW (Term.node i k) = none := by
  simp only [nfW]
  rw [h]
  cases nfW i <;> rfl

theorem u₁_not_inW : InW u₁ = false := by
  obtain ⟨g, h⟩ := C₁_ch
  have hu : InU (Term.unit .nil (Term.mark (Term.mark .nil C₁) C₁)) = false := by decide
  have mc : (nfV (Term.mark (Term.mark .nil C₁) C₁ : Forest)).mc = some (g, 1,
      plus (power .zero) (power .zero), 2, .zero) := by
    simp [nfV, markMc, isNil, h]
  have hv : (nfV (Term.unit .nil (Term.mark (Term.mark .nil C₁) C₁))).val = none := by
    rw [unit_val_chain hu mc rfl]; simp [chainRead]
  have hw : wst (Term.mark (Term.mark .nil C₁) C₁ : Forest) = none := by simp [wst, h]
  show (nfW (Term.unit .nil (Term.mark (Term.mark .nil C₁) C₁))).isSome = false
  simp only [nfW]
  rw [if_neg (by simp [InV, hv]), hw]
  rfl

theorem succ_not_inW : InW (root u₁) = false := by
  have h : nfW u₁ = none := by simpa [InW] using u₁_not_inW
  simp only [InW, root]
  rw [nfW_node_none (nfW_node_none h)]
  rfl

/-- **The value of `u₁`:** the first value of `Sec ω (Sec (ω+1) F 1) ω`, the two-entry
Klammersymbol `[(ω+1, 1), (ω, ω)]`. Base change (`sec_deriv`) is what identifies it. -/
theorem succ_val :
    IsLeast {z : O | 0 < z ∧ z ∈ Set.range (Sec ω (Sec (ω+1) F 1) ω)} u₁.eval.val := by
  have c := calibrates 0
  have ex := c.expansive
  have nl : ¬ IsSuccLimit (ω + 1 : O) := LogicUnity.Lanes.AstraA5.not_limit_succ ω
  have one : (1 : O) + (ω + 1) = ω + 1 := one_add_of_omega0_le le_self_add
  -- the inner marker is `E (ω+1)`, calibrated over `D (ω+1) F`
  have Lc : ∀ {f g : O → O}, Calibrates f g → lit (ω+1) g = E (ω+1) g := by
    intro f g cg
    have := (lit_E (ω+1) cg).1 nl
    rwa [one] at this
  have c' : Calibrates (D (ω+1) F) (lit (ω+1) (action 0)) := by
    rw [Lc c]; exact (good_depth (ω+1)).cal c
  have i1 : it C₁.eval.stem 1 (action 0) = lit (ω+1) (action 0) := by
    rw [iter_one, C₁_stem _ ex]
  have i2 : it C₁.eval.stem 1 (lit (ω+1) (action 0)) = lit (ω+1) (lit (ω+1) (action 0)) := by
    rw [iter_one, C₁_stem _ c'.expansive]
  have v : u₁.eval.val = E (ω+1) (lit (ω+1) (action 0)) 0 := by
    change it C₁.eval.stem (ω ^ (0 : O)) (it C₁.eval.stem (ω ^ (0 : O)) (action 0)) 0 = _
    rw [opow_zero, i1, i2, Lc c']
  have H := E_succ_val ω c' 0
  rw [one_add_of_omega0_le le_rfl, opow_zero, opow_one] at H
  -- base change: `deriv (D (ω+1) F) = Sec (ω+1) F 1`
  have dn := c'.normal
  have ed : deriv (D (ω+1) F) = Sec (ω+1) F 1 := by
    apply eq_of_range (isNormal_deriv _) (sec_normal _ F_normal F_pos 1)
    intro w
    rw [mem_range_deriv dn, show D (ω+1) F w = w ↔ FixAll (1 + (ω+1)) F w from fix_D_iff nl c w,
      one, fixAll_iff_range F_normal F_pos]
  have sd := sec_deriv ω one_lt_omega0.le dn c'.positive ω omega0_ne_zero
  rw [ed] at sd
  rw [v, sd]
  exact H

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.wst_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.nfW_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.cmpW_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.cmpW_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.inV_inW
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.two_inW
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.u₀_inV
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.succ_is_call
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.succ_not_inW
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.succ_val
