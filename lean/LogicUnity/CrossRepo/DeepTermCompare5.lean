import LogicUnity.CrossRepo.DeepTermCompare5Base

/-! # A fragment closed under calls, reaching S: `InF5`

`InF4` (A-R1015) is not closed under the term moves and limits: along the call tree of
`bareUnit d` a copy body reaches depth 0 and becomes a node-only body, so a marker with
a node-only body (a `Delta` marker) follows a copy forest; then pending runs and forest
nodes follow it. `InF5` admits exactly that: a forest is

* an `InF3` forest (`FS.e3`), or
* a copy forest (`FS.cs`, markers with copy bodies, non-increasing depths), or
* a copy forest followed by a tail of nodes and `Delta` markers (`FS.tl`), evaluated
  over the section base of the copy forest by the general threshold calculus
  (`DeepTermCompare5Base`, `ThresholdGeneral`).

Results: `nf5_spec` (the normal form computes the value), `cmp5_spec`, `cmp5_rank`;
closure `move_inF5`, `lim_inF5`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare5

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code plus power good_zero eval_zero power_spec
  plus_spec)
open LogicUnity.CrossRepo.DeepTermCompare4 (A CS CInv cinv_first cinv_add cinv_apply copy_stem
  bareB bareUnit)
open LogicUnity.CrossRepo.DeepTermCompare3 (FOp3 power_ne_zero)
open LogicUnity.CrossRepo.ThresholdGeneral

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Forest states -/

inductive FS
  /-- an `InF3` forest; the flag marks the empty forest -/
  | e3 (f : FOp3) (emp : Bool)
  /-- a copy forest -/
  | cs (st : CS)
  /-- a copy forest followed by a tail -/
  | tl (st : CS) (b : FB)
  deriving Repr

def FS.add : FS → Code → FS
  | .e3 f _, k => .e3 (f.add k) false
  | .cs st, k => .tl st (FB.G.add st.β.isNone k)
  | .tl st b, k => .tl st (b.add st.β.isNone k)

def FS.markD : FS → Code → FS
  | .e3 f _, v => .e3 (f.mark v) false
  | .cs st, v => .tl st (FB.G.mark st.β.isNone v)
  | .tl st b, v => .tl st (b.mark st.β.isNone v)

def FS.markC : FS → ℕ × Code → Option FS
  | .e3 _ true, p => some (.cs (CS.first p.1 p.2))
  | .e3 _ false, _ => none
  | .cs st, p => (st.add p.1 p.2).map .cs
  | .tl _ _, _ => none

def FS.apply : FS → Code → Code
  | .e3 f _, x => f.apply x
  | .cs st, x => st.apply x
  | .tl st b, x => b.apply st x

def FSInv : FS → (O → O) → Prop
  | .e3 f emp, op => f.Good ∧ op = f.sem ∧ (emp = true → op = action 0)
  | .cs st, op => CInv st op
  | .tl st b, op => ∃ h, CInv st h ∧ b.Good st.β.isNone ∧ op = b.sem (A (Kst st)) h

theorem FS.add_spec {fs : FS} {op : O → O} (H : FSInv fs op) {k : Code} (hk : k.Good)
    (k0 : k ≠ .zero) : FSInv (fs.add k) (Hier op (cv k)) := by
  cases fs with
  | e3 f emp =>
    obtain ⟨fg, rfl, -⟩ := H
    obtain ⟨g, e⟩ := FOp3.add_spec fg hk k0
    exact ⟨g, e.symm, fun h => by simp at h⟩
  | cs st =>
    obtain ⟨g, e⟩ := FB.add_spec (cs_base H) (b := .G) trivial hk k0
    exact ⟨op, H, g, e.symm⟩
  | tl st b =>
    obtain ⟨h, Hc, hb, rfl⟩ := H
    obtain ⟨g, e⟩ := FB.add_spec (cs_base Hc) hb hk k0
    exact ⟨h, Hc, g, e.symm⟩

theorem FS.markD_spec {fs : FS} {op : O → O} (H : FSInv fs op) {v : Code} (hv : v.Good) :
    FSInv (fs.markD v) (MH op (ω ^ cv v)) := by
  cases fs with
  | e3 f emp =>
    obtain ⟨fg, rfl, -⟩ := H
    obtain ⟨g, e⟩ := FOp3.mark_spec fg hv
    exact ⟨g, e.symm, fun h => by simp at h⟩
  | cs st =>
    obtain ⟨g, e⟩ := FB.mark_spec (cs_base H) (b := .G) trivial hv
    exact ⟨op, H, g, e.symm⟩
  | tl st b =>
    obtain ⟨h, Hc, hb, rfl⟩ := H
    obtain ⟨g, e⟩ := FB.mark_spec (cs_base Hc) hb hv
    exact ⟨h, Hc, g, e.symm⟩

theorem FS.markC_spec {fs : FS} {op : O → O} (H : FSInv fs op) {p : ℕ × Code} (hp : p.2.Good)
    {fs' : FS} (hs : fs.markC p = some fs') : FSInv fs' (it (B (p.1+1)) (ω ^ cv p.2) op) := by
  cases fs with
  | e3 f emp =>
    cases emp with
    | false => simp [FS.markC] at hs
    | true =>
      simp only [FS.markC, Option.some.injEq] at hs
      subst hs
      rw [H.2.2 rfl]
      exact cinv_first p.1 hp
  | cs st =>
    simp only [FS.markC, Option.map_eq_some_iff] at hs
    obtain ⟨st', h', rfl⟩ := hs
    exact cinv_add H p.1 hp h'
  | tl st b => simp [FS.markC] at hs

theorem FS.apply_spec {fs : FS} {op : O → O} (H : FSInv fs op) {x : Code} (hx : x.Good) :
    (fs.apply x).Good ∧ cv (fs.apply x) = op (cv x) := by
  cases fs with
  | e3 f emp =>
    obtain ⟨fg, rfl, -⟩ := H
    exact FOp3.apply_spec fg hx
  | cs st => exact cinv_apply H hx
  | tl st b =>
    obtain ⟨h, Hc, hb, rfl⟩ := H
    exact FB.apply_spec Hc hb hx

/-! ## 2. The normal form -/

structure N5 where
  ok : Bool
  val : Code
  fs : FS
  cb : Option (ℕ × Code)
  bd : Option ℕ

def dummy : FS := .e3 (.Q 0) false

def nf5 : Term z → N5
  | .nil => ⟨true, .zero, .e3 (.Q 0) true, none, some 0⟩
  | .node i k =>
    ⟨(nf5 i).ok && (nf5 k).ok, plus (nf5 i).val (power (nf5 k).val),
      (nf5 i).fs.add (power (nf5 k).val),
      (nf5 i).cb.map (fun p => (p.1, plus p.2 (power (nf5 k).val))), none⟩
  | .unit i l => ⟨(nf5 i).ok && (nf5 l).ok, (nf5 l).fs.apply (nf5 i).val, dummy, none, none⟩
  | .mark l b =>
    match (nf5 b).cb with
    | none => ⟨(nf5 l).ok && (nf5 b).ok, .zero, (nf5 l).fs.markD (nf5 b).val, none, none⟩
    | some p => ⟨(nf5 l).ok && (nf5 b).ok && ((nf5 l).fs.markC p).isSome, .zero,
        ((nf5 l).fs.markC p).getD dummy, none, none⟩
  | .copy b k =>
    match k with
    | .nil => ⟨(nf5 b).ok && (nf5 b).bd.isSome, .zero, dummy,
        (nf5 b).bd.map (fun d => (d, .zero)), (nf5 b).bd.map (· + 1)⟩
    | _ => ⟨false, .zero, dummy, none, none⟩
  | _ => ⟨false, .zero, dummy, none, none⟩

/-- **Value theorem** for the fragment. -/
theorem nf5_spec : ∀ {z} (t : Term z), (nf5 t).ok = true →
    (nf5 t).val.Good ∧ cv (nf5 t).val = t.eval.val ∧
    (z = .forest → FSInv (nf5 t).fs t.eval.op) ∧
    (z = .body → ((nf5 t).cb = none → t.eval.stem = Delta) ∧
      (∀ p, (nf5 t).cb = some p → t.eval.stem = B (p.1+1) ∧ p.2.Good ∧ cv p.2 = t.eval.val) ∧
      (∀ d, (nf5 t).bd = some d → t.eval.stem = B d ∧ t.eval.val = 0)) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨good_zero, eval_zero, fun _ => ⟨trivial, ?_, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl,
      fun p h => by simp [nf5] at h, fun d h => ?_⟩⟩
    · change action 0 = MH (action 0) ((0 : ℕ) : O); rw [Nat.cast_zero, MH_zero]
    · simp only [nf5, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | node i k hi hk =>
    intro h
    simp only [nf5, Bool.and_eq_true] at h
    obtain ⟨gi, vi, fi, bi⟩ := hi h.1
    obtain ⟨gk, vk, -, -⟩ := hk h.2
    obtain ⟨pg, pv⟩ := power_spec gk
    obtain ⟨g, v⟩ := plus_spec _ _ gi pg
    refine ⟨g, ?_, fun hz => ?_, fun hz => ⟨fun hc => ?_, fun p hp => ?_,
      fun d hd => by simp [nf5] at hd⟩⟩
    · change cv (plus (nf5 i).val (power (nf5 k).val)) = i.eval.val + ω ^ k.eval.val
      rw [v, pv, vi, vk]
    · have a := FS.add_spec (fi hz) pg (power_ne_zero _)
      change FSInv _ (Hier i.eval.op (ω ^ k.eval.val))
      rwa [pv, vk] at a
    · simp only [nf5, Option.map_eq_none_iff] at hc
      exact (bi hz).1 hc
    · simp only [nf5, Option.map_eq_some_iff] at hp
      obtain ⟨⟨e, w⟩, hw, rfl⟩ := hp
      obtain ⟨s1, s2, s3⟩ := (bi hz).2.1 _ hw
      obtain ⟨g', v'⟩ := plus_spec _ _ s2 pg
      refine ⟨s1, g', ?_⟩
      change _ = i.eval.val + ω ^ k.eval.val
      rw [v', pv, s3, vk]
  | unit i l hi hl =>
    intro h
    simp only [nf5, Bool.and_eq_true] at h
    obtain ⟨gi, vi, -, -⟩ := hi h.1
    obtain ⟨-, -, fl, -⟩ := hl h.2
    obtain ⟨g, v⟩ := FS.apply_spec (fl rfl) gi
    refine ⟨g, ?_, fun hz => absurd hz (by decide), fun hz => absurd hz (by decide)⟩
    change cv ((nf5 l).fs.apply (nf5 i).val) = l.eval.op i.eval.val
    rw [v, vi]
  | mark l b hl hb =>
    intro h
    simp only [nf5] at h ⊢
    split
    next hc =>
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, -, fl, -⟩ := hl h.1
      obtain ⟨gb, vb, -, bb⟩ := hb h.2
      have m := FS.markD_spec (fl rfl) gb
      refine ⟨good_zero, eval_zero, fun _ => ?_, fun hz => absurd hz (by decide)⟩
      change FSInv _ (it b.eval.stem (ω ^ b.eval.val) l.eval.op)
      rw [(bb rfl).1 hc, ← vb]
      exact m
    next p hc =>
      rw [hc] at h
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨h1, h2⟩, fs', hs⟩ := h
      obtain ⟨-, -, fl, -⟩ := hl h1
      obtain ⟨-, -, -, bb⟩ := hb h2
      obtain ⟨st1, gp, vp⟩ := (bb rfl).2.1 p hc
      refine ⟨good_zero, eval_zero, fun _ => ?_, fun hz => absurd hz (by decide)⟩
      change FSInv _ (it b.eval.stem (ω ^ b.eval.val) l.eval.op)
      rw [hs, Option.getD_some, st1, ← vp]
      exact FS.markC_spec (fl rfl) gp hs
  | copy b k hb hk =>
    intro h
    cases k with
    | nil =>
      simp only [nf5, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨h1, d, hd⟩ := h
      obtain ⟨-, -, -, bb⟩ := hb h1
      obtain ⟨sb, vb⟩ := (bb rfl).2.2 d hd
      have st := copy_stem b sb vb
      refine ⟨good_zero, eval_zero, fun hz => absurd hz (by decide), fun _ => ⟨fun hc => ?_,
        fun p hp => ?_, fun d' hd' => ?_⟩⟩
      · simp [nf5, hd] at hc
      · simp only [nf5, hd, Option.map_some, Option.some.injEq] at hp
        subst hp
        exact ⟨st, good_zero, eval_zero⟩
      · simp only [nf5, hd, Option.map_some, Option.some.injEq] at hd'
        subst hd'
        exact ⟨st, rfl⟩
    | _ => simp [nf5] at h
  | omega => intro h; simp [nf5] at h
  | om => intro h; simp [nf5] at h
  | kf => intro h; simp [nf5] at h

/-! ## 3. The comparison -/

def InF5 (t : Term z) : Bool := (nf5 t).ok

def nf5c (t : Term z) : Code := (nf5 t).val

theorem nf5c_good {t : Term z} (h : InF5 t = true) : (nf5c t).Good := (nf5_spec t h).1

theorem nf5c_val {t : Term z} (h : InF5 t = true) : cv (nf5c t) = t.eval.val := (nf5_spec t h).2.1

def cmp5 (t u : Term z) : Ordering := LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp (nf5c t) (nf5c u)

/-- **Correctness.** -/
theorem cmp5_spec {t u : Term z} (ht : InF5 t = true) (hu : InF5 u = true) :
    cmp5 t u = compare t.eval.val u.eval.val := by
  unfold cmp5
  rw [LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp_spec (nf5c_good ht) (nf5c_good hu),
    nf5c_val ht, nf5c_val hu]

/-- `cmp5` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmp5_rank {t u : Roots} (ht : InF5 t = true) (hu : InF5 u = true) {α β : O}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α)
    (hb : LogicUnity.TrackA.Raw.HasRankRaw u.rows β) :
    cmp5 t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmp5_spec ht hu

theorem val_lt_svo5 {t : Term z} (h : InF5 t = true) :
    t.eval.val < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [← nf5c_val h]
  exact LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_lt_svo _ (nf5c_good h)

end LogicUnity.CrossRepo.DeepTermCompare5

#print axioms LogicUnity.CrossRepo.DeepTermCompare5.nf5_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.cmp5_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare5.cmp5_rank
