import LogicUnity.CrossRepo.DeepTermCompare4Next
import LogicUnity.CrossRepo.VeblenLinkBlocks
import LogicUnity.CrossRepo.DeepTermCompare3

/-! # Copy heads: a computable comparison on a fragment that reaches S

The fragment `InF4` extends `InF3` (A-R1001) by **copy forests**: forests made only of
markers whose bodies are a bare copy head `bare (d+1)` followed by nodes, with
non-increasing depths from the inside out, read at a unit. The children of every node
may be any `InF4` items, and units over copy forests may appear wherever `InF3` allows
an item.

**Symbolic state of a copy forest** (`CS`). Markers of equal depth form one block; a block
of depth `e+1` with iteration count `α` over a base `Φ` leaves an operator that sits over
`Sec (e+1) Φ α` (`VeblenLinkBlocks.block`). The base is a finitary Veblen function
`A (P ++ 0^r)` whose coordinates `P` are the counts of the closed blocks
(`secA`). A unit reads the next value of one section above its argument
(`block_limit`, `unitB`), which `nextK` computes. So the value of every `InF4` term is a
computable code (`nf4_spec`), and `cmp4` compares values and exact ranks
(`cmp4_spec`, `cmp4_rank`).

**Reach.** `bareUnit d = unit nil (mark nil (bare (d+1)))` has value `φ(ω,0,…,0)` with `d`
zeros (`bareUnit_val`), and these values are cofinal in the small Veblen ordinal
(`sup_bareUnit`). Every `InF4` value is below S (`val_lt_svo4`). -/
namespace LogicUnity.CrossRepo.DeepTermCompare4

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less plus power power_spec plus_spec
  good_zero eval_zero F F_normal F_pos headOK eval_atom eval_lt_svo)
open LogicUnity.CrossRepo.DeepTermCompare3 (FOp3 power_ne_zero eval_ne_zero)
open LogicUnity.CrossRepo.VeblenLink (Base block block_limit unitB secV epsilonBase_V
  epsilonBase_Sec base_action)
open LogicUnity.CrossRepo.FiniteArityVeblen (V Sec V_pad V_zeros)
open LogicUnity.Lanes.AstraA6 (EpsilonBase smallVeblenOrdinal)
open LogicUnity.Lanes.AstraA3 (iter_zero iter_succ iter_one iter_add)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Lists of coordinates -/

/-- Drop leading zero codes. -/
def strip : List Code → List Code
  | [] => []
  | c :: L => if c = .zero then strip L else c :: L

theorem strip_spec : ∀ (L : List Code), (∀ c ∈ L, c.Good) → (∃ c ∈ L, c ≠ .zero) →
    KOK (strip L) ∧ A (strip L) = A L
  | [], _, ⟨_, h, _⟩ => absurd h (by simp)
  | c :: L, hg, hz => by
    simp only [strip]
    split
    next h =>
      subst h
      have hz' : ∃ c ∈ L, c ≠ .zero := by
        obtain ⟨d, hd, ne⟩ := hz
        rcases List.mem_cons.1 hd with rfl | hd
        · exact (ne rfl).elim
        · exact ⟨d, hd, ne⟩
      obtain ⟨k, e⟩ := strip_spec L (fun d hd => hg d (by simp [hd])) hz'
      refine ⟨k, e.trans ?_⟩
      simp only [A, List.map_cons, eval_zero]
      exact (V_pad F_normal F_pos 1 _).symm
    next h => exact ⟨⟨hg, h⟩, rfl⟩

theorem secA (P : List Code) {r e : ℕ} (h : e + 1 ≤ r) (a : Code) :
    Sec e (A (P ++ List.replicate r .zero)) (cv a) =
      A (P ++ List.replicate (r - (e+1)) .zero ++ a :: List.replicate e .zero) := by
  simp only [A, List.map_append, List.map_replicate, eval_zero, List.map_cons]
  exact secV _ h _

/-! ## 2. Copy-forest states -/

/-- Closed coordinates `P` with `r` zeros to come; the open block has depth `e+1` and
count `α`; `β = some b` iff `α = b + 1`. -/
structure CS where
  P : List Code
  r : ℕ
  e : ℕ
  α : Code
  β : Option Code
  deriving Repr

def CS.first (e : ℕ) (v : Code) : CS :=
  ⟨[], e+2, e, power v, if v = .zero then some .zero else none⟩

def CS.add (st : CS) (e : ℕ) (v : Code) : Option CS :=
  if e = st.e then some ⟨st.P, st.r, st.e, plus st.α (power v), if v = .zero then some st.α else none⟩
  else if e < st.e then
    some ⟨st.P ++ List.replicate (st.r - (st.e+2)) .zero ++ [st.α], st.e+1, e, power v,
      if v = .zero then some .zero else none⟩
  else none

def CS.apply (st : CS) (x : Code) : Code :=
  match st.β with
  | none => nextK (strip (st.P ++ List.replicate (st.r - (st.e+2)) .zero ++
      st.α :: List.replicate (st.e+1) .zero)) x
  | some b => if b = .zero then
      nextK (strip (st.P ++ List.replicate (st.r - (st.e+1)) .zero ++
        power (power x) :: List.replicate st.e .zero)) x
    else nextK (strip (st.P ++ List.replicate (st.r - (st.e+2)) .zero ++
        b :: power (power x) :: List.replicate st.e .zero)) x

/-- The semantic invariant of a copy-forest state. -/
def CInv (st : CS) (op : O → O) : Prop :=
  (∀ c ∈ st.P, c.Good) ∧ st.e + 2 ≤ st.r ∧ st.α.Good ∧ st.α ≠ .zero ∧
  (∀ b, st.β = some b → b.Good ∧ cv st.α = cv b + 1) ∧ (st.β = none → IsSuccLimit (cv st.α)) ∧
  ∃ g, Base (A (st.P ++ List.replicate st.r .zero)) g ∧ op = it (B (st.e+1)) (cv st.α) g

theorem epsA (K : List Code) : EpsilonBase (A K) := epsilonBase_V _ VeblenLink.epsilonBase_F

theorem first_beta (v : Code) (hv : v.Good) :
    (∀ b, (if v = .zero then some Code.zero else none) = some b → b.Good ∧ cv (power v) = cv b + 1) ∧
    ((if v = .zero then some Code.zero else none) = none → IsSuccLimit (cv (power v))) := by
  rw [(power_spec hv).2]
  split
  next h =>
    subst h
    refine ⟨fun b hb => ?_, fun h => by simp at h⟩
    cases hb; exact ⟨good_zero, by simp [eval_zero]⟩
  next h =>
    exact ⟨fun b hb => by simp at hb, fun _ =>
      isSuccLimit_opow_left isSuccLimit_omega0 (eval_ne_zero hv h)⟩

theorem cinv_first (e : ℕ) {v : Code} (hv : v.Good) :
    CInv (CS.first e v) (it (B (e+1)) (ω ^ cv v) (action 0)) := by
  obtain ⟨pg, pv⟩ := power_spec hv
  obtain ⟨b1, b2⟩ := first_beta v hv
  refine ⟨by simp [CS.first], by simp [CS.first], pg, power_ne_zero v, b1, b2, action 0, ?_, ?_⟩
  · have e1 : A ([] ++ List.replicate (e+2) Code.zero) = fun x : O => ω ^ x := by
      simp only [A, List.nil_append, List.map_replicate, eval_zero]
      exact V_zeros F_normal F_pos _
    change Base (A ([] ++ List.replicate (e+2) Code.zero)) _
    rw [e1]; exact base_action
  · change _ = it (B (e+1)) (cv (power v)) (action 0); rw [pv]

theorem cinv_add {st : CS} {op : O → O} (h : CInv st op) (e : ℕ) {v : Code} (hv : v.Good)
    {st' : CS} (hs : st.add e v = some st') : CInv st' (it (B (e+1)) (ω ^ cv v) op) := by
  obtain ⟨hP, hr, hα, hα0, hβ, hβ', g, hg, rfl⟩ := h
  obtain ⟨pg, pv⟩ := power_spec hv
  have hexp := hg.exp
  unfold CS.add at hs
  split at hs
  next he =>
    subst he
    cases hs
    obtain ⟨sg, sv⟩ := plus_spec _ _ hα pg
    refine ⟨hP, hr, sg, ?_, ?_, ?_, g, hg, ?_⟩
    · intro h0; have := congrArg cv h0; rw [sv, eval_zero] at this
      exact (eval_ne_zero hα hα0) (le_zero_iff.1 (this ▸ le_self_add))
    · intro b hb
      split at hb
      next h0 => cases hb; subst h0; exact ⟨hα, by rw [sv, pv, eval_zero, opow_zero]⟩
      next => simp at hb
    · intro hb
      split at hb
      next => simp at hb
      next h0 =>
        rw [sv, pv]
        exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 (eval_ne_zero hv h0))
    · rw [iter_add (raises_B (st.e+1)) hexp, sv, pv]
  next he =>
    split at hs
    next hlt =>
      cases hs
      obtain ⟨b1, b2⟩ := first_beta v hv
      refine ⟨?_, by simp; omega, pg, power_ne_zero v, b1, b2, it (B (st.e+1)) (cv st.α) g, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hc
        rcases hc with (hc | ⟨-, rfl⟩) | rfl
        · exact hP c hc
        · exact good_zero
        · exact hα
      · have bl := block (epsA _) hg st.e (eval_ne_zero hα hα0)
        have eq := secA st.P (r := st.r) (e := st.e + 1) (by omega) st.α
        rw [eq] at bl
        simpa [List.append_assoc] using bl
      · rw [pv]
    next => simp at hs

theorem cinv_apply {st : CS} {op : O → O} (h : CInv st op) {x : Code} (hx : x.Good) :
    (st.apply x).Good ∧ cv (st.apply x) = op (cv x) := by
  obtain ⟨hP, hr, hα, hα0, hβ, hβ', g, hg, rfl⟩ := h
  have ppx := power_spec (power_spec hx).1
  have ppv : cv (power (power x)) = ω ^ ω ^ cv x := by rw [ppx.2, (power_spec hx).2]
  have goodL : ∀ (L : List Code), (∀ c ∈ L, c.Good) → ∀ c, c.Good → c ≠ .zero →
      ∀ (R : List Code), (∀ c ∈ R, c.Good) → ∀ s ∈ L ++ c :: R, s.Good := by
    intro L hL c hc _ R hR s hs
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs
    · exact hL s hs
    · exact hc
    · exact hR s hs
  have nz : ∀ (L : List Code) (c : Code) (R : List Code), c ≠ .zero → ∃ s ∈ L ++ c :: R, s ≠ .zero :=
    fun L c R hc => ⟨c, by simp, hc⟩
  have repG : ∀ k, ∀ c ∈ List.replicate k Code.zero, c.Good := by
    intro k c hc; rw [(List.mem_replicate.1 hc).2]; exact good_zero
  have PG : ∀ k, ∀ c ∈ st.P ++ List.replicate k Code.zero, c.Good := by
    intro k c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hP c hc
    · exact repG k c hc
  -- reading a unit through `nextK` on a stripped list
  have read : ∀ (L : List Code), (∀ c ∈ L, c.Good) → (∃ c ∈ L, c ≠ .zero) → ∀ (y : O),
      IsLeast {z | cv x < z ∧ z ∈ Set.range (A L)} y →
      (nextK (strip L) x).Good ∧ cv (nextK (strip L) x) = y := by
    intro L hL hz y hy
    obtain ⟨k, e⟩ := strip_spec L hL hz
    obtain ⟨ng, nl⟩ := nextK_spec k hx
    rw [e] at nl
    exact ⟨ng, nl.unique hy⟩
  have hΦ := epsA (st.P ++ List.replicate st.r Code.zero)
  unfold CS.apply
  split
  next hb =>
    have lim := hβ' hb
    have nr := block_limit hΦ hg st.e lim (cv x)
    rw [secA st.P (r := st.r) (e := st.e + 1) (by omega) st.α] at nr
    exact read _ (goodL _ (PG _) _ hα hα0 _ (repG _)) (nz _ _ _ hα0) _ nr
  next b hb =>
    obtain ⟨bg, bv⟩ := hβ b hb
    rw [bv, iter_succ]
    split
    next h0 =>
      subst h0
      rw [eval_zero, iter_zero]
      have u := unitB hΦ hg st.e (cv x)
      rw [← ppv, secA st.P (r := st.r) (e := st.e) (by omega) (power (power x))] at u
      exact read _ (goodL _ (PG _) _ ppx.1 (power_ne_zero _) _ (repG _)) (nz _ _ _ (power_ne_zero _)) _ u
    next h0 =>
      have bl := block hΦ hg st.e (eval_ne_zero bg h0)
      rw [secA st.P (r := st.r) (e := st.e + 1) (by omega) b] at bl
      have u := unitB (epsA _) bl st.e (cv x)
      have eq := secA (st.P ++ List.replicate (st.r - (st.e + 1 + 1)) Code.zero ++ [b])
        (r := st.e + 1) (e := st.e) le_rfl (power (power x))
      rw [← ppv] at u
      simp only [List.append_assoc, Nat.sub_self, List.replicate_zero,
        List.nil_append, List.cons_append] at eq u
      rw [eq] at u
      have L1 : ∀ s ∈ st.P ++ List.replicate (st.r - (st.e + 1 + 1)) Code.zero ++
          b :: power (power x) :: List.replicate st.e Code.zero, s.Good := by
        intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with (hs | hs) | rfl | rfl | hs
        · exact hP s hs
        · exact repG _ s hs
        · exact bg
        · exact ppx.1
        · exact repG _ s hs
      simp only [List.append_assoc] at u L1 ⊢
      exact read _ L1 ⟨b, by simp, h0⟩ _ u

/-! ## 3. The normal form -/

structure N4 where
  ok : Bool
  val : Code
  op : FOp3
  emp : Bool
  cf : Option CS
  cb : Option (ℕ × Code)
  bd : Option ℕ

def nf4 : Term z → N4
  | .nil => ⟨true, .zero, .Q 0, true, none, none, some 0⟩
  | .node i k =>
    ⟨(nf4 i).ok && (nf4 k).ok && (nf4 i).cf.isNone, plus (nf4 i).val (power (nf4 k).val),
      (nf4 i).op.add (power (nf4 k).val), false, none,
      (nf4 i).cb.map (fun p => (p.1, plus p.2 (power (nf4 k).val))), none⟩
  | .unit i l =>
    ⟨(nf4 i).ok && (nf4 l).ok,
      (match (nf4 l).cf with
       | none => (nf4 l).op.apply (nf4 i).val
       | some st => st.apply (nf4 i).val), .Q 0, false, none, none, none⟩
  | .mark l b =>
    match (nf4 b).cb with
    | none => ⟨(nf4 l).ok && (nf4 b).ok && (nf4 l).cf.isNone, .zero, (nf4 l).op.mark (nf4 b).val,
        false, none, none, none⟩
    | some p =>
      ⟨(nf4 l).ok && (nf4 b).ok &&
        (if (nf4 l).emp then some (CS.first p.1 p.2) else (nf4 l).cf.bind (fun s => s.add p.1 p.2)).isSome,
        .zero, .Q 0, false,
        (if (nf4 l).emp then some (CS.first p.1 p.2) else (nf4 l).cf.bind (fun s => s.add p.1 p.2)),
        none, none⟩
  | .copy b k =>
    match k with
    | .nil => ⟨(nf4 b).ok && (nf4 b).bd.isSome, .zero, .Q 0, false, none,
        (nf4 b).bd.map (fun d => (d, .zero)), (nf4 b).bd.map (· + 1)⟩
    | _ => ⟨false, .zero, .Q 0, false, none, none, none⟩
  | _ => ⟨false, .zero, .Q 0, false, none, none, none⟩

theorem copy_stem (b : Body) {d : ℕ} (hs : b.eval.stem = B d) (hv : b.eval.val = 0) :
    (Term.copy b .nil : Body).eval.stem = B (d+1) := by
  change LogicUnity.CrossRepo.DeepStem.deepStem 0 b.eval.stem b.eval.val = _
  rw [LogicUnity.CrossRepo.DeepStem.deepStem_zero, hs, hv]
  funext g s
  change it (B d) (ω ^ (0 + ω ^ s)) g s = _
  rw [zero_add]; rfl

/-- **Value theorem** for the fragment. -/
theorem nf4_spec : ∀ {z} (t : Term z), (nf4 t).ok = true →
    (nf4 t).val.Good ∧ cv (nf4 t).val = t.eval.val ∧
    (z = .forest → ((nf4 t).emp = true → t.eval.op = action 0) ∧
      ((nf4 t).cf = none → (nf4 t).op.Good ∧ t.eval.op = (nf4 t).op.sem) ∧
      (∀ st, (nf4 t).cf = some st → CInv st t.eval.op)) ∧
    (z = .body → ((nf4 t).cb = none → t.eval.stem = Delta) ∧
      (∀ p, (nf4 t).cb = some p → t.eval.stem = B (p.1+1) ∧ p.2.Good ∧ cv p.2 = t.eval.val) ∧
      (∀ d, (nf4 t).bd = some d → t.eval.stem = B d ∧ t.eval.val = 0)) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨good_zero, eval_zero, fun _ => ⟨fun _ => rfl, fun _ => ⟨trivial, ?_⟩,
      fun st h => by simp [nf4] at h⟩, fun _ => ⟨fun _ => rfl, fun p h => by simp [nf4] at h,
      fun d h => ?_⟩⟩
    · change action 0 = MH (action 0) ((0 : ℕ) : O); rw [Nat.cast_zero, MH_zero]
    · simp only [nf4, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | node i k hi hk =>
    intro h
    simp only [nf4, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨gi, vi, fi, bi⟩ := hi h1
    obtain ⟨gk, vk, -, -⟩ := hk h2
    obtain ⟨pg, pv⟩ := power_spec gk
    obtain ⟨g, v⟩ := plus_spec _ _ gi pg
    refine ⟨g, ?_, fun hz => ⟨fun h => by simp [nf4] at h, fun _ => ?_, fun st h => by
      simp [nf4] at h⟩, fun hz => ⟨fun hc => ?_, fun p hp => ?_, fun d hd => by simp [nf4] at hd⟩⟩
    · change cv (plus (nf4 i).val (power (nf4 k).val)) = i.eval.val + ω ^ k.eval.val
      rw [v, pv, vi, vk]
    · obtain ⟨fg, fo⟩ := (fi hz).2.1 h3
      obtain ⟨ag, ao⟩ := FOp3.add_spec fg pg (power_ne_zero _)
      refine ⟨ag, ?_⟩
      change Hier i.eval.op (ω ^ k.eval.val) = ((nf4 i).op.add (power (nf4 k).val)).sem
      rw [ao, fo, pv, vk]
    · simp only [nf4, Option.map_eq_none_iff] at hc
      exact (bi hz).1 hc
    · simp only [nf4, Option.map_eq_some_iff] at hp
      obtain ⟨⟨e, w⟩, hw, rfl⟩ := hp
      obtain ⟨s1, s2, s3⟩ := (bi hz).2.1 _ hw
      obtain ⟨g', v'⟩ := plus_spec _ _ s2 pg
      refine ⟨s1, g', ?_⟩
      change _ = i.eval.val + ω ^ k.eval.val
      rw [v', pv, s3, vk]
  | unit i l hi hl =>
    intro h
    simp only [nf4, Bool.and_eq_true] at h
    obtain ⟨gi, vi, -, -⟩ := hi h.1
    obtain ⟨-, -, fl, -⟩ := hl h.2
    have F := fl rfl
    have val : (nf4 (Term.unit i l)).val.Good ∧ cv (nf4 (Term.unit i l)).val = l.eval.op i.eval.val := by
      simp only [nf4]
      split
      next hc =>
        obtain ⟨fg, fo⟩ := F.2.1 hc
        obtain ⟨g, v⟩ := FOp3.apply_spec fg gi
        exact ⟨g, by rw [v, fo, vi]⟩
      next st hc =>
        obtain ⟨g, v⟩ := cinv_apply (F.2.2 st hc) gi
        exact ⟨g, by rw [v, vi]⟩
    exact ⟨val.1, val.2, fun hz => absurd hz (by decide), fun hz => absurd hz (by decide)⟩
  | mark l b hl hb =>
    intro h
    have bodyZ : ∀ {p : ℕ × Code}, (nf4 b).cb = some p → b.eval.stem = B (p.1+1) ∧ p.2.Good ∧
        cv p.2 = b.eval.val := fun {p} hp => by
      simp only [nf4] at h
      split at h <;> simp only [Bool.and_eq_true] at h
      all_goals exact ((hb h.1.2).2.2.2 rfl).2.1 p hp
    simp only [nf4] at h ⊢
    split
    next hc =>
      rw [hc] at h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨-, -, fl, -⟩ := hl h1
      obtain ⟨gb, vb, -, bb⟩ := hb h2
      obtain ⟨fg, fo⟩ := (fl rfl).2.1 h3
      obtain ⟨mg, mo⟩ := FOp3.mark_spec fg gb
      refine ⟨good_zero, eval_zero, fun _ => ⟨fun h => by simp at h, fun _ => ⟨mg, ?_⟩,
        fun st h => by simp at h⟩, fun hz => absurd hz (by decide)⟩
      change it b.eval.stem (ω ^ b.eval.val) l.eval.op = _
      rw [(bb rfl).1 hc, mo, fo, vb]
      rfl
    next p hc =>
      rw [hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨-, -, fl, -⟩ := hl h1
      obtain ⟨st1, gp, vp⟩ := bodyZ hc
      have op : (Term.mark l b).eval.op = it (B (p.1+1)) (ω ^ cv p.2) l.eval.op := by
        change it b.eval.stem (ω ^ b.eval.val) l.eval.op = _
        rw [st1, vp]
      refine ⟨good_zero, eval_zero, fun _ => ⟨fun h => by simp at h, fun h => by
        dsimp only at h; rw [h] at h3; exact absurd h3 (by simp), fun st hst => ?_⟩, fun hz => absurd hz (by decide)⟩
      rw [op]
      split at hst
      next he =>
        cases hst
        rw [(fl rfl).1 he]
        exact cinv_first p.1 gp
      next he =>
        cases hcf : (nf4 l).cf with
        | none => rw [hcf] at hst; simp at hst
        | some s0 =>
          rw [hcf] at hst
          exact cinv_add ((fl rfl).2.2 s0 hcf) p.1 gp hst
  | copy b k hb hk =>
    intro h
    cases k with
    | nil =>
      simp only [nf4, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨h1, d, hd⟩ := h
      obtain ⟨-, -, -, bb⟩ := hb h1
      obtain ⟨sb, vb⟩ := (bb rfl).2.2 d hd
      have st := copy_stem b sb vb
      refine ⟨good_zero, eval_zero, fun hz => absurd hz (by decide), fun _ => ⟨fun hc => ?_,
        fun p hp => ?_, fun d' hd' => ?_⟩⟩
      · simp [nf4, hd] at hc
      · simp only [nf4, hd, Option.map_some, Option.some.injEq] at hp
        subst hp
        exact ⟨st, good_zero, eval_zero⟩
      · simp only [nf4, hd, Option.map_some, Option.some.injEq] at hd'
        subst hd'
        exact ⟨st, rfl⟩
    | _ => simp [nf4] at h
  | omega => intro h; simp [nf4] at h
  | om => intro h; simp [nf4] at h
  | kf => intro h; simp [nf4] at h

/-! ## 4. The comparison -/

def InF4 (t : Term z) : Bool := (nf4 t).ok

def nf4c (t : Term z) : Code := (nf4 t).val

theorem nf4c_good {t : Term z} (h : InF4 t = true) : (nf4c t).Good := (nf4_spec t h).1

theorem nf4c_val {t : Term z} (h : InF4 t = true) : cv (nf4c t) = t.eval.val := (nf4_spec t h).2.1

def cmp4 (t u : Term z) : Ordering := LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp (nf4c t) (nf4c u)

/-- **Correctness.** -/
theorem cmp4_spec {t u : Term z} (ht : InF4 t = true) (hu : InF4 u = true) :
    cmp4 t u = compare t.eval.val u.eval.val := by
  unfold cmp4
  rw [LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp_spec (nf4c_good ht) (nf4c_good hu),
    nf4c_val ht, nf4c_val hu]

/-- `cmp4` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmp4_rank {t u : Roots} (ht : InF4 t = true) (hu : InF4 u = true) {α β : O}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α)
    (hb : LogicUnity.TrackA.Raw.HasRankRaw u.rows β) :
    cmp4 t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmp4_spec ht hu

theorem val_lt_svo4 {t : Term z} (h : InF4 t = true) : t.eval.val < smallVeblenOrdinal := by
  rw [← nf4c_val h]; exact eval_lt_svo _ (nf4c_good h)

/-! ## 5. Reach: the bare units are cofinal in S -/

def bareB : ℕ → Body
  | 0 => .nil
  | n+1 => .copy (bareB n) .nil

def bareUnit (d : ℕ) : Items := .unit .nil (.mark .nil (bareB (d+1)))

theorem bareB_nf : ∀ n, (nf4 (bareB n)).ok = true ∧ (nf4 (bareB n)).bd = some n
  | 0 => ⟨rfl, rfl⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := bareB_nf n
    simp [bareB, nf4, h1, h2]

theorem bareUnit_inF4 (d : ℕ) : InF4 (bareUnit d) = true := by
  obtain ⟨h1, h2⟩ := bareB_nf d
  simp [InF4, bareUnit, bareB, nf4, h1, h2]

theorem bareB_data (n : ℕ) : (bareB n).eval.stem = B n ∧ (bareB n).eval.val = 0 :=
  ((nf4_spec (bareB n) (bareB_nf n).1).2.2.2 rfl).2.2 n (bareB_nf n).2

/-- **`φ(ω, 0, …, 0)`.** -/
theorem bareUnit_val (d : ℕ) :
    (bareUnit d).eval.val = V (fun x : O => ω ^ x) (ω :: List.replicate d 0) 0 := by
  rw [← LogicUnity.CrossRepo.VeblenLink.B_action_zero d]
  change it (bareB (d+1)).eval.stem (ω ^ (bareB (d+1)).eval.val) (action 0) 0 = _
  rw [(bareB_data _).1, (bareB_data _).2, opow_zero, iter_one]

theorem svoStep_lt_bare (d : ℕ) :
    LogicUnity.CrossRepo.FiniteArityVeblen.svoStep d < (bareUnit d).eval.val := by
  rw [bareUnit_val]
  unfold LogicUnity.CrossRepo.FiniteArityVeblen.svoStep
  have pos := LogicUnity.CrossRepo.FiniteArityVeblen.V_pos F_normal F_pos (ω :: List.replicate d 0) 0
  have big : ω ≤ V F (ω :: List.replicate d 0) 0 :=
    LogicUnity.CrossRepo.FiniteArityVeblen.coord_le F_normal F_pos 0 (by simp)
  apply LogicUnity.CrossRepo.FiniteArityVeblen.lt_of_lex F_normal F_pos (cs := 1 :: List.replicate d 0)
    (ds := ω :: List.replicate d 0) (by simp) (Or.inl one_lt_omega0)
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact one_lt_omega0.trans_le big
    · rw [(List.mem_replicate.1 hc).2]; exact pos
  · exact pos

/-- **Cofinality.** -/
theorem sup_bareUnit : ⨆ d : ℕ, (bareUnit d).eval.val = smallVeblenOrdinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (val_lt_svo4 (bareUnit_inF4 d)).le
  · rw [LogicUnity.CrossRepo.FiniteArityVeblen.svo_eq_iSup]
    exact Ordinal.iSup_le fun d => (svoStep_lt_bare d).le.trans
      (Ordinal.le_iSup (fun d : ℕ => (bareUnit d).eval.val) d)

end LogicUnity.CrossRepo.DeepTermCompare4

#print axioms LogicUnity.CrossRepo.DeepTermCompare4.cinv_first
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.cinv_add
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.cinv_apply
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.nf4_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.cmp4_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.cmp4_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.bareUnit_val
#print axioms LogicUnity.CrossRepo.DeepTermCompare4.sup_bareUnit
