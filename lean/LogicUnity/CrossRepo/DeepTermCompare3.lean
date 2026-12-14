import LogicUnity.CrossRepo.DeepTermCompare3Threshold

/-! # Computable comparison with markers after nonempty forests (component 6, step 3)

The fragment `InF3` is the part of the DeepItems grammar without copy heads, `omega`,
`om` and `kf`: `nil`, `node`, `unit`, and markers `mark l b` with any forest `l` of the
fragment before them and node-only bodies `b`. It contains `InF2` (`inF2_sub`), and it
is closed under the term moves and limits (`DeepTermCompare3Cofinal`), which `InF2` is
not (the leaf limit of a marker body puts markers after markers).

**Symbolic forest operators.** Every forest of the fragment has one of three operators
(`nfp3_spec`):

* `Q n`: `MH (action 0) n`, `n` markers with empty bodies after the empty forest;
* `T o τ c`: `Tf o τ c = x ↦ Hier (G o) c (max x τ)`, level `o ≠ 0`, threshold `τ`;
* `P o τ c k`: `MH (Tf o τ c) (k+1)`, a run of `k+1` markers with empty bodies that is
  still pending.

The transitions are `FOp3.add` (a node), `FOp3.mark` (a marker) and the value
`FOp3.apply` (a unit). The threshold of a pending run is `max τ c`
(`DeepTermCompare3Threshold.pending_row`, `limit_markers`). Each component is a code of
`FiniteArityVeblenCode`, so the normal form, the comparison and the threshold are
computable. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less plus power pred1 plus_spec power_spec
  pred1_spec good_zero less_spec eq_spec eval_zero good_node)
open LogicUnity.CrossRepo.DeepTermCompare2 (Least a0_exp stepAt stepAt_spec least_pow InF2)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Small codes -/

/-- The natural number `n`. -/
def natC (n : ℕ) : Code := if n = 0 then .zero else .node .zero n .zero

theorem natC_spec (n : ℕ) : (natC n).Good ∧ cv (natC n) = n := by
  unfold natC
  split
  next h => subst h; exact ⟨good_zero, by rw [eval_zero]; simp⟩
  next h =>
    refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.pos_of_ne_zero h, ?_, ?_⟩, ?_⟩
    · simp only [eval_zero]; exact opow_pos _ omega0_pos
    · simp [LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.IsAtom]
    · rw [LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_node]; simp only [eval_zero]; simp

theorem natC_succ_ne (n : ℕ) : natC (n + 1) ≠ .zero := by simp [natC]

/-- Maximum. -/
def cmax (a b : Code) : Code := if less a b then b else a

theorem cmax_spec {a b : Code} (ha : a.Good) (hb : b.Good) :
    (cmax a b).Good ∧ cv (cmax a b) = max (cv a) (cv b) := by
  unfold cmax
  split
  next h => exact ⟨hb, (max_eq_right ((less_spec ha hb).1 h).le).symm⟩
  next h =>
    exact ⟨ha, (max_eq_left (not_lt.1 fun h' => h ((less_spec ha hb).2 h'))).symm⟩

theorem ne_zero_of_eval {a : Code} (h : cv a ≠ 0) : a ≠ .zero := by
  rintro rfl; exact h eval_zero

theorem power_ne_zero (v : Code) : power v ≠ .zero := by
  cases v <;> simp [power]

theorem eval_ne_zero {a : Code} (ha : a.Good) (h : a ≠ .zero) : cv a ≠ 0 :=
  (LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_pos_good ha h).ne'

theorem one_add_nat (n : ℕ) : (1 : O) + n = ((n + 1 : ℕ) : O) := by
  norm_cast; rw [Nat.add_comm]

/-! ## 2. Symbolic forest operators -/

inductive FOp3
  /-- `MH (action 0) n` -/
  | Q (n : ℕ)
  /-- `Tf o τ c` -/
  | T (o τ c : Code)
  /-- `MH (Tf o τ c) (k+1)` -/
  | P (o τ c : Code) (k : ℕ)
  deriving Repr

noncomputable def FOp3.sem : FOp3 → O → O
  | .Q n => MH (action 0) n
  | .T o τ c => Tf (cv o) (cv τ) (cv c)
  | .P o τ c k => MH (Tf (cv o) (cv τ) (cv c)) ((k + 1 : ℕ) : O)

def FOp3.Good : FOp3 → Prop
  | .Q _ => True
  | .T o τ c => o.Good ∧ o ≠ .zero ∧ τ.Good ∧ c.Good
  | .P o τ c _ => o.Good ∧ o ≠ .zero ∧ τ.Good ∧ c.Good

/-- A node whose children have value `s`: the index grows by `ω^s` (`k` is the code of
`ω^s`). -/
def FOp3.add : FOp3 → Code → FOp3
  | .Q n, k => .T (natC (n + 1)) .zero (pred1 k)
  | .T o τ c, k => .T o τ (plus c k)
  | .P o τ c j, k => .T (plus o (natC (j + 1))) (cmax τ c) (pred1 k)

/-- A marker whose node-only body has value `v`. -/
def FOp3.mark : FOp3 → Code → FOp3
  | .Q n, v => if v = .zero then .Q (n + 1) else .T (power v) .zero .zero
  | .T o τ c, v => if v = .zero then .P o τ c 0 else .T (plus o (power v)) (cmax τ c) .zero
  | .P o τ c j, v =>
    if v = .zero then .P o τ c (j + 1) else .T (plus o (power v)) (cmax τ c) .zero

/-- The value of the operator at `x`. -/
def FOp3.apply : FOp3 → Code → Code
  | .Q 0, x => plus x (power x)
  | .Q (n + 1), x => stepAt (natC (n + 1)) (pred1 (power x)) x
  | .T o τ c, x => stepAt o c (cmax x τ)
  | .P o τ c 0, x => stepAt o (plus c (power x)) (cmax x τ)
  | .P o τ c (j + 1), x => stepAt (plus o (natC (j + 1))) (pred1 (power x)) (cmax x (cmax τ c))

/-! ### Semantic facts used by the transitions -/

theorem Q_succ_row (n : ℕ) : Hier (MH (action 0) n) 1 = G ((n + 1 : ℕ) : O) := by
  rw [U_nat, one_add_nat]

theorem Tf_zero_threshold (o c x : O) : Tf o 0 c x = Hier (G o) c x := by
  simp [Tf]

theorem mh_exp (g : O → O) (e : ∀ x, x < g x) (i : O) : ∀ x, x < MH g i x := lt_MH e i

theorem plus_nat_ne {o : Code} (ho : o.Good) (o0 : o ≠ .zero) (j : ℕ) :
    (plus o (natC j)).Good ∧ cv (plus o (natC j)) = cv o + j ∧ plus o (natC j) ≠ .zero := by
  obtain ⟨g, v⟩ := plus_spec o (natC j) ho (natC_spec j).1
  refine ⟨g, by rw [v, (natC_spec j).2], ne_zero_of_eval ?_⟩
  rw [v]
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (eval_ne_zero ho o0)) le_self_add).ne'

theorem plus_pow_ne {o v : Code} (ho : o.Good) (o0 : o ≠ .zero) (hv : v.Good) :
    (plus o (power v)).Good ∧ cv (plus o (power v)) = cv o + ω ^ cv v ∧
      plus o (power v) ≠ .zero := by
  obtain ⟨pg, pv⟩ := power_spec hv
  obtain ⟨g, e⟩ := plus_spec o (power v) ho pg
  refine ⟨g, by rw [e, pv], ne_zero_of_eval ?_⟩
  rw [e]
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 (eval_ne_zero ho o0)) le_self_add).ne'

theorem FOp3.add_spec {f : FOp3} {k : Code} (hf : f.Good) (hk : k.Good) (k0 : k ≠ .zero) :
    (f.add k).Good ∧ (f.add k).sem = Hier f.sem (cv k) := by
  obtain ⟨pg, pe, -⟩ := pred1_spec hk k0
  cases f with
  | Q n =>
    refine ⟨⟨(natC_spec _).1, natC_succ_ne n, good_zero, pg⟩, funext fun x => ?_⟩
    simp only [FOp3.add, FOp3.sem]
    rw [eval_zero, Tf_zero_threshold, ← pe, ← Hier_add (mh_exp _ a0_exp n), Q_succ_row,
      (natC_spec _).2]
  | T o τ c =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    obtain ⟨g, e⟩ := plus_spec c k cg hk
    refine ⟨⟨og, o0, τg, g⟩, funext fun x => ?_⟩
    simp only [FOp3.add, FOp3.sem]
    rw [hier_Tf, e]
    rfl
  | P o τ c j =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    obtain ⟨ng, ne, n0⟩ := plus_nat_ne og o0 (j + 1)
    obtain ⟨mg, me⟩ := cmax_spec τg cg
    refine ⟨⟨ng, n0, mg, pg⟩, funext fun x => ?_⟩
    simp only [FOp3.add, FOp3.sem]
    rw [← pe, ← Hier_add (mh_exp _ (Tf_exp _ _ _) _),
      pending_row (eval_ne_zero og o0) _ _ j, hier_Tf, ne, me, zero_add]
    rfl

theorem FOp3.mark_spec {f : FOp3} {v : Code} (hf : f.Good) (hv : v.Good) :
    (f.mark v).Good ∧ (f.mark v).sem = MH f.sem (ω ^ cv v) := by
  have lim : v ≠ .zero → IsSuccLimit ((ω : O) ^ cv v) := fun h =>
    isSuccLimit_opow_left isSuccLimit_omega0 (eval_ne_zero hv h)
  have big : v ≠ .zero → (ω : O) ≤ ω ^ cv v := fun h => by
    have := opow_le_opow_right omega0_pos
      (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (eval_ne_zero hv h)))
    simpa using this
  cases f with
  | Q n =>
    simp only [FOp3.mark]
    split
    next h =>
      subst h
      refine ⟨trivial, ?_⟩
      simp only [FOp3.sem]
      rw [eval_zero, opow_zero, MH_add a0_exp, Nat.cast_succ]
    next h =>
      obtain ⟨pg, pv⟩ := power_spec hv
      refine ⟨⟨pg, power_ne_zero v, good_zero, good_zero⟩, funext fun x => ?_⟩
      simp only [FOp3.sem]
      rw [MH_add a0_exp, natCast_add_of_omega0_le (big h), eval_zero, Tf_zero_threshold,
        Hier_zero, pv, ← eq_G (least_pow (eval_ne_zero hv h))]
  | T o τ c =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    simp only [FOp3.mark]
    split
    next h =>
      subst h
      refine ⟨⟨og, o0, τg, cg⟩, ?_⟩
      simp only [FOp3.sem]
      rw [eval_zero, opow_zero]
      norm_num
    next h =>
      obtain ⟨pg, pv, p0⟩ := plus_pow_ne og o0 hv
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      refine ⟨⟨pg, p0, mg, good_zero⟩, ?_⟩
      simp only [FOp3.sem]
      rw [limit_markers (eval_ne_zero og o0) _ _ (lim h), pv, me, eval_zero]
  | P o τ c j =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    simp only [FOp3.mark]
    split
    next h =>
      subst h
      refine ⟨⟨og, o0, τg, cg⟩, ?_⟩
      simp only [FOp3.sem]
      rw [eval_zero, opow_zero, MH_add (Tf_exp _ _ _), ← Nat.cast_succ]
    next h =>
      obtain ⟨pg, pv, p0⟩ := plus_pow_ne og o0 hv
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      refine ⟨⟨pg, p0, mg, good_zero⟩, ?_⟩
      simp only [FOp3.sem]
      rw [MH_add (Tf_exp _ _ _), natCast_add_of_omega0_le (big h),
        limit_markers (eval_ne_zero og o0) _ _ (lim h), pv, me, eval_zero]

/-- `ω^x = 1 + pred1 (power x)`. -/
theorem pow_pred {x : Code} (hx : x.Good) :
    (pred1 (power x)).Good ∧ 1 + cv (pred1 (power x)) = ω ^ cv x := by
  obtain ⟨pg, pv⟩ := power_spec hx
  obtain ⟨g, e, -⟩ := pred1_spec pg (power_ne_zero x)
  exact ⟨g, by rw [e, pv]⟩

theorem FOp3.apply_spec {f : FOp3} {x : Code} (hf : f.Good) (hx : x.Good) :
    (f.apply x).Good ∧ cv (f.apply x) = f.sem (cv x) := by
  cases f with
  | Q n =>
    cases n with
    | zero =>
      obtain ⟨pg, pv⟩ := power_spec hx
      obtain ⟨g, e⟩ := plus_spec x (power x) hx pg
      refine ⟨g, ?_⟩
      simp only [FOp3.apply, FOp3.sem]
      rw [e, pv, Nat.cast_zero, MH_zero]
      rfl
    | succ n =>
      obtain ⟨cg, ce⟩ := pow_pred hx
      have hn := natC_spec (n + 1)
      have hl : Least (cv (natC (n + 1))) (G ((n + 1 : ℕ) : O)) := by rw [hn.2]; exact G_least _
      obtain ⟨g, e⟩ := stepAt_spec hn.1 (natC_succ_ne n) cg hx hl
      refine ⟨g, ?_⟩
      simp only [FOp3.apply, FOp3.sem]
      rw [e, ← Q_succ_row, Nat.cast_succ, MH_add_one, Hier_add (mh_exp _ a0_exp _), ce]
      rfl
  | T o τ c =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    obtain ⟨mg, me⟩ := cmax_spec hx τg
    obtain ⟨g, e⟩ := stepAt_spec og o0 cg mg (G_least (cv o))
    refine ⟨g, ?_⟩
    simp only [FOp3.apply, FOp3.sem]
    rw [e, me]
    rfl
  | P o τ c k =>
    obtain ⟨og, o0, τg, cg⟩ := hf
    cases k with
    | zero =>
      obtain ⟨pg, pv⟩ := power_spec hx
      obtain ⟨sg, se⟩ := plus_spec c (power x) cg pg
      obtain ⟨mg, me⟩ := cmax_spec hx τg
      obtain ⟨g, e⟩ := stepAt_spec og o0 sg mg (G_least (cv o))
      refine ⟨g, ?_⟩
      simp only [FOp3.apply, FOp3.sem]
      rw [e, se, pv, me, zero_add, Nat.cast_one, MH_one]
      show _ = Hier (Tf (cv o) (cv τ) (cv c)) (ω ^ cv x) (cv x)
      rw [hier_Tf]
    | succ j =>
      obtain ⟨cg', ce⟩ := pow_pred hx
      obtain ⟨ng, ne, n0⟩ := plus_nat_ne og o0 (j + 1)
      obtain ⟨mg, me⟩ := cmax_spec τg cg
      obtain ⟨mg', me'⟩ := cmax_spec hx mg
      obtain ⟨g, e⟩ := stepAt_spec ng n0 cg' mg' (G_least _)
      refine ⟨g, ?_⟩
      simp only [FOp3.apply, FOp3.sem]
      rw [e, me', me, ne, Nat.cast_succ (j + 1), MH_add_one]
      show _ = Hier (MH (Tf (cv o) (cv τ) (cv c)) ((j + 1 : ℕ) : O)) (ω ^ cv x) (cv x)
      rw [← ce, ← Hier_add (mh_exp _ (Tf_exp _ _ _) _), pending_row (eval_ne_zero og o0) _ _ j,
        hier_Tf, zero_add]

/-! ## 3. The fragment and its normal form -/

/-- The fragment: no copy heads, `omega`, `om`, `kf`. Bodies are then node-only. -/
def InF3 : Term z → Bool
  | .nil => true
  | .node i k => InF3 i && InF3 k
  | .unit i l => InF3 i && InF3 l
  | .mark l b => InF3 l && InF3 b
  | _ => false

/-- Value and (for forests) symbolic operator. -/
def nfp3 : Term z → Code × FOp3
  | .nil => (.zero, .Q 0)
  | .node i k => (plus (nfp3 i).1 (power (nfp3 k).1), (nfp3 i).2.add (power (nfp3 k).1))
  | .unit i l => ((nfp3 l).2.apply (nfp3 i).1, .Q 0)
  | .mark l b => (.zero, (nfp3 l).2.mark (nfp3 b).1)
  | _ => (.zero, .Q 0)

def nf3 (t : Term z) : Code := (nfp3 t).1

/-- **Value theorem.** -/
theorem nfp3_spec : ∀ {z} (t : Term z), InF3 t = true →
    (nfp3 t).1.Good ∧ cv (nfp3 t).1 = t.eval.val ∧ t.eval.stem = Delta ∧
      (z = .forest → (nfp3 t).2.Good ∧ t.eval.op = (nfp3 t).2.sem) := by
  intro z t
  induction t with
  | nil =>
    intro _
    refine ⟨good_zero, eval_zero, rfl, fun _ => ⟨trivial, ?_⟩⟩
    change action 0 = MH (action 0) ((0 : ℕ) : O)
    rw [Nat.cast_zero, MH_zero]
  | node i k hi hk =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨gi, vi, si, oi⟩ := hi h.1
    obtain ⟨gk, vk, -, -⟩ := hk h.2
    obtain ⟨pg, pv⟩ := power_spec gk
    obtain ⟨g, v⟩ := plus_spec _ _ gi pg
    refine ⟨g, ?_, si, fun hz => ?_⟩
    · change cv (plus (nfp3 i).1 (power (nfp3 k).1)) = i.eval.val + ω ^ k.eval.val
      rw [v, pv, vi, vk]
    · obtain ⟨fg, fo⟩ := oi hz
      obtain ⟨ag, ao⟩ := FOp3.add_spec fg pg (power_ne_zero _)
      refine ⟨ag, ?_⟩
      change Hier i.eval.op (ω ^ k.eval.val) = ((nfp3 i).2.add (power (nfp3 k).1)).sem
      rw [ao, fo, pv, vk]
  | unit i l hi hl =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨gi, vi, si, -⟩ := hi h.1
    obtain ⟨gl, vl, -, ol⟩ := hl h.2
    obtain ⟨fg, fo⟩ := ol rfl
    obtain ⟨g, v⟩ := FOp3.apply_spec fg gi
    refine ⟨g, ?_, si, fun hz => absurd hz (by decide)⟩
    change cv ((nfp3 l).2.apply (nfp3 i).1) = l.eval.op i.eval.val
    rw [v, fo, vi]
  | mark l b hl hb =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨-, -, -, ol⟩ := hl h.1
    obtain ⟨gb, vb, sb, -⟩ := hb h.2
    obtain ⟨fg, fo⟩ := ol rfl
    obtain ⟨mg, mo⟩ := FOp3.mark_spec fg gb
    refine ⟨good_zero, eval_zero, rfl, fun _ => ⟨mg, ?_⟩⟩
    change it b.eval.stem (ω ^ b.eval.val) l.eval.op = ((nfp3 l).2.mark (nfp3 b).1).sem
    rw [sb, mo, fo, vb]
    rfl
  | copy => intro h; simp [InF3] at h
  | omega => intro h; simp [InF3] at h
  | om => intro h; simp [InF3] at h
  | kf => intro h; simp [InF3] at h

theorem nf3_good {t : Term z} (h : InF3 t = true) : (nf3 t).Good := (nfp3_spec t h).1
theorem nf3_val {t : Term z} (h : InF3 t = true) : cv (nf3 t) = t.eval.val := (nfp3_spec t h).2.1

/-! ## 4. The comparison -/

def cmp3 (t u : Term z) : Ordering := LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp (nf3 t) (nf3 u)

def cmp3? (t u : Term z) : Option Ordering :=
  if InF3 t && InF3 u then some (cmp3 t u) else none

/-- **Correctness.** -/
theorem cmp3_spec {t u : Term z} (ht : InF3 t = true) (hu : InF3 u = true) :
    cmp3 t u = compare t.eval.val u.eval.val := by
  unfold cmp3
  rw [LogicUnity.CrossRepo.FiniteArityVeblenCode.cmp_spec (nf3_good ht) (nf3_good hu),
    nf3_val ht, nf3_val hu]

theorem cmp3?_spec (t u : Term z) :
    cmp3? t u = if InF3 t && InF3 u then some (compare t.eval.val u.eval.val) else none := by
  unfold cmp3?
  by_cases h : (InF3 t && InF3 u) = true
  · rw [if_pos h, if_pos h]
    simp only [Bool.and_eq_true] at h
    rw [cmp3_spec h.1 h.2]
  · rw [if_neg h, if_neg h]

/-- `cmp3` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmp3_rank {t u : Roots} (ht : InF3 t = true) (hu : InF3 u = true) {α β : O}
    (ha : LogicUnity.TrackA.Raw.HasRankRaw t.rows α)
    (hb : LogicUnity.TrackA.Raw.HasRankRaw u.rows β) :
    cmp3 t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmp3_spec ht hu

/-- The marker-body fragment is contained in the new one. -/
theorem inF2_sub : ∀ {z} (t : Term z), InF2 t = true → InF3 t = true := by
  intro z t
  induction t with
  | nil => intro _; rfl
  | node i k hi hk =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    simp only [InF3, Bool.and_eq_true]
    exact ⟨hi h.1, hk h.2⟩
  | unit i l hi hl =>
    intro h
    simp only [InF2, Bool.and_eq_true] at h
    simp only [InF3, Bool.and_eq_true]
    exact ⟨hi h.1, hl h.2⟩
  | mark l b hl hb =>
    intro h
    cases l with
    | nil =>
      simp only [InF2] at h
      simpa [InF3] using hb h
    | _ => simp [InF2] at h
  | copy => intro h; simp [InF2] at h
  | omega => intro h; simp [InF2] at h
  | om => intro h; simp [InF2] at h
  | kf => intro h; simp [InF2] at h

theorem val_lt_svo {t : Term z} (h : InF3 t = true) :
    t.eval.val < LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [← nf3_val h]
  exact LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_lt_svo _ (nf3_good h)

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.FOp3.add_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.FOp3.mark_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.FOp3.apply_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.nfp3_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.cmp3_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.cmp3_rank
