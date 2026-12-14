import LogicUnity.CrossRepo.DeepRequestsLimitInv
import LogicUnity.CrossRepo.DeepRequestsBoundSep

/-! **The limit inequality of the A-R994 valuation, unconditionally** (note
`I1-GAIN2-LIMIT-draft.md`).

`lim_le`: for every limit `Lim t f` of the request grammar, in every zone and for all
frame stacks (no scoping hypothesis), the value of `t` is at most the supremum of the
values of its children `f (m+1)`: plain values at every base, forest operators at every
point, body actions at every point on every regular operator.

Proof by induction on `Lim`:
* congruence rules (`node`, `req`, `unit`, `mark`, `deep`): the outer maps are normal
  (`push`) or, for the increment of a copy head, `deepStem` in its first argument
  (`deepStem_push`, continuous at limits) after left-cancellation (`sub_push`);
* `nodeLeaf`/`reqLeaf` in plain zones and bodies, `unitLeaf`: exact (the count is read
  pointwise);
* `nodeLeaf`/`reqLeaf` in forests (`hier_rep`) and `markLeaf` (`it_rep`): the children
  nest hierarchies (iterations) whose inner indices are read at larger points; since the
  index is monotone in the point (`DeepRequestsLimitInv.inv`), the children dominate the
  constant-index iterates, whose supremum is the parent;
* `copyLeaf`: `ev_copyLeaf_ge`, whose hypotheses (regular base stem, increment and count
  monotone in the point) are discharged by the invariant (`incr_monotone`).

Consequences: `ev_subLawful` (all four laws as lower bounds on all scoped root terms),
`ev_le_rank` (every scoped root term: `ev ≤` its rank), **`gain_two_ge`**:
`ω^ω^(deepStem S Δ 0 OM 0) ≤ gain 2`, and `long_lt_gain_two`: `L(1) < gain 2` via
the formula. `t0_ev_lt_rank`: at the copy-leaf instance `t0` of `DeepRequestsBoundSep`
the formula is strictly below the rank. -/
namespace LogicUnity.CrossRepo.DeepRequestsLimit

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer iter_zero iter_one iter_succ iter_limit
  iter_normal iter_add rep_approaches power_approaches)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Top SubLawful)
open LogicUnity.CrossRepo DepthLimits DeepCalibration DeepPairs DeepPairsExact DeepForestPointer
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts

/-! ### Pushing `≤ sup` through the outer maps -/

theorem push {G : O → O} (hG : Order.IsNormal G) {x : O} {y : ℕ → O} (h : x ≤ ⨆ m, y m) :
    G x ≤ ⨆ m, G (y m) :=
  (hG.monotone h).trans (hG.map_iSup Ordinal.bddAbove_of_small).le

theorem hier_normal {g : Op} (hg : Exp g) (s : O) : Order.IsNormal (fun c => Hier g c s) := by
  refine isNormal_iff.2 ⟨fun _ _ h => Hier_strict hg s h,?_⟩
  intro l hl y hy
  rw [Hier_limit g hl]
  exact Ordinal.iSup_le fun j => hy _ j.2

theorem deepStem_push {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g) (s : O)
    {a : O} {y : ℕ → O} (h : a ≤ ⨆ m, y m) :
    deepStem a S v g s ≤ ⨆ m, deepStem (y m) S v g s := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl|⟨b,rfl⟩|la
  · exact (stem_mono hS v hg s (y 0) zero_le).trans
      (Ordinal.le_iSup (fun m => deepStem (y m) S v g s) 0)
  · obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 ((Order.lt_succ b).trans_le h)
    exact (stem_mono hS v hg s (y m) (Order.succ_le_of_lt hm)).trans
      (Ordinal.le_iSup (fun m => deepStem (y m) S v g s) m)
  · rw [deepStem_limit la]
    apply Ordinal.iSup_le
    intro μ
    obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 (μ.2.trans_le h)
    exact (stem_mono hS v hg s (y m) hm.le).trans
      (Ordinal.le_iSup (fun m => deepStem (y m) S v g s) m)

theorem sub_push {x s : O} {y : ℕ → O} (hy : ∀ m, s ≤ y m) (h : x ≤ ⨆ m, y m) :
    x - s ≤ ⨆ m, (y m - s) := by
  rw [Ordinal.sub_le]
  refine h.trans (le_of_eq ?_)
  rw [(isNormal_add_right s).map_iSup Ordinal.bddAbove_of_small]
  simp only [Ordinal.add_sub_cancel_of_le (hy _)]

/-! ### The leaf rules -/

theorem node_sup (F : ℕ → O) (a v : O) (h0 : F 0 = a) (hs : ∀ n, F (n+1) = F n + ω^v) :
    a + ω^(v+1) ≤ ⨆ m : ℕ, F (2^(m+1)) := by
  have e : ∀ n : ℕ, F n = a + ω^v * (n : O) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [hs,ih,Nat.cast_succ,mul_add_one,add_assoc]
  simp only [e]
  exact (rep_approaches a v).2.ge

/-- Nested hierarchies whose inner index is read at larger points dominate the iterates
with the index at the outer point. -/
theorem hier_rep {g : Op} (hg : Good g) {V : O → O} (hV : Monotone V) (F : ℕ → Op)
    (h0 : F 0 = g) (hs : ∀ n x, F (n+1) x = Hier (F n) (ω^(V x)) x) (hF : ∀ n, Exp (F n))
    (s : O) : Hier g (ω^(V s + 1)) s ≤ ⨆ m : ℕ, F (2^(m+1)) s := by
  have claim : ∀ n : ℕ, LeFrom s (Hier g (ω^(V s) * (n : O))) (F n) := by
    intro n
    induction n with
    | zero => intro x _; rw [Nat.cast_zero,mul_zero,Hier_zero,h0]
    | succ n ih =>
      intro x hx
      rw [Nat.cast_succ,mul_add_one,← Hier_add hg.1,hs]
      exact (Hier_le_from (hier_good hg _) (hF n) ih (ω^(V s)) x hx).trans
        (Hier_idx_mono (hF n) x (opow_le_opow_right omega0_pos (hV hx)))
  have h1 := push (G := fun c => Hier g c s) (hier_normal hg.1 s)
    (y := fun m => ω^(V s) * ((2^(m+1) : ℕ) : O)) (power_approaches (V s)).2.ge
  exact h1.trans (Ordinal.iSup_le fun m => (claim _ s le_rfl).trans
    (Ordinal.le_iSup (fun m : ℕ => F (2^(m+1)) s) m))

/-- The same for nested iterations of a regular stem (marker leaves). -/
theorem it_rep {S : Transformer} (hG : TGood S) (hr : Raises S) (hR : TRefl S) {g : Op}
    (hg : Good g) {V : O → O} (hV : Monotone V) (F : ℕ → Op) (h0 : F 0 = g)
    (hs : ∀ n x, F (n+1) x = it S (ω^(V x)) (F n) x) (hF : ∀ n, Exp (F n)) (s : O) :
    it S (ω^(V s + 1)) g s ≤ ⨆ m : ℕ, F (2^(m+1)) s := by
  have claim : ∀ n : ℕ, LeFrom s (it S (ω^(V s) * (n : O)) g) (F n) := by
    intro n
    induction n with
    | zero => intro x _; rw [Nat.cast_zero,mul_zero,iter_zero,h0]
    | succ n ih =>
      intro x hx
      rw [Nat.cast_succ,mul_add_one,← iter_add hr hg.1,hs]
      exact (it_le_same hG hr hr (hR s) (it_good hG hr hg _) (hF n) ih (ω^(V s)) x hx).trans
        ((it_strict hr (hF n) x).monotone (opow_le_opow_right omega0_pos (hV hx)))
  have h1 := push (G := fun c => it S c g s) (iter_normal hr hg.1 s)
    (y := fun m => ω^(V s) * ((2^(m+1) : ℕ) : O)) (power_approaches (V s)).2.ge
  exact h1.trans (Ordinal.iSup_le fun m => (claim _ s le_rfl).trans
    (Ordinal.le_iSup (fun m : ℕ => F (2^(m+1)) s) m))

/-- The body leaf rules read the count pointwise: exact. -/
theorem body_leaf {S : Transformer} (hr : Raises S) {g : Op} (hg : Exp g) (s : O) (F : ℕ → O)
    (a v : O) (h0 : F 0 = a) (hs : ∀ n, F (n+1) = F n + ω^v) :
    it S (ω^(a + ω^(v+1))) g s ≤ ⨆ m : ℕ, it S (ω^(F (2^(m+1)))) g s :=
  push (G := fun x => it S (ω^x) g s) ((iter_normal hr hg s).comp (isNormal_opow one_lt_omega0))
    (node_sup F a v h0 hs)

/-! ### The limit relation -/

/-- `t` is at most the supremum of its children, zone by zone. -/
def LimLe : {z : Zone} → Term z → (ℕ → Term z) → Prop
  | .body, t, f => ∀ ρ g, Reg g → ∀ s, (ev t ρ).act g s ≤ ⨆ m : ℕ, (ev (f (m+1)) ρ).act g s
  | .forest, t, f => ∀ ρ y, (ev t ρ).op y ≤ ⨆ m : ℕ, (ev (f (m+1)) ρ).op y
  | .roots, t, f | .kids, t, f | .items, t, f =>
    ∀ ρ b, (ev t ρ).val b ≤ ⨆ m : ℕ, (ev (f (m+1)) ρ).val b

theorem rep_stem {i : Body} {k : Term Zone.body.under} (ρ : List O) :
    ∀ n, (ev (Term.rep (fun j : Body => Term.node j k) n i) ρ).stem = (ev i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem ρ n

theorem rep_stem_req {c : ℕ} {i : Body} {k : Items} (ρ : List O) :
    ∀ n, (ev (Term.rep (fun j : Body => Term.req c j k) n i) ρ).stem = (ev i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem_req ρ n

theorem rep_unit (i : Items) (l : Forest) (ρ : List O) (b : O) :
    ∀ n, (ev (Term.rep (fun j => .unit j l) n i) ρ).val b = (ev l ρ).op^[n] ((ev i ρ).val b)
  | 0 => rfl
  | n+1 => by
    rw [Term.rep_succ,Function.iterate_succ_apply',← rep_unit i l ρ b n]; rfl

/-- **The limit inequality, in every zone, for all frames.** -/
theorem lim_le {z : Zone} {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) : LimLe t f := by
  induction h with
  | @node z i k f _ ih =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      exact push (G := fun x => (ev i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih ρ 0)
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (ev i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih (ρ++[y]) 0)
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0))) (ih (ρ++[s]) 0)
  | @req z c i k f _ ih =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      exact push (G := fun x => (ev i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih ρ (look ρ c))
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (ev i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih (ρ++[y]) (look (ρ++[y]) c))
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)))
        (ih (ρ++[s]) (look (ρ++[s]) c))
  | @unit i l f _ ih =>
    intro ρ b
    exact ih ρ ((ev i ρ).val b)
  | @mark l b f _ ih =>
    intro ρ y
    exact ih ρ (ev l ρ).op ((inv_forest l).1 ρ) y
  | @deep b k f _ ih =>
    intro ρ g hg s
    have e : ∀ k' : Items, (ev (.copy b k') ρ).act g s =
        deepStem (incr k' ρ s) (ev b ρ).stem ((ev b ρ).val s) g s :=
      fun k' => Val.act_zero _ rfl g s
    simp only [e]
    exact deepStem_push (exps b ρ) _ hg.1.1 s
      (sub_push (fun m => exps (f (m+1)) (ρ++[s]) s) (ih (ρ++[s]) s))
  | @nodeLeaf z i k =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup (fun n => (ev (Term.rep (fun j => .node j k) n i) ρ).val b)
        ((ev i ρ).val b) ((ev k ρ).val 0) rfl (fun n => by rw [Term.rep_succ]; rfl))
      show (ev i ρ).val b + ω^((ev k ρ).val 0 + ω^(0:O)) = _
      rw [opow_zero]
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1 (V := fun x => (ev k (ρ++[x])).val 0)
        (fun x x' hx => cmono_node (inv_items k) ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (ev (Term.rep (fun j => .node j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.node j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (ev i ρ).op (ω^((ev k (ρ++[y])).val 0 + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (ev (Term.rep (fun j => .node j k) n i) ρ).val s)
        ((ev i ρ).val s) ((ev k (ρ++[s])).val 0) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (ev i ρ).stem (ω^((ev i ρ).val s + ω^((ev k (ρ++[s])).val 0 + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem]
  | @reqLeaf z c i k =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup
        (fun n => (ev (Term.rep (fun j => .req c j k) n i) ρ).val b)
        ((ev i ρ).val b) ((ev k ρ).val (look ρ c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl))
      show (ev i ρ).val b + ω^((ev k ρ).val (look ρ c) + ω^(0:O)) = _
      rw [opow_zero]
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1
        (V := fun x => (ev k (ρ++[x])).val (look (ρ++[x]) c))
        (fun x x' hx => cmono_req (inv_items k) c ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (ev (Term.rep (fun j => .req c j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.req c j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (ev i ρ).op (ω^((ev k (ρ++[y])).val (look (ρ++[y]) c) + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (ev (Term.rep (fun j => .req c j k) n i) ρ).val s)
        ((ev i ρ).val s) ((ev k (ρ++[s])).val (look (ρ++[s]) c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (ev i ρ).stem
          (ω^((ev i ρ).val s + ω^((ev k (ρ++[s])).val (look (ρ++[s]) c) + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem_req]
  | unitLeaf i l =>
    intro ρ b
    show Hier (ev l ρ).op (ω^(0:O)) ((ev i ρ).val b) ≤ _
    rw [opow_zero,Hier_one]
    simp only [rep_unit]
    exact (iter_facts ((inv_forest l).1 ρ).1.1 _).2.ge
  | markLeaf l b =>
    intro ρ y
    have h := it_rep ((inv_body b).1 ρ).2.2.1 (exps b ρ) ((inv_body b).refl ρ)
      ((inv_forest l).1 ρ).1 ((inv_body b).1 ρ).1
      (fun n => (ev (Term.rep (fun j => .mark j b) n l) ρ).op) rfl
      (fun n x => by rw [Term.rep_succ]; rfl)
      (fun n => exps (Term.rep (fun j => Term.mark j b) n l) ρ) y
    refine le_trans (le_of_eq ?_) h
    show it (ev b ρ).stem (ω^((ev b ρ).val y + ω^(0:O))) (ev l ρ).op y = _
    rw [opow_zero]
  | copyLeaf b k =>
    intro ρ g hg s
    exact ev_copyLeaf_ge b k ρ hg.1 s ((inv_body b).1 ρ).2.2.1 ((inv_body b).refl ρ)
      (fun _ hx => incr_monotone k ρ hx) (fun _ hx => ((inv_body b).1 ρ).1 hx)

/-! ### Consequences at the roots -/

/-- **The limit inequality for `ev` on root limits** (the hypothesis of
`gain_two_ge_of_lim`), without any scoping hypothesis. -/
theorem ev_lim_le (t : Roots) (f : ℕ → Roots) (h : Term.Lim t f) :
    (ev t []).val 0 ≤ ⨆ m : ℕ, (ev (f (m+1)) []).val 0 :=
  lim_le h [] 0

/-- `ev` is sub-lawful on all scoped root terms. -/
theorem ev_subLawful : SubLawful (fun t => t.Ok Top 0) (fun t => (ev t []).val 0) :=
  ev_subLawful_of_lim fun t f _ h => ev_lim_le t f h

/-- **The A-R994 value of every scoped root term is a lower bound for its rank.** -/
theorem ev_le_rank (t : Roots) (ht : t.Ok Top 0) {α : O} (h : HasRankRaw t.rows α) :
    (ev t []).val 0 ≤ α :=
  t.rank_ge ev_subLawful ht ht h

/-- **Gain 2 is at least `ω^ω^(deepStem S Δ 0 OM 0)`.** -/
theorem gain_two_ge : ω^ω^(deepStem smallVeblenOrdinal Delta 0 OM 0) ≤ BOCutSeries.gain 2 :=
  gain_two_ge_of_lim fun t f _ h => ev_lim_le t f h

/-- **`L(1) < gain 2`**, now through the A-R994 formula. -/
theorem long_lt_gain_two : longMinimum 1 < BOCutSeries.gain 2 :=
  long_lt_ev_blockRoot.trans_le (ev_blockRoot.symm ▸ gain_two_ge)

/-- At the copy-leaf instance `t0` the formula is strictly below the rank. -/
theorem t0_ev_lt_rank {α : O} (h : HasRankRaw t0.rows α) : (ev t0 []).val 0 < α :=
  t0_rank_gt ev_subLawful t0_ok h

end LogicUnity.CrossRepo.DeepRequestsLimit

#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.lim_le
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.ev_lim_le
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.ev_le_rank
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.gain_two_ge
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.long_lt_gain_two
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.t0_ev_lt_rank
