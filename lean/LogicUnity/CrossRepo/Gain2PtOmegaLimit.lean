import LogicUnity.CrossRepo.Gain2PtOmegaMove

/-! **The limit inequality of `evq`, and `evq ≤ rank`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

`lim_le`: for every limit `Lim t f`, in every zone and for all frames, the `evq` value of
`t` is at most the supremum of the values of its children `f (m+1)`; in the Items zone
the same holds for the extra readings. Beyond A-R1002's proof:

* lists, congruence (`node`, `req`): the trailing count `ω^v` is continuous in `v`, and
  `pdeep` is continuous in the trailing count (`pdeep_push`);
* lists, leaf rules (`nodeLeaf`, `reqLeaf`): the parent `i + ω^(v+1)` is read as
  `ω^(v+1)` trailing chains over `i`; child `n` is `i + ω^v·n`, a head whose list has
  prefix `i + ω^v·(n-1)`, read **recursively** (`rep_exq`): `ω^v·n` trailing chains are at
  most `ω^v` trailing chains of `ω^v·(n-1)` trailing chains (`pdeep_add`), and the base
  of the child's chains is the full reading of its prefix, which dominates those;
* bodies, `copyLeaf`: the parent's extra reading `pdeep 1 (hq k)` is the supremum of the
  finite per-point chains of `hq k`-heads, which are exactly the children's stems
  (`rep_copy_stem`), and the plain part is A-R1002's `copyLeaf_ge`.

Consequences: `evq_subLawful` and **`evq_le_rank`**. -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaValue

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer iter_zero iter_one iter_succ iter_limit
  iter_normal iter_add rep_approaches power_approaches)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem pchain
  pchain_succ pchain_raises pStem_raises)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form Top SubLawful)
open LogicUnity.CrossRepo.DeepRequestsBound (Good TGood TLe LeFrom TRefl deepStem_le
  pStem_good pStem_trefl pchain_regular copyLeaf_ge)
open LogicUnity.CrossRepo.DeepRequestsLimit (FLe FLe.refl PInv FInv BInv BInv.refl Reg TReg
  sub_mono cmono_node cmono_req push hier_normal deepStem_push sub_push node_sup hier_rep it_rep
  body_leaf)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep

private abbrev O := Ordinal.{0}

/-! ### Transitivity -/

theorem tle_trans {σ : O} {T₁ T₂ T₃ : Transformer} (h₁ : TLe σ T₁ T₂) (h₂ : TLe σ T₂ T₃) :
    TLe σ T₁ T₃ := fun g h hg hh gh x hx =>
  (h₁ g g hg hg.1 (fun _ _ => le_rfl) x hx).trans (h₂ g h hg hh gh x hx)

theorem mle_trans {σ : O} {M₁ M₂ M₃ : Map} (h₁ : MLe σ M₁ M₂) (h₂ : MLe σ M₂ M₃) : MLe σ M₁ M₃ :=
  fun Y Y' V V' hY hY' hV hV' le VV =>
    tle_trans (h₁ Y Y V V hY hY hV hV (hY.2.2.1 σ) (fun _ => le_rfl))
      (h₂ Y Y' V V' hY hY' hV hV' le VV)

/-- A fixed trailing count below a point-read one, from the threshold. -/
theorem pdeep_pv_le {σ τ : O} {C : O → O} {B B' : Map} (hB : RMap B) (hB' : RMap B')
    (le : MLe σ B B') (hτ : ∀ x, σ ≤ x → τ ≤ C x) : MLe σ (pdeep τ B) (pv C B') :=
  fun Y Y' V V' hY hY' hV hV' leY VV g h hg hh gh x hx =>
    pdeep_le hB hB' le (hτ x hx) Y Y' V V' hY hY' hV hV' leY VV g h hg hh gh x hx

theorem exq_le_hq (j : Items) (ρ : List O) (σ : O) : MLe σ (exq j ρ) (hq j ρ) :=
  fun Y Y' V V' hY hY' hV hV' le VV =>
    hd_ge_right (((inv_x j).1 ρ).le σ Y Y' V V' hY hY' hV hV' le VV)

/-! ### List leaves: repeated prefixes -/

/-- **Child `n` of a list leaf dominates `C s · n` trailing chains over the prefix.** -/
theorem rep_exq (i : Items) (ρ : List O) (step : Items → Items) {C : O → O} (hC : Monotone C)
    (hstep : ∀ j, exq (step j) ρ = pv C (hq j ρ)) (s : O) :
    ∀ n : ℕ, MLe s (pdeep (C s * ((n+1 : ℕ) : O)) (hq i ρ)) (exq (Term.rep step (n+1) i) ρ)
  | 0 => by
    rw [Term.rep_succ, Term.rep_zero, hstep, Nat.zero_add, Nat.cast_one, mul_one]
    exact pdeep_pv_le (hq_reg i ρ) (hq_reg i ρ) ((hq_reg i ρ).le s) (fun x hx => hC hx)
  | n+1 => by
    have ih := rep_exq i ρ step hC hstep s n
    rw [Term.rep_succ (n := n+1), hstep]
    have e : C s * (((n+1)+1 : ℕ) : O) = C s * ((n+1 : ℕ) : O) + C s := by
      rw [Nat.cast_succ (n+1), mul_add_one]
    rw [e]
    have hA := pdeep_rmap (hq_reg i ρ) (C s * ((n+1 : ℕ) : O))
    refine mle_trans (pdeep_add (hq_reg i ρ) _ s (C s)) ?_
    exact pdeep_pv_le hA (hq_reg _ ρ) (mle_trans ih (exq_le_hq _ ρ s)) (fun x hx => hC hx)

theorem rep_exq_pos (i : Items) (ρ : List O) (step : Items → Items) {C : O → O} (hC : Monotone C)
    (hstep : ∀ j, exq (step j) ρ = pv C (hq j ρ)) (s : O) {n : ℕ} (hn : 0 < n) :
    MLe s (pdeep (C s * (n : O)) (hq i ρ)) (exq (Term.rep step n i) ρ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact rep_exq i ρ step hC hstep s m

/-- The list-leaf law for the extra reading. -/
theorem leaf_exq (i : Items) (ρ : List O) (step : Items → Items) {C : O → O} (hC : Monotone C)
    (hstep : ∀ j, exq (step j) ρ = pv C (hq j ρ)) {Y : Transformer} {V : O → O} (hY : RS Y)
    (hV : Monotone V) {g : Op} (hg : Good g) (s : O) {v : O} (hv : C s = ω^v) :
    pdeep (ω^(v+1)) (hq i ρ) Y V g s ≤ ⨆ m : ℕ, exq (Term.rep step (2^(m+1)) i) ρ Y V g s := by
  refine (pdeep_push (hq_reg i ρ) hY hV hg.1 s (power_approaches v).2.ge).trans
    (Ordinal.iSup_le fun m => ?_)
  have h := rep_exq_pos i ρ step hC hstep s (n := 2^(m+1)) (Nat.pos_of_ne_zero (by positivity))
    Y Y V V hY hY hV hV (hY.2.2.1 s) (fun _ => le_rfl) g g hg hg.1 (fun _ _ => le_rfl) s le_rfl
  rw [hv] at h
  exact h.trans (Ordinal.le_iSup (fun m : ℕ => exq (Term.rep step (2^(m+1)) i) ρ Y V g s) m)

/-! ### Copy leaves -/

theorem incq_leaf (k : Items) (ρ : List O) (s : O) :
    incq (.node k .nil) ρ s = incq k ρ s + 1 := by
  have h := exps k (ρ++[s]) s
  change ((evq k (ρ++[s])).val s + ω^(0 : O)) - s = (evq k (ρ++[s])).val s - s + 1
  rw [opow_zero]
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h]
  rw [add_assoc,Ordinal.add_sub_cancel]

theorem rep_copy_val (b : Body) (k : Items) (ρ : List O) (n : ℕ) :
    (evq (Term.rep (fun x => .copy x k) (n+1) b) ρ).val = fun _ => 0 := by
  rw [Term.rep_succ]; rfl

/-- The stems of the copy-leaf children are the finite chains of `hq k`-heads. -/
theorem rep_copy_stem (b : Body) (k : Items) (ρ : List O) : ∀ n : ℕ,
    (evq (Term.rep (fun x => .copy x k) (n+1) b) ρ).stem =
      (fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val)
  | 0 => rfl
  | n+1 => by
    rw [Term.rep_succ (n := n+1), copy_stem, rep_copy_stem b k ρ n, rep_copy_val b k ρ n,
      Function.iterate_succ_apply']

/-- The plain chains are below the chains of full heads. -/
theorem pchain_le_iter (b : Body) (k : Items) (ρ : List O) (σ : O) : ∀ n,
    TLe σ (pchain (incq k ρ) (evq b ρ).stem (evq b ρ).val n)
      ((fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val))
  | 0 => hd_ge_left (rs_stem b ρ) (rs_stem b ρ) ((rs_stem b ρ).2.2.1 σ) (fun _ => le_rfl)
  | n+1 => by
    rw [pchain_succ, Function.iterate_succ_apply']
    have hb := inv_body b
    have r := iter_rs (hq_reg k ρ) (rs_stem b ρ) (hb.1 ρ).1 n
    have pr := pchain_regular (hb.1 ρ).2.2.1 (exps b ρ) (hb.refl ρ) (incq_monotone k ρ) (hb.1 ρ).1 n
    have rr : RS (pchain (incq k ρ) (evq b ρ).stem (evq b ρ).val n) :=
      ⟨pchain_raises _ (exps b ρ) _ n, pr.1, pr.2,
        LogicUnity.CrossRepo.Gain2PtRankValue.pchain_reg (hb.1 ρ).2.2.2 (hb.1 ρ).2.2.1 (exps b ρ)
          (hb.refl ρ) (incq_monotone k ρ) (hb.1 ρ).1 n⟩
    exact hd_ge_left rr r (pchain_le_iter b k ρ σ n) (fun _ => le_rfl)

theorem iter_hq_mono (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Exp g) (s : O) :
    Monotone (fun n => (fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val) g s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have r := iter_rs (hq_reg k ρ) (rs_stem b ρ) ((inv_body b).1 ρ).1 n
  change (fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val) g s ≤
    (fun X => hq k ρ X (fun _ => 0))^[n+1] (hq k ρ (evq b ρ).stem (evq b ρ).val) g s
  rw [Function.iterate_succ_apply']
  exact ((hq_reg k ρ).dom _ r g hg s).le

/-- **The copy-leaf law of `evq`.** -/
theorem copyLeaf_le (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Reg g) (s : O) :
    (evq (.copy b (.node k .nil)) ρ).act g s ≤
      ⨆ m : ℕ, (evq (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
  have hb := inv_body b
  have kid : ∀ n : ℕ, (fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val) g s ≤
      ⨆ m : ℕ, (evq (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
    intro n
    have le : n ≤ 2^(n+1)-1 := by have := Nat.lt_two_pow_self (n := n+1); omega
    have e : 2^(n+1) = (2^(n+1)-1)+1 := by have := Nat.one_le_two_pow (n := n+1); omega
    have h2 : (evq (Term.rep (fun x => .copy x k) (2^(n+1)) b) ρ).act g s =
        (fun X => hq k ρ X (fun _ => 0))^[2^(n+1)-1] (hq k ρ (evq b ρ).stem (evq b ρ).val) g s := by
      conv_lhs => rw [e]
      rw [Val.act_zero _ (rep_copy_val b k ρ _), rep_copy_stem]
    exact (iter_hq_mono b k ρ hg.1.1 s le).trans (h2.symm.le.trans
      (Ordinal.le_iSup (fun m : ℕ => (evq (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s) n))
  rw [copy_act]
  refine max_le ?_ ?_
  · change deepStem (incq (.node k .nil) ρ s) _ _ g s ≤ _
    rw [incq_leaf]
    refine (copyLeaf_ge (hb.1 ρ).2.2.1 (exps b ρ) (hb.refl ρ s) hg.1
      (fun _ hx => incq_monotone k ρ hx) (fun _ hx => (hb.1 ρ).1 hx)).trans
      (Ordinal.iSup_le fun m => ?_)
    exact (pchain_le_iter b k ρ s _ g g hg.1 hg.1.1 (fun _ _ => le_rfl) s le_rfl).trans (kid _)
  · change pdeep (ω^((0 : O))) (hq k ρ) (evq b ρ).stem (evq b ρ).val g s ≤ _
    rw [opow_zero, ← zero_add (1 : O), pdeep_succ]
    refine Ordinal.iSup_le fun n => ?_
    have e : pit 0 (hq k ρ) (evq b ρ).stem (evq b ρ).val n =
        (fun X => hq k ρ X (fun _ => 0))^[n] (hq k ρ (evq b ρ).stem (evq b ρ).val) := by
      simp only [pit, pdeep_zero]
    rw [e]; exact kid n

/-! ### The limit relation -/

def LimLe : {z : Zone} → Term z → (ℕ → Term z) → Prop
  | .body, t, f => ∀ ρ g, Reg g → ∀ s, (evq t ρ).act g s ≤ ⨆ m : ℕ, (evq (f (m+1)) ρ).act g s
  | .forest, t, f => ∀ ρ y, (evq t ρ).op y ≤ ⨆ m : ℕ, (evq (f (m+1)) ρ).op y
  | .items, t, f => (∀ ρ b, (evq t ρ).val b ≤ ⨆ m : ℕ, (evq (f (m+1)) ρ).val b) ∧
      ∀ ρ Y V, RS Y → Monotone V → ∀ g, Good g → ∀ s,
        exq t ρ Y V g s ≤ ⨆ m : ℕ, exq (f (m+1)) ρ Y V g s
  | .roots, t, f | .kids, t, f => ∀ ρ b, (evq t ρ).val b ≤ ⨆ m : ℕ, (evq (f (m+1)) ρ).val b

theorem rep_stem {i : Body} {k : Term Zone.body.under} (ρ : List O) :
    ∀ n, (evq (Term.rep (fun j : Body => Term.node j k) n i) ρ).stem = (evq i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem ρ n

theorem rep_stem_req {c : ℕ} {i : Body} {k : Items} (ρ : List O) :
    ∀ n, (evq (Term.rep (fun j : Body => Term.req c j k) n i) ρ).stem = (evq i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem_req ρ n

theorem rep_unit (i : Items) (l : Forest) (ρ : List O) (b : O) :
    ∀ n, (evq (Term.rep (fun j => .unit j l) n i) ρ).val b = (evq l ρ).op^[n] ((evq i ρ).val b)
  | 0 => rfl
  | n+1 => by
    rw [Term.rep_succ,Function.iterate_succ_apply',← rep_unit i l ρ b n]; rfl

theorem pdeep_trail_push (i : Items) (ρ : List O) {Y : Transformer} {V : O → O} (hY : RS Y)
    (hV : Monotone V) {g : Op} (hg : Good g) (s : O) {v : O} {w : ℕ → O} (h : v ≤ ⨆ m, w m) :
    pdeep (ω^v) (hq i ρ) Y V g s ≤ ⨆ m, pdeep (ω^(w m)) (hq i ρ) Y V g s :=
  pdeep_push (hq_reg i ρ) hY hV hg.1 s (push (isNormal_opow one_lt_omega0) h)

/-- **The limit inequality of `evq`, in every zone, for all frames.** -/
theorem lim_le {z : Zone} {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) : LimLe t f := by
  induction h with
  | @node z i k f _ ih =>
    cases z with
    | roots =>
      intro ρ b
      exact push (G := fun x => (evq i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih ρ 0)
    | kids =>
      intro ρ b
      exact push (G := fun x => (evq i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih.1 ρ 0)
    | items =>
      refine ⟨fun ρ b => ?_, fun ρ Y V hY hV g hg s => ?_⟩
      · exact push (G := fun x => (evq i ρ).val b + ω^x)
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih.1 ρ 0)
      · exact pdeep_trail_push i ρ hY hV hg s (ih.1 (ρ++[s]) 0)
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (evq i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih.1 (ρ++[y]) 0)
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (evq i ρ).stem (ω^((evq i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0))) (ih.1 (ρ++[s]) 0)
  | @req z c i k f _ ih =>
    cases z with
    | roots | kids =>
      intro ρ b
      exact push (G := fun x => (evq i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih.1 ρ (look ρ c))
    | items =>
      refine ⟨fun ρ b => ?_, fun ρ Y V hY hV g hg s => ?_⟩
      · exact push (G := fun x => (evq i ρ).val b + ω^x)
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih.1 ρ (look ρ c))
      · exact pdeep_trail_push i ρ hY hV hg s (ih.1 (ρ++[s]) (look (ρ++[s]) c))
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (evq i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih.1 (ρ++[y]) (look (ρ++[y]) c))
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (evq i ρ).stem (ω^((evq i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)))
        (ih.1 (ρ++[s]) (look (ρ++[s]) c))
  | @unit i l f _ ih =>
    exact ⟨fun ρ b => ih ρ ((evq i ρ).val b), fun _ _ _ _ _ _ _ _ => zero_le⟩
  | @mark l b f _ ih =>
    intro ρ y
    exact ih ρ (evq l ρ).op ((inv_forest l).1 ρ) y
  | @deep b k f hl ih =>
    intro ρ g hg s
    simp only [copy_act]
    have e1 : pStem (incq k ρ) (evq b ρ).stem (evq b ρ).val g s ≤
        ⨆ m : ℕ, pStem (incq (f (m+1)) ρ) (evq b ρ).stem (evq b ρ).val g s :=
      deepStem_push (exps b ρ) _ hg.1.1 s
        (sub_push (fun m => exps (f (m+1)) (ρ++[s]) s) (ih.1 (ρ++[s]) s))
    have e2 := ih.2 ρ _ _ (rs_stem b ρ) ((inv_body b).1 ρ).1 g hg.1 s
    refine max_le (e1.trans (Ordinal.iSup_le fun m => ?_)) (e2.trans (Ordinal.iSup_le fun m => ?_))
    · exact (le_max_left _ _).trans (Ordinal.le_iSup (fun m : ℕ =>
        hq (f (m+1)) ρ (evq b ρ).stem (evq b ρ).val g s) m)
    · exact (le_max_right _ _).trans (Ordinal.le_iSup (fun m : ℕ =>
        hq (f (m+1)) ρ (evq b ρ).stem (evq b ρ).val g s) m)
  | @nodeLeaf z i k =>
    cases z with
    | roots | kids =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup (fun n => (evq (Term.rep (fun j => .node j k) n i) ρ).val b)
        ((evq i ρ).val b) ((evq k ρ).val 0) rfl (fun n => by rw [Term.rep_succ]; rfl))
      show (evq i ρ).val b + ω^((evq k ρ).val 0 + ω^(0:O)) = _
      rw [opow_zero]
    | items =>
      refine ⟨fun ρ b => ?_, fun ρ Y V hY hV g hg s => ?_⟩
      · refine le_trans (le_of_eq ?_) (node_sup
          (fun n => (evq (Term.rep (fun j => .node j k) n i) ρ).val b)
          ((evq i ρ).val b) ((evq k ρ).val 0) rfl (fun n => by rw [Term.rep_succ]; rfl))
        show (evq i ρ).val b + ω^((evq k ρ).val 0 + ω^(0:O)) = _
        rw [opow_zero]
      · change pdeep (ω^((evq k (ρ++[s])).val 0 + ω^(0:O))) (hq i ρ) Y V g s ≤ _
        rw [opow_zero]
        exact leaf_exq i ρ (fun j => .node j k)
          (fun x y hxy => opow_le_opow_right omega0_pos (cmono_node (inv_items k) ρ ρ x y (FLe.refl ρ) hxy))
          (fun j => rfl) hY hV hg s rfl
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1 (V := fun x => (evq k (ρ++[x])).val 0)
        (fun x x' hx => cmono_node (inv_items k) ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (evq (Term.rep (fun j => .node j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.node j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (evq i ρ).op (ω^((evq k (ρ++[y])).val 0 + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (evq (Term.rep (fun j => .node j k) n i) ρ).val s)
        ((evq i ρ).val s) ((evq k (ρ++[s])).val 0) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (evq i ρ).stem (ω^((evq i ρ).val s + ω^((evq k (ρ++[s])).val 0 + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem]
  | @reqLeaf z c i k =>
    cases z with
    | roots | kids =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup
        (fun n => (evq (Term.rep (fun j => .req c j k) n i) ρ).val b)
        ((evq i ρ).val b) ((evq k ρ).val (look ρ c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl))
      show (evq i ρ).val b + ω^((evq k ρ).val (look ρ c) + ω^(0:O)) = _
      rw [opow_zero]
    | items =>
      refine ⟨fun ρ b => ?_, fun ρ Y V hY hV g hg s => ?_⟩
      · refine le_trans (le_of_eq ?_) (node_sup
          (fun n => (evq (Term.rep (fun j => .req c j k) n i) ρ).val b)
          ((evq i ρ).val b) ((evq k ρ).val (look ρ c)) rfl
          (fun n => by rw [Term.rep_succ]; rfl))
        show (evq i ρ).val b + ω^((evq k ρ).val (look ρ c) + ω^(0:O)) = _
        rw [opow_zero]
      · change pdeep (ω^((evq k (ρ++[s])).val (look (ρ++[s]) c) + ω^(0:O))) (hq i ρ) Y V g s ≤ _
        rw [opow_zero]
        exact leaf_exq i ρ (fun j => .req c j k)
          (fun x y hxy => opow_le_opow_right omega0_pos
            (cmono_req (inv_items k) c ρ ρ x y (FLe.refl ρ) hxy))
          (fun j => rfl) hY hV hg s rfl
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1
        (V := fun x => (evq k (ρ++[x])).val (look (ρ++[x]) c))
        (fun x x' hx => cmono_req (inv_items k) c ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (evq (Term.rep (fun j => .req c j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.req c j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (evq i ρ).op (ω^((evq k (ρ++[y])).val (look (ρ++[y]) c) + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (evq (Term.rep (fun j => .req c j k) n i) ρ).val s)
        ((evq i ρ).val s) ((evq k (ρ++[s])).val (look (ρ++[s]) c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (evq i ρ).stem
          (ω^((evq i ρ).val s + ω^((evq k (ρ++[s])).val (look (ρ++[s]) c) + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem_req]
  | unitLeaf i l =>
    refine ⟨fun ρ b => ?_, fun _ _ _ _ _ _ _ _ => zero_le⟩
    show Hier (evq l ρ).op (ω^(0:O)) ((evq i ρ).val b) ≤ _
    rw [opow_zero,LogicUnity.TrackA.Hier_one]
    simp only [rep_unit]
    exact (LogicUnity.TrackA.iter_facts ((inv_forest l).1 ρ).1.1 _).2.ge
  | markLeaf l b =>
    intro ρ y
    have h := it_rep ((inv_body b).1 ρ).2.2.1 (exps b ρ) ((inv_body b).refl ρ)
      ((inv_forest l).1 ρ).1 ((inv_body b).1 ρ).1
      (fun n => (evq (Term.rep (fun j => .mark j b) n l) ρ).op) rfl
      (fun n x => by rw [Term.rep_succ]; rfl)
      (fun n => exps (Term.rep (fun j => Term.mark j b) n l) ρ) y
    refine le_trans (le_of_eq ?_) h
    show it (evq b ρ).stem (ω^((evq b ρ).val y + ω^(0:O))) (evq l ρ).op y = _
    rw [opow_zero]
  | copyLeaf b k =>
    intro ρ g hg s
    exact copyLeaf_le b k ρ hg s

/-! ### Consequences at the roots -/

theorem evq_leaf (i : Roots) : (evq (.node i .nil) []).val 0 = (evq i []).val 0 + 1 := by
  change (evq i []).val 0 + ω^(0:O) = _
  rw [opow_zero]

/-- **`evq` is sub-lawful on all scoped root terms.** -/
theorem evq_subLawful : SubLawful (fun t => t.Ok Top 0) (fun t => (evq t []).val 0) where
  move_mem _ _ ht h _ := h.ok DeepRequests.Ctx.root ht
  lim_mem _ _ ht h _ m := h.ok ht m
  leaf_mem _ h := h.1
  nil := rfl
  leaf i _ _ := (evq_leaf i).le
  move _ _ _ h ht := evq_move_root h ht
  lim _ _ _ h _ := lim_le h [] 0

/-- **The `evq` value of every scoped root term is a lower bound for its rank.** -/
theorem evq_le_rank (t : Roots) (ht : t.Ok Top 0) {α : O} (h : HasRankRaw t.rows α) :
    (evq t []).val 0 ≤ α :=
  t.rank_ge evq_subLawful ht ht h

end LogicUnity.CrossRepo.Gain2PtOmegaValue

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.rep_exq
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.copyLeaf_le
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.lim_le
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.evq_subLawful
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.evq_le_rank
