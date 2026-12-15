import LogicUnity.CrossRepo.Gain2PtRankInv

/-! **The limit inequality of `evp`, and `evp ≤ rank`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTRANK-draft.md`).

`lim_le`: for every limit `Lim t f` of the request grammar, in every zone and for all frame
stacks, the `evp` value of `t` is at most the supremum of the values of its children
`f (m+1)`. The proof of A-R1002's `DeepRequestsLimit.lim_le` carries over; the copy
clause needs two more facts:

* `Lim.pfx_grow`: a limit in a list only lengthens its prefix (`nodeLeaf`, `reqLeaf`) or
  keeps it, so the per-point reading of the head does not drop (`pre_le`);
* `copyLeaf`: at `copy b (node k nil)` the prefix is `k`, and the per-point reading
  `ptStem (incr k)` is the exact supremum of the chains `pchain (2^(m+1)-1)`, which the
  children `rep (copy · k) (2^(m+1)) b` dominate (`rep_copy_ge`).

Consequences: `evp_subLawful` and **`evp_le_rank`** (every scoped root term: `evp ≤` its
rank). -/
namespace LogicUnity.CrossRepo.Gain2PtRankValue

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
open LogicUnity.CrossRepo.Gain2HeadCountOmega (ptStem ptStem_copyLeaf le_ptStem)

private abbrev O := Ordinal.{0}

/-! ### Prefixes under limits -/

theorem lim_nil {z : Zone} {f : ℕ → Term z} : ¬ Term.Lim (.nil : Term z) f := fun h => by
  cases h

theorem rep_node_val (i : Items) (k : Items) (ρ : List O) (x : O) :
    ∀ n, (evp i ρ).val x ≤ (evp (Term.rep (fun j : Items => Term.node j k) n i) ρ).val x
  | 0 => le_rfl
  | n+1 => by
    rw [Term.rep_succ]
    exact (rep_node_val i k ρ x n).trans (le_self_add (a := (evp (Term.rep (fun j : Items => Term.node j k) n i) ρ).val x))

theorem rep_req_val (c : ℕ) (i : Items) (k : Items) (ρ : List O) (x : O) :
    ∀ n, (evp i ρ).val x ≤ (evp (Term.rep (fun j : Items => Term.req c j k) n i) ρ).val x
  | 0 => le_rfl
  | n+1 => by
    rw [Term.rep_succ]
    exact (rep_req_val c i k ρ x n).trans (le_self_add (a := (evp (Term.rep (fun j : Items => Term.req c j k) n i) ρ).val x))

theorem two_pow_eq (m : ℕ) : 2^m = (2^m - 1) + 1 := by
  have := Nat.one_le_two_pow (n := m); omega

/-- **A limit in a list only lengthens its prefix.** -/
theorem Lim.pfx_grow {k : Items} {f : ℕ → Items} (h : Term.Lim k f) {i : Items}
    (hi : pfx k = some i) (m : ℕ) :
    ∃ j, pfx (f m) = some j ∧ ∀ ρ x, (evp i ρ).val x ≤ (evp j ρ).val x := by
  cases h with
  | node _ => exact ⟨i, hi, fun _ _ => le_rfl⟩
  | req _ => exact ⟨i, hi, fun _ _ => le_rfl⟩
  | unit hl =>
    rename_i i' l f0
    cases l with
    | nil => exact absurd hl lim_nil
    | _ => exact absurd hi (by simp [pfx])
  | nodeLeaf i' k0 =>
    cases (Option.some.inj hi)
    refine ⟨Term.rep (fun j : Items => Term.node j k0) (2^m - 1) i, ?_, fun ρ x => rep_node_val i k0 ρ x _⟩
    dsimp only
    rw [two_pow_eq m, Term.rep_succ, Nat.add_sub_cancel]; rfl
  | reqLeaf c i' k0 =>
    cases (Option.some.inj hi)
    refine ⟨Term.rep (fun j : Items => Term.req c j k0) (2^m - 1) i, ?_, fun ρ x => rep_req_val c i k0 ρ x _⟩
    dsimp only
    rw [two_pow_eq m, Term.rep_succ, Nat.add_sub_cancel]; rfl
  | unitLeaf i' l => exact absurd hi (by simp [pfx])

/-- The per-point reading of a copy head does not drop along a limit in its list. -/
theorem pre_le {k : Items} {f : ℕ → Items} (h : Term.Lim k f) (ρ : List O) {S : Transformer}
    {V : O → O} (hS : TGood S) (hr : Raises S) (hR : TRefl S) (hV : Monotone V) {g : Op}
    (hg : Good g) (s : O) (m : ℕ) :
    preStem (preA k ρ) S V g s ≤ preStem (preA (f m) ρ) S V g s := by
  rcases hk : pfx k with _ | i
  · rw [preA, hk]; exact zero_le
  · obtain ⟨j, hj, hv⟩ := Lim.pfx_grow h hk m
    rw [preA, preA, hk, hj]
    exact ptStem_le hS hr hr hR (incrp_monotone i ρ) hV (hR s)
      (fun x => sub_mono (hv (ρ++[x]) x) x) (fun _ => le_rfl) g g hg hg.1 (fun _ _ => le_rfl) s le_rfl

/-! ### Copy-leaf children -/

theorem incrp_leaf (k : Items) (ρ : List O) (s : O) :
    incrp (.node k .nil) ρ s = incrp k ρ s + 1 := by
  have h := exps k (ρ++[s]) s
  change ((evp k (ρ++[s])).val s + ω^(0 : O)) - s = (evp k (ρ++[s])).val s - s + 1
  rw [opow_zero]
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h]
  rw [add_assoc,Ordinal.add_sub_cancel]

theorem rep_copy_val (b : Body) (k : Items) (ρ : List O) (n : ℕ) :
    (evp (Term.rep (fun x => .copy x k) (n+1) b) ρ).val = fun _ => 0 := by
  rw [Term.rep_succ]; exact copy_val _ _ _

/-- **The children of a copy-leaf head dominate the point-dependent chains.** -/
theorem rep_copy_ge (b : Body) (k : Items) (ρ : List O) :
    ∀ n σ, TLe σ (pchain (incrp k ρ) (evp b ρ).stem (evp b ρ).val n)
      (evp (Term.rep (fun x => .copy x k) (n+1) b) ρ).stem
  | 0, σ => by
    rw [Term.rep_succ, Term.rep_zero, copy_stem]
    exact mx_ge_left _ (pStem_trefl _ _ ((inv_body b).1 ρ).2.2.1 (exps b ρ) ((inv_body b).refl ρ) σ)
  | n+1, σ => by
    have ih := rep_copy_ge b k ρ n σ
    have hr' := exps (Term.rep (fun x => Term.copy x k) (n+1) b) ρ
    rw [Term.rep_succ (n := n+1), copy_stem, rep_copy_val b k ρ n, pchain_succ]
    refine mx_ge_left _ (fun g h hg hh gh x hx => ?_)
    have hb := inv_body b
    exact deepStem_le le_rfl (pchain_regular (hb.1 ρ).2.2.1 (exps b ρ) (hb.refl ρ)
      (incrp_monotone k ρ) (hb.1 ρ).1 n).1 (pchain_raises _ (exps b ρ) _ n) hr' ih le_rfl
      g h hg hh gh x hx

/-- **The copy-leaf law of `evp`.** -/
theorem copyLeaf_le (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Reg g) (s : O) :
    (evp (.copy b (.node k .nil)) ρ).act g s ≤
      ⨆ m : ℕ, (evp (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
  have hb := inv_body b
  have hS := (hb.1 ρ).2.2.1
  have hr := exps b ρ
  have hR := hb.refl ρ
  have hA := incrp_monotone k ρ
  have hV := (hb.1 ρ).1
  have kids : (⨆ m : ℕ, pchain (incrp k ρ) (evp b ρ).stem (evp b ρ).val (2^(m+1)-1) g s) ≤
      ⨆ m : ℕ, (evp (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
    refine Ordinal.iSup_le fun m => ?_
    have e : 2^(m+1) = (2^(m+1)-1)+1 := two_pow_eq (m+1)
    have h1 := rep_copy_ge b k ρ (2^(m+1)-1) s g g hg.1 hg.1.1 (fun _ _ => le_rfl) s le_rfl
    refine h1.trans (le_trans (le_of_eq ?_)
      (Ordinal.le_iSup (fun m : ℕ => (evp (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s) m))
    conv_rhs => rw [e]
    rw [Val.act_zero _ (rep_copy_val b k ρ _)]
  rw [copy_act]
  change max _ (ptStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val g s) ≤ _
  refine max_le ?_ ((ptStem_copyLeaf _ hr _ hg.1.1 s).symm.le.trans kids)
  change deepStem (incrp (.node k .nil) ρ s) _ _ g s ≤ _
  rw [incrp_leaf]
  exact (copyLeaf_ge hS hr (hR s) hg.1 (fun _ hx => hA hx) (fun _ hx => hV hx)).trans kids

/-! ### The limit relation -/

def LimLe : {z : Zone} → Term z → (ℕ → Term z) → Prop
  | .body, t, f => ∀ ρ g, Reg g → ∀ s, (evp t ρ).act g s ≤ ⨆ m : ℕ, (evp (f (m+1)) ρ).act g s
  | .forest, t, f => ∀ ρ y, (evp t ρ).op y ≤ ⨆ m : ℕ, (evp (f (m+1)) ρ).op y
  | .roots, t, f | .kids, t, f | .items, t, f =>
    ∀ ρ b, (evp t ρ).val b ≤ ⨆ m : ℕ, (evp (f (m+1)) ρ).val b

theorem rep_stem {i : Body} {k : Term Zone.body.under} (ρ : List O) :
    ∀ n, (evp (Term.rep (fun j : Body => Term.node j k) n i) ρ).stem = (evp i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem ρ n

theorem rep_stem_req {c : ℕ} {i : Body} {k : Items} (ρ : List O) :
    ∀ n, (evp (Term.rep (fun j : Body => Term.req c j k) n i) ρ).stem = (evp i ρ).stem
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ]; exact rep_stem_req ρ n

theorem rep_unit (i : Items) (l : Forest) (ρ : List O) (b : O) :
    ∀ n, (evp (Term.rep (fun j => .unit j l) n i) ρ).val b = (evp l ρ).op^[n] ((evp i ρ).val b)
  | 0 => rfl
  | n+1 => by
    rw [Term.rep_succ,Function.iterate_succ_apply',← rep_unit i l ρ b n]; rfl

/-- **The limit inequality of `evp`, in every zone, for all frames.** -/
theorem lim_le {z : Zone} {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) : LimLe t f := by
  induction h with
  | @node z i k f _ ih =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      exact push (G := fun x => (evp i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih ρ 0)
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (evp i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih (ρ++[y]) 0)
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0))) (ih (ρ++[s]) 0)
  | @req z c i k f _ ih =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      exact push (G := fun x => (evp i ρ).val b + ω^x)
        ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)) (ih ρ (look ρ c))
    | forest =>
      intro ρ y
      exact push (G := fun x => Hier (evp i ρ).op (ω^x) y)
        ((hier_normal ((inv_forest i).1 ρ).1.1 y).comp (isNormal_opow one_lt_omega0))
        (ih (ρ++[y]) (look (ρ++[y]) c))
    | body =>
      intro ρ g hg s
      exact push (G := fun x => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^x)) g s)
        (((iter_normal (exps i ρ) hg.1.1 s).comp (isNormal_opow one_lt_omega0)).comp
          ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)))
        (ih (ρ++[s]) (look (ρ++[s]) c))
  | @unit i l f _ ih =>
    intro ρ b
    exact ih ρ ((evp i ρ).val b)
  | @mark l b f _ ih =>
    intro ρ y
    exact ih ρ (evp l ρ).op ((inv_forest l).1 ρ) y
  | @deep b k f hl ih =>
    intro ρ g hg s
    have hb := inv_body b
    simp only [copy_act]
    have e1 : pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val g s ≤
        ⨆ m : ℕ, pStem (incrp (f (m+1)) ρ) (evp b ρ).stem (evp b ρ).val g s :=
      deepStem_push (exps b ρ) _ hg.1.1 s
        (sub_push (fun m => exps (f (m+1)) (ρ++[s]) s) (ih (ρ++[s]) s))
    refine max_le (e1.trans (Ordinal.iSup_le fun m => ?_)) ?_
    · exact (le_max_left _ _).trans (Ordinal.le_iSup (fun m : ℕ =>
        max (pStem (incrp (f (m+1)) ρ) (evp b ρ).stem (evp b ρ).val g s)
          (preStem (preA (f (m+1)) ρ) (evp b ρ).stem (evp b ρ).val g s)) m)
    · exact (pre_le hl ρ (hb.1 ρ).2.2.1 (exps b ρ) (hb.refl ρ) (hb.1 ρ).1 hg.1 s 1).trans
        ((le_max_right _ _).trans (Ordinal.le_iSup (fun m : ℕ =>
          max (pStem (incrp (f (m+1)) ρ) (evp b ρ).stem (evp b ρ).val g s)
            (preStem (preA (f (m+1)) ρ) (evp b ρ).stem (evp b ρ).val g s)) 0))
  | @nodeLeaf z i k =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup (fun n => (evp (Term.rep (fun j => .node j k) n i) ρ).val b)
        ((evp i ρ).val b) ((evp k ρ).val 0) rfl (fun n => by rw [Term.rep_succ]; rfl))
      show (evp i ρ).val b + ω^((evp k ρ).val 0 + ω^(0:O)) = _
      rw [opow_zero]
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1 (V := fun x => (evp k (ρ++[x])).val 0)
        (fun x x' hx => cmono_node (inv_items k) ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (evp (Term.rep (fun j => .node j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.node j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (evp i ρ).op (ω^((evp k (ρ++[y])).val 0 + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (evp (Term.rep (fun j => .node j k) n i) ρ).val s)
        ((evp i ρ).val s) ((evp k (ρ++[s])).val 0) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (evp i ρ).stem (ω^((evp i ρ).val s + ω^((evp k (ρ++[s])).val 0 + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem]
  | @reqLeaf z c i k =>
    cases z with
    | roots | kids | items =>
      intro ρ b
      refine le_trans (le_of_eq ?_) (node_sup
        (fun n => (evp (Term.rep (fun j => .req c j k) n i) ρ).val b)
        ((evp i ρ).val b) ((evp k ρ).val (look ρ c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl))
      show (evp i ρ).val b + ω^((evp k ρ).val (look ρ c) + ω^(0:O)) = _
      rw [opow_zero]
    | forest =>
      intro ρ y
      have h := hier_rep ((inv_forest i).1 ρ).1
        (V := fun x => (evp k (ρ++[x])).val (look (ρ++[x]) c))
        (fun x x' hx => cmono_req (inv_items k) c ρ ρ x x' (FLe.refl ρ) hx)
        (fun n => (evp (Term.rep (fun j => .req c j k) n i) ρ).op) rfl
        (fun n x => by rw [Term.rep_succ]; rfl)
        (fun n => exps (Term.rep (fun j => Term.req c j k) n i) ρ) y
      refine le_trans (le_of_eq ?_) h
      show Hier (evp i ρ).op (ω^((evp k (ρ++[y])).val (look (ρ++[y]) c) + ω^(0:O))) y = _
      rw [opow_zero]
    | body =>
      intro ρ g hg s
      have h := body_leaf (exps i ρ) hg.1.1 s
        (fun n => (evp (Term.rep (fun j => .req c j k) n i) ρ).val s)
        ((evp i ρ).val s) ((evp k (ρ++[s])).val (look (ρ++[s]) c)) rfl
        (fun n => by rw [Term.rep_succ]; rfl)
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · show it (evp i ρ).stem
          (ω^((evp i ρ).val s + ω^((evp k (ρ++[s])).val (look (ρ++[s]) c) + ω^(0:O)))) g s = _
        rw [opow_zero]
      · simp only [Val.act,rep_stem_req]
  | unitLeaf i l =>
    intro ρ b
    show Hier (evp l ρ).op (ω^(0:O)) ((evp i ρ).val b) ≤ _
    rw [opow_zero,LogicUnity.TrackA.Hier_one]
    simp only [rep_unit]
    exact (LogicUnity.TrackA.iter_facts ((inv_forest l).1 ρ).1.1 _).2.ge
  | markLeaf l b =>
    intro ρ y
    have h := it_rep ((inv_body b).1 ρ).2.2.1 (exps b ρ) ((inv_body b).refl ρ)
      ((inv_forest l).1 ρ).1 ((inv_body b).1 ρ).1
      (fun n => (evp (Term.rep (fun j => .mark j b) n l) ρ).op) rfl
      (fun n x => by rw [Term.rep_succ]; rfl)
      (fun n => exps (Term.rep (fun j => Term.mark j b) n l) ρ) y
    refine le_trans (le_of_eq ?_) h
    show it (evp b ρ).stem (ω^((evp b ρ).val y + ω^(0:O))) (evp l ρ).op y = _
    rw [opow_zero]
  | copyLeaf b k =>
    intro ρ g hg s
    exact copyLeaf_le b k ρ hg s

/-! ### Consequences at the roots -/

theorem evp_leaf (i : Roots) : (evp (.node i .nil) []).val 0 = (evp i []).val 0 + 1 := by
  change (evp i []).val 0 + ω^(0:O) = _
  rw [opow_zero]

/-- **`evp` is sub-lawful on all scoped root terms.** -/
theorem evp_subLawful : SubLawful (fun t => t.Ok Top 0) (fun t => (evp t []).val 0) where
  move_mem _ _ ht h _ := h.ok DeepRequests.Ctx.root ht
  lim_mem _ _ ht h _ m := h.ok ht m
  leaf_mem _ h := h.1
  nil := rfl
  leaf i _ _ := (evp_leaf i).le
  move _ _ _ h ht := (evp_move_root h ht).le
  lim _ _ _ h _ := lim_le h [] 0

/-- **The `evp` value of every scoped root term is a lower bound for its rank.** -/
theorem evp_le_rank (t : Roots) (ht : t.Ok Top 0) {α : O} (h : HasRankRaw t.rows α) :
    (evp t []).val 0 ≤ α :=
  t.rank_ge evp_subLawful ht ht h

end LogicUnity.CrossRepo.Gain2PtRankValue

#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.Lim.pfx_grow
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.copyLeaf_le
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.lim_le
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.evp_subLawful
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.evp_le_rank
