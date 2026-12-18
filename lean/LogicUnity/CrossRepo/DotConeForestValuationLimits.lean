import LogicUnity.CrossRepo.DotConeForestValuationValue

namespace LogicUnity.CrossRepo.DotConeForestValuationLimits

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer iter_zero iter_one iter_succ iter_limit
  iter_normal iter_add rep_approaches power_approaches)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val look pStem pchain sub_approaches)
open LogicUnity.CrossRepo.DotConeForestValue
open LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DotConeForest (Term Items Forest Body Roots Top)
open LogicUnity.CrossRepo DepthLimits DeepCalibration DeepPairs DeepPairsExact DeepForestPointer
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts



def Inv : {z : Zone} → Term z → Prop
  | .body, t => BInv (ev t)
  | .forest, t => FInv (fun ρ => (ev t ρ).op)
  | .roots, t | .kids, t | .items, t => PInv (fun ρ => (ev t ρ).val)

set_option linter.unusedVariables false in
/-- **The regularity invariant holds for every term.** -/
theorem inv : ∀ {z : Zone} (t : Term z), Inv t
  | .body, .nil => binv_nil
  | .forest, .nil => finv_const reg_action
  | .roots, .nil | .kids, .nil | .items, .nil => pinv_id
  | .forest, .node l k => finv_hier (inv l) (cmono_node (inv k))
  | .body, .node b k => binv_add (inv b) (cmono_node (inv k))
  | .roots, .node i k | .kids, .node i k | .items, .node i k =>
    pinv_add (inv i) (pmono_node (inv k))
  | .items, .unit i l => pinv_op (inv i) (inv l)
  | .forest, .mark l b => finv_mark (inv l) (inv b)
  | .body, .copy b k => binv_copy (inv b) (inv k)
  | .forest, .req c l k => finv_hier (inv l) (cmono_req (inv k) c)
  | .body, .req c b k => binv_add (inv b) (cmono_req (inv k) c)
  | .roots, .req c i k | .kids, .req c i k | .items, .req c i k =>
    pinv_add (inv i) (pmono_req (inv k) c)
  | .items, .om i => pinv_op (inv i) (finv_const omop_reg)
  | .forest, .kf => finv_const (donor_reg 1)
  | .forest, .donors n => finv_const (donor_reg (n+2))

theorem inv_body (b : Body) : BInv (ev b) := inv b
theorem inv_forest (l : Forest) : FInv (fun ρ => (ev l ρ).op) := inv l
theorem inv_items (k : Items) : PInv (fun ρ => (ev k ρ).val) := inv k

/-- The increment of every copy head is monotone in the point. -/
theorem incr_monotone (k : Items) (ρ : List O) : Monotone (incr k ρ) :=
  incr_mono (inv_items k) ρ


/-- **The copy-leaf law of `ev` as an inequality.** If the base stem is regular and the
increment and count do not drop above `s`, the parent's action at `s` is at most the
supremum of the children's actions. -/
theorem ev_copyLeaf_ge (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Good g) (s : O)
    (hS : TGood (ev b ρ).stem) (hR : TRefl (ev b ρ).stem)
    (hA : ∀ x, s ≤ x → incr k ρ s ≤ incr k ρ x)
    (hV : ∀ x, s ≤ x → (ev b ρ).val s ≤ (ev b ρ).val x) :
    (ev (.copy b (.node k .nil)) ρ).act g s ≤
      ⨆ m : ℕ, (ev (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
  have e : ∀ m : ℕ, (ev (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s =
      pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val (2^(m+1)-1) g s := by
    intro m
    have p : 2^(m+1) = (2^(m+1)-1)+1 := by have := Nat.one_le_two_pow (n:=m+1); omega
    conv_lhs => rw [p]
    rw [Val.act_zero _ (rep_copy b k ρ _).1,(rep_copy b k ρ _).2]
  simp only [e]
  rw [Val.act_zero _ rfl,copy_stem]
  change deepStem (incr (.node k .nil) ρ s) _ _ g s ≤ _
  rw [incr_leaf]
  exact copyLeaf_ge hS (exps b ρ) (hR s) hg hA hV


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


theorem ev_lim_le (t : Roots) (f : ℕ → Roots) (h : Term.Lim t f) :
    (ev t []).val 0 ≤ ⨆ m : ℕ, (ev (f (m+1)) []).val 0 :=
  lim_le h [] 0

#print axioms inv
#print axioms lim_le
#print axioms ev_lim_le
end LogicUnity.CrossRepo.DotConeForestValuationLimits
