import LogicUnity.CrossRepo.Gain2NaturalFund

/-! Limit laws of the natural semantics
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NATURAL-draft.md`).

`lim_le`: for every limit rule of the request grammar (`Term.Lim`, all five congruences
and all six leaf rules, every zone), every child is below its parent, in every monotone
environment, for every owner form, at every threshold and level. As in A-R1028 the leaf
parents are `P` applied to the child constructor; the one new case is `unitLeaf`, where a
unit row is a numeral of an ordinal: there the children's counts `ψ(a + ψ(a + ⋯))` are
compared with `sup_n ψ^n(a + ·)` using the fundamental lemma (`ψ y ≥ y + ω^y`).

`V_lim`: hence the limit law of `SupLawful` for the root value `V`. -/
namespace LogicUnity.CrossRepo.Gain2Natural
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

/-! ### Iterated constructors -/

theorem rep_node_roots (i : Term .roots) (k : Term .kids) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => @Term.node .roots j k) n i) E own).2 e G x =
      ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_req_roots (c : ℕ) (i : Term .roots) (k : Items) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => Term.req c j k) n i) E own).2 e G x =
      ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_node_kids (i : Term .kids) (k : Term .items) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => @Term.node .kids j k) n i) E own).2 e G x =
      ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_req_kids (c : ℕ) (i : Term .kids) (k : Items) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => Term.req c j k) n i) E own).2 e G x =
      ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_node_items (i : Term .items) (k : Term .items) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => @Term.node .items j k) n i) E own).2 e G x =
      ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_req_items (c : ℕ) (i : Term .items) (k : Items) (E : Env) (own : Form) (n e : ℕ)
    (G : Fn O (e+1)) (x : Fn O e) :
    (sem (Term.rep (fun j => Term.req c j k) n i) E own).2 e G x =
      ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_node_forest (l : Forest) (k : Items) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun j => @Term.node .forest j k) n l) E own =
      ((sem k E none).2 2 (P ordBase 1) (P ordBase 0))^[n] (sem l E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_req_forest (c : ℕ) (l : Forest) (k : Items) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun j => Term.req c j k) n l) E own =
      ((sem k E (some c)).2 2 (P ordBase 1) (atom (frm E c) 1 (P ordBase 0)))^[n] (sem l E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_mark (l : Forest) (b : Body) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun j => Term.mark j b) n l) E own = (sem b E own)^[n] (sem l E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_node_body (b : Body) (k : Items) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun j => @Term.node .body j k) n b) E own =
      ((sem k E none).2 3 (P ordBase 2) (P ordBase 1))^[n] (sem b E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_req_body (c : ℕ) (b : Body) (k : Items) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun j => Term.req c j k) n b) E own =
      ((sem k E (some c)).2 3 (P ordBase 2) (atom (frm E c) 2 (P ordBase 1)))^[n] (sem b E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_copy (b : Body) (k : Items) (E : Env) (own : Form) (n : ℕ) :
    sem (Term.rep (fun x => Term.copy x k) n b) E own =
      ((sem k E (some (E.length - 1))).2 3 (P ordBase 2) (atom (lastF E) 2 (P ordBase 1)))^[n]
        (sem b E own) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_unit_ov (i : Items) (l : Forest) (E : Env) (own : Form) (n : ℕ) (β : O) :
    (sem (Term.rep (fun j => Term.unit j l) n i) E own).1 β =
      (fun w => ev1 (sem l (freeze E β ++ [id]) own) (fb E own β + w))^[n] ((sem i E own).1 β) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Term.rep_succ, Function.iterate_succ_apply', ← ih]; rfl

theorem rep_unit_succ (i : Items) (l : Forest) (E : Env) (own : Form) (n : ℕ) :
    (sem (Term.rep (fun j => Term.unit j l) (n+1) i) E own).2 =
      fun e G x => nmr (sem (Term.rep (fun j => Term.unit j l) (n+1) i) E own).1 e G x := by
  rw [Term.rep_succ]; rfl

/-! ### Unit leaves: iterating `w ↦ ψ(a + w)` stays below `sup_n ψ^n(a + w₀)` -/

theorem add_le_forest {ψ : Fn O 1} (hn : ∀ v : O, ev1 fnil v ≤ ev1 ψ v) {a y : O} (h : a ≤ y) :
    a + y ≤ ev1 ψ y :=
  (add_le_add h (le_refl y)).trans ((add_le_add le_rfl (right_le_opow y one_lt_omega0)).trans (hn y))

theorem unit_iter {ψ : Fn O 1} (hm : ∀ v v' : O, v ≤ v' → ev1 ψ v ≤ ev1 ψ v')
    (hn : ∀ v : O, ev1 fnil v ≤ ev1 ψ v) (a w₀ : O) :
    ∀ N : ℕ, a + (fun w => ev1 ψ (a + w))^[N] w₀ ≤ (fun w => ev1 ψ w)^[2*N] (a + w₀) := by
  have infl : ∀ y : O, y ≤ ev1 ψ y := fun y => (le_fnil y).trans (hn y)
  have it_ge : ∀ (n : ℕ) (y : O), y ≤ (fun w => ev1 ψ w)^[n] y := by
    intro n; induction n with
    | zero => intro y; exact le_rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (infl _)
  intro N
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', show 2 * (N+1) = (2*N + 1) + 1 by ring,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hy : a ≤ ev1 ψ ((fun w => ev1 ψ w)^[2*N] (a + w₀)) :=
      (le_self_add.trans (it_ge _ _)).trans (infl _)
    exact (add_le_add le_rfl (hm _ _ ih)).trans (add_le_forest hn hy)

/-! ### The limit laws -/

def ListLe (Nt Nu : Env → Form → (e : ℕ) → Fn O (e+2)) : Prop :=
  ∀ E, EnvOK E E → ∀ (own : Form) (s : O) (e : ℕ) (G : Fn O (e+1)), HM s (e+1) G → Infl s e G →
    LeH s (e+1) (Nu E own e G) (Nt E own e G)

/-- The child `u` is below the parent `t`. -/
def LimLe : (z : Zone) → Term z → Term z → Prop
  | .forest, t, u => ∀ E, EnvOK E E → ∀ (own : Form) (v : O), ev1 (sem u E own) v ≤ ev1 (sem t E own) v
  | .body, t, u => ∀ E, EnvOK E E → ∀ (own : Form) (s : O), LeH s 2 (sem u E own) (sem t E own)
  | .roots, t, u => ListLe (fun E own => (sem t E own).2) (fun E own => (sem u E own).2)
  | .kids, t, u => ListLe (fun E own => (sem t E own).2) (fun E own => (sem u E own).2)
  | .items, t, u => ListLe (fun E own => (sem t E own).2) (fun E own => (sem u E own).2)

/-- Church data of a list term, from the fundamental lemma. -/
theorem chreg_items (t : Items) {E : Env} (h : EnvOK E E) (own : Form) :
    ChReg (sem t E own).2 := (good t E E h own).2.2
theorem chreg_kids (t : Term .kids) {E : Env} (h : EnvOK E E) (own : Form) :
    ChReg (sem t E own).2 := (good t E E h own).2.2
theorem chreg_roots (t : Roots) {E : Env} (h : EnvOK E E) (own : Form) :
    ChReg (sem t E own).2 := (good t E E h own).2.2

theorem forest_reg (l : Forest) {E : Env} (h : EnvOK E E) (own : Form) (v : O) :
    HM v 1 (sem l E own) :=
  (forest_HMI (good l E E h own).1 (good l E E h own).2 v).1

theorem body_reg (b : Body) {E : Env} (h : EnvOK E E) (own : Form) (s : O) :
    HM s 2 (sem b E own) := (good b E E h own s).2.1

theorem envOK_nil : EnvOK [] [] :=
  ⟨rfl, fun _ _ => le_rfl, fun c => by rw [frm_beyond (by simp)]; exact fun _ _ _ => le_rfl,
    fun c => by rw [frm_beyond (by simp)]; exact fun _ _ _ => le_rfl⟩

theorem HM_succF : HM 0 1 succF :=
  ⟨fun _ _ _ _ h => Order.succ_le_succ (α := O) h, fun _ _ => zero_le⟩

theorem infl_succF : Infl 0 0 succF := fun x _ => Order.le_succ (show O from x)

/-- **Every limit child is below its parent**, for every limit rule of the grammar. -/
theorem lim_le {z : Zone} {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) :
    ∀ m, LimLe z t (f m) := by
  induction h with
  | @node z i k f _ ih =>
    intro m
    cases z with
    | forest =>
      intro E hE own v
      exact ih m E hE none v 2 _ (P_HMI v 1).1 (P_HMI v 1).2 _ (P_HMI v 0).1 _
        (forest_reg i hE own v) v (le_refl v)
    | body =>
      intro E hE own s
      exact ih m E hE none s 3 _ (P_HMI s 2).1 (P_HMI s 2).2 _ (P_HMI s 1).1 _ (body_reg i hE own s)
    | roots =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE none s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 G hG _
        ((chreg_roots i hE own s e G hG hI).1.2 x hx)
    | kids =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE none s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 G hG _
        ((chreg_kids i hE own s e G hG hI).1.2 x hx)
    | items =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE none s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 G hG _
        ((chreg_items i hE own s e G hG hI).1.2 x hx)
  | @req z c i k f _ ih =>
    intro m
    cases z with
    | forest =>
      intro E hE own v
      exact ih m E hE (some c) v 2 _ (P_HMI v 1).1 (P_HMI v 1).2 _
        (atom_HM (P_HMI v 0).1 (P_HMI v 0).2 (hE.mono c)) _ (forest_reg i hE own v) v (le_refl v)
    | body =>
      intro E hE own s
      exact ih m E hE (some c) s 3 _ (P_HMI s 2).1 (P_HMI s 2).2 _
        (atom_HM (P_HMI s 1).1 (P_HMI s 1).2 (hE.mono c)) _ (body_reg i hE own s)
    | roots =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE (some c) s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 _ (atom_HM hG hI (hE.mono c)) _
        ((chreg_roots i hE own s e G hG hI).1.2 x hx)
    | kids =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE (some c) s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 _ (atom_HM hG hI (hE.mono c)) _
        ((chreg_kids i hE own s e G hG hI).1.2 x hx)
    | items =>
      intro E hE own s e G hG hI x hx
      exact ih m E hE (some c) s (e+1) _ (P_HMI s e).1 (P_HMI s e).2 _ (atom_HM hG hI (hE.mono c)) _
        ((chreg_items i hE own s e G hG hI).1.2 x hx)
  | @unit i l f _ ih =>
    intro m E hE own s e G hG hI
    exact nmr_le_count hG hI fun β _ => ih m _ (hE.push le_rfl) own _
  | @mark l b f _ ih =>
    intro m E hE own v
    exact ih m E hE own v _ (forest_reg l hE own v) v (le_refl v)
  | @deep b k f _ ih =>
    intro m E hE own s
    exact ih m E hE (some (E.length - 1)) s 3 _ (P_HMI s 2).1 (P_HMI s 2).2 _
      (atom_HM (P_HMI s 1).1 (P_HMI s 1).2 hE.lastF.2.1) _ (body_reg b hE own s)
  | @nodeLeaf z i k =>
    intro m
    cases z with
    | forest =>
      intro E hE own v
      rw [rep_node_forest]
      exact le_sup' (s := v) 1 _ (2^m) v (le_refl v)
    | body =>
      intro E hE own s
      rw [rep_node_body]
      exact le_sup' 2 _ (2^m)
    | roots =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_node_roots]
      exact le_sup' e (fun n => ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x)) (2^m)
    | kids =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_node_kids]
      exact le_sup' e (fun n => ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x)) (2^m)
    | items =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_node_items]
      exact le_sup' e (fun n => ((sem k E none).2 (e+1) (P ordBase e) G)^[n] ((sem i E own).2 e G x)) (2^m)
  | @reqLeaf z c i k =>
    intro m
    cases z with
    | forest =>
      intro E hE own v
      rw [rep_req_forest]
      exact le_sup' (s := v) 1 _ (2^m) v (le_refl v)
    | body =>
      intro E hE own s
      rw [rep_req_body]
      exact le_sup' 2 _ (2^m)
    | roots =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_req_roots]
      exact le_sup' e (fun n => ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x)) (2^m)
    | kids =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_req_kids]
      exact le_sup' e (fun n => ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x)) (2^m)
    | items =>
      intro E hE own s e G hG hI x hx
      beta_reduce
      rw [rep_req_items]
      exact le_sup' e (fun n => ((sem k E (some c)).2 (e+1) (P ordBase e) (atom (frm E c) e G))^[n]
        ((sem i E own).2 e G x)) (2^m)
  | unitLeaf i l =>
    intro m E hE own s e G hG hI
    have h2 : 2^m = (2^m - 1) + 1 := by have := Nat.one_le_two_pow (n := m); omega
    beta_reduce
    rw [h2, rep_unit_succ]
    refine nmr_le_count hG hI fun β _ => ?_
    rw [rep_unit_ov]
    have hgl := good l _ _ (hE.push (le_refl β)) own
    have hgl' := good l _ _ (hE.push (le_refl β)).left own
    set ψ := sem l (freeze E β ++ [id]) own
    set a := fb E own β
    set w₀ := (sem i E own).1 β
    have key := unit_iter hgl'.1 hgl'.2 a w₀ (2^m - 1 + 1)
    refine le_add_self.trans (key.trans ?_)
    exact Ordinal.le_iSup (fun n => (fun w => ev1 ψ w)^[n] (a + w₀)) (2 * (2^m - 1 + 1))
  | markLeaf l b =>
    intro m E hE own v
    rw [rep_mark]
    exact le_sup' (s := v) 1 _ (2^m) v (le_refl v)
  | copyLeaf b k =>
    intro m E hE own s
    rw [rep_copy]
    exact le_sup' 2 _ (2^m)

/-- **The limit law of `SupLawful` for the root value.** -/
theorem V_lim {t : Roots} {f : ℕ → Roots} (h : Term.Lim t f) : (⨆ m, V (f (m+1))) ≤ V t :=
  Ordinal.iSup_le fun m =>
    lim_le h (m+1) [] envOK_nil none 0 0 succF HM_succF infl_succF zeroF zero_le

end LogicUnity.CrossRepo.Gain2Natural

#print axioms LogicUnity.CrossRepo.Gain2Natural.lim_le
#print axioms LogicUnity.CrossRepo.Gain2Natural.V_lim
