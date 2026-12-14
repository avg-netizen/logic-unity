import LogicUnity.CrossRepo.DeepRequestsValueStem
import LogicUnity.CrossRepo.DeepRequestsSyntax
import LogicUnity.CrossRepo.DeepItemsValue

/-! The base-indexed valuation of A-R994 section 4, formalized for the request grammar
(note `I1-DEEP-REQUESTS-VALUE-draft.md`).

`ev t ρ` reads a term against the list `ρ` of frame values (outermost first).
* Plain zones (`roots`, `kids`, `items`): `val b` is the value of the list on base `b`.
  `val_b (req c i k) = val_b i + ω^(val_{ρ[c]} k)`; the children of a node are based at 0.
* Forest: `ρ` are the frames outside the enclosing unit; `op s` reads the forest with
  the unit's frame equal to the point `s` (frames `ρ ++ [s]`).
* Body: likewise; `val s` is the count at the point `s` and `stem` the transformer;
  `act g s = it stem (ω^(val s)) g s`. A copy head's list is based at the point, and its
  stem is `pStem` with increment `incr k ρ s = val_s k - s` (A-R994's `-s + val_s k`).

Proved here: expansiveness (`exps`), the reduction to DeepItems' `Term.eval` on the
embedded DeepItems fragment (`red`), and the exact reading of the copy-leaf rule
(`copyLeaf_law_iff`): the A-R994 valuation satisfies that limit law at a point iff the
point-dependent chains `pchain` approach `deepStem (incr k ρ s + 1)`. They do when the
increment and count are constant (`copyLeaf_law_const`); see the draft for why they need
not in general. -/
namespace LogicUnity.CrossRepo.DeepRequestsValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer Approaches iter_zero iter_one)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)

structure Val where
  val : O → O
  op : Op
  stem : Transformer

noncomputable def Val.act (d : Val) (g : Op) : Op := fun s => it d.stem (ω^(d.val s)) g s

def look (ρ : List O) (c : ℕ) : O := ρ.getD c 0

noncomputable def ev : {z : Zone} → Term z → List O → Val
  | .body, .nil, _ => ⟨fun _ => 0,action 0,Delta⟩
  | _, .nil, _ => ⟨id,action 0,Delta⟩
  | .forest, .node l k, ρ => ⟨id,fun s => Hier (ev l ρ).op (ω^((ev k (ρ++[s])).val 0)) s,Delta⟩
  | .body, .node b k, ρ =>
    ⟨fun s => (ev b ρ).val s + ω^((ev k (ρ++[s])).val 0),action 0,(ev b ρ).stem⟩
  | _, .node i k, ρ => ⟨fun x => (ev i ρ).val x + ω^((ev k ρ).val 0),action 0,Delta⟩
  | _, .unit i l, ρ => ⟨fun x => (ev l ρ).op ((ev i ρ).val x),action 0,Delta⟩
  | _, .mark l b, ρ => ⟨id,fun s => (ev b ρ).act (ev l ρ).op s,Delta⟩
  | _, .copy b k, ρ => ⟨fun _ => 0,action 0,
      fun g s => deepStem ((ev k (ρ++[s])).val s - s) (ev b ρ).stem ((ev b ρ).val s) g s⟩
  | .forest, .req c l k, ρ =>
    ⟨id,fun s => Hier (ev l ρ).op (ω^((ev k (ρ++[s])).val (look (ρ++[s]) c))) s,Delta⟩
  | .body, .req c b k, ρ =>
    ⟨fun s => (ev b ρ).val s + ω^((ev k (ρ++[s])).val (look (ρ++[s]) c)),action 0,(ev b ρ).stem⟩
  | _, .req c i k, ρ => ⟨fun x => (ev i ρ).val x + ω^((ev k ρ).val (look ρ c)),action 0,Delta⟩
  | _, .om i, ρ =>
    ⟨fun x => deepStem (ω^((ev i ρ).val x)) Delta 0 (action 0) ((ev i ρ).val x),action 0,Delta⟩
  | _, .kf, _ => ⟨id,fun x => deepStem (ω^x) Delta 0 (action 0) x,Delta⟩

theorem Val.act_zero (d : Val) (h : d.val = fun _ => 0) (g : Op) (s : O) :
    d.act g s = d.stem g s := by
  simp only [Val.act,h,opow_zero,iter_one]

/-! ### Expansiveness -/

/-- Plain lists dominate their base; forest operators are expansive; body stems raise. -/
def Exps : {z : Zone} → Term z → Prop
  | .body, t => ∀ ρ, Raises (ev t ρ).stem
  | .forest, t => ∀ ρ, Exp (ev t ρ).op
  | _, t => ∀ ρ b, b ≤ (ev t ρ).val b

theorem om_lt (x : O) : x < deepStem (ω^x) Delta 0 (action 0) x :=
  ((calibrates 0).expansive x).trans
    (deepStem_raises _ (raises_B 0) 0 (action 0) (calibrates 0).expansive x)

set_option linter.unusedVariables false in
theorem exps : ∀ {z : Zone} (t : Term z), Exps t
  | .body, .nil => fun _ => raises_B 0
  | .forest, .nil => fun _ => (calibrates 0).expansive
  | .roots, .nil | .kids, .nil | .items, .nil => fun _ _ => le_rfl
  | .forest, .node l k => fun ρ s => lt_Hier (exps l ρ) _ s
  | .body, .node b k => fun ρ => exps b ρ
  | .roots, .node i k | .kids, .node i k | .items, .node i k =>
    fun ρ b => (exps i ρ b).trans le_self_add
  | .items, .unit i l => fun ρ b => (exps i ρ b).trans (exps l ρ _).le
  | .forest, .mark l b => fun ρ s => it_exp (exps b ρ) (exps l ρ) _ s
  | .body, .copy b k => fun ρ g hg s => deepStem_raises _ (exps b ρ) _ g hg s
  | .forest, .req c l k => fun ρ s => lt_Hier (exps l ρ) _ s
  | .body, .req c b k => fun ρ => exps b ρ
  | .roots, .req c i k | .kids, .req c i k | .items, .req c i k =>
    fun ρ b => (exps i ρ b).trans le_self_add
  | .items, .om i => fun ρ b => (exps i ρ b).trans (om_lt _).le
  | .forest, .kf => fun _ x => om_lt x

/-! ### The copy-leaf rule -/

/-- The increment of a copy head's list over its base, at the point `s`. -/
noncomputable def incr (k : Items) (ρ : List O) : O → O := fun s => (ev k (ρ++[s])).val s - s

theorem copy_stem (b : Body) (k : Items) (ρ : List O) :
    (ev (.copy b k) ρ).stem = pStem (incr k ρ) (ev b ρ).stem (ev b ρ).val := rfl

theorem rep_copy (b : Body) (k : Items) (ρ : List O) (n : ℕ) :
    (ev (Term.rep (fun x => .copy x k) (n+1) b) ρ).val = (fun _ => 0) ∧
    (ev (Term.rep (fun x => .copy x k) (n+1) b) ρ).stem = pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Term.rep_succ]
    refine ⟨rfl,?_⟩
    rw [pchain_succ,copy_stem,ih.2,ih.1]

theorem incr_leaf (k : Items) (ρ : List O) (s : O) :
    incr (.node k .nil) ρ s = incr k ρ s + 1 := by
  have h := exps k (ρ++[s]) s
  change ((ev k (ρ++[s])).val s + ω^(0 : O)) - s = (ev k (ρ++[s])).val s - s + 1
  rw [opow_zero]
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le h]
  rw [add_assoc,Ordinal.add_sub_cancel]

/-- **The copy-leaf limit law of the A-R994 valuation, read exactly.** The children of
`copy b (node k nil)` are `rep (copy · k) (2^m) b`; at the point `s` the law holds iff the
point-dependent chains approach `deepStem (incr k ρ s + 1)`. -/
theorem copyLeaf_law_iff (b : Body) (k : Items) (ρ : List O) (g : Op) (s : O) :
    Approaches (fun m => (ev (Term.rep (fun x => .copy x k) (2^m) b) ρ).act g s)
        ((ev (.copy b (.node k .nil)) ρ).act g s) ↔
      Approaches (fun m => pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val (2^m-1) g s)
        (deepStem (incr k ρ s + 1) (ev b ρ).stem ((ev b ρ).val s) g s) := by
  have e : ∀ m : ℕ, (ev (Term.rep (fun x => .copy x k) (2^m) b) ρ).act g s =
      pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val (2^m-1) g s := by
    intro m
    have p : 2^m = (2^m-1)+1 := by have := Nat.one_le_two_pow (n:=m); omega
    conv_lhs => rw [p]
    rw [Val.act_zero _ (rep_copy b k ρ _).1,(rep_copy b k ρ _).2]
  simp only [e]
  rw [Val.act_zero _ rfl,copy_stem]
  change Approaches _ (deepStem (incr (.node k .nil) ρ s) _ _ g s) ↔ _
  rw [incr_leaf]

/-- With constant increment and count (in particular on the DeepItems fragment) the
copy-leaf law holds. -/
theorem copyLeaf_law_const (b : Body) (k : Items) (ρ : List O) {a v : O}
    (ha : incr k ρ = fun _ => a) (hv : (ev b ρ).val = fun _ => v) {g : Op} (hg : Exp g) (s : O) :
    Approaches (fun m => (ev (Term.rep (fun x => .copy x k) (2^m) b) ρ).act g s)
        ((ev (.copy b (.node k .nil)) ρ).act g s) := by
  rw [copyLeaf_law_iff,ha,hv]
  exact approaches_succ_const a (exps b ρ) v hg s

/-- Limits through a copy head: pointwise convergence of the list on the point as base
gives convergence of the stem (left-cancellation, `sub_approaches`). -/
theorem deep_law (b : Body) {k : Items} {f : ℕ → Items} (ρ : List O) {g : Op} (hg : Exp g)
    (s : O) (h : Approaches (fun m => (ev (f m) (ρ++[s])).val s) ((ev k (ρ++[s])).val s)) :
    Approaches (fun m => (ev (.copy b (f m)) ρ).act g s) ((ev (.copy b k) ρ).act g s) := by
  have e : ∀ k' : Items, (ev (.copy b k') ρ).act g s =
      pStem (incr k' ρ) (ev b ρ).stem (ev b ρ).val g s := fun k' => Val.act_zero _ rfl g s
  simp only [e]
  exact pStem_approaches (A := fun m => incr (f m) ρ) (B := incr k ρ) (exps b ρ) _ hg s
    (sub_approaches (fun m => exps (f m) (ρ++[s]) s) h)

end LogicUnity.CrossRepo.DeepRequestsValue

#print axioms LogicUnity.CrossRepo.DeepRequestsValue.exps
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.copyLeaf_law_iff
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.copyLeaf_law_const
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.deep_law
