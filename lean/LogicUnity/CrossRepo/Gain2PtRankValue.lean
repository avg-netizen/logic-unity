import LogicUnity.CrossRepo.Gain2HeadCountOmega

/-! **The per-point valuation `evp`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTRANK-draft.md`).

`evp` is the A-R994 valuation `ev` with one change, at copy heads. A copy head whose list
has a *prefix* `i` (the list is `node i _`, `req _ i _`, or `unit i nil`; `pfx`) is read as
the larger of `ev`'s reading and the per-point chain `ptStem` of heads with list `i`:

  stem (copy b k) g s = max (deepStem (incr k s) S V g s) (ptStem (incr i) S V g s).

The prefix of a list is never touched by a move (moves act under it; `reqLeaf` and `unit0`
keep it: `Move.pfx_eq`), and limits only lengthen it. So the extra term is inert under
moves and the move law stays an equality at actual frame values (`Move.evp_agree`,
`evp_move_root`), while at the copy-leaf limit `copy b (node k nil)` the extra term is the
exact limit of the children (`ptStem_copyLeaf`).

This file: the definition, expansiveness (`exps`), lift invariance (`evp_lift`), the move
law. -/
namespace LogicUnity.CrossRepo.Gain2PtRankValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem pchain om_lt
  pchain_const)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.DeepRequestsBound (FRel fbase FormLt look_left look_right look_take
  look_snoc look_beyond fbase_take fbase_snoc)
open LogicUnity.CrossRepo.Gain2HeadCountOmega (ptStem ptStem_raises le_ptStem)

private abbrev O := Ordinal.{0}

/-- The extra reading of a copy head: none, or the per-point chain over `A`. -/
noncomputable def preStem : Option (O → O) → Transformer → (O → O) → Transformer
  | none, _, _ => fun _ _ => 0
  | some A, S, V => ptStem A S V

/-- The A-R994 valuation, with prefixed copy heads also read per point. -/
noncomputable def evp : {z : Zone} → Term z → List O → Val
  | .body, .nil, _ => ⟨fun _ => 0,action 0,Delta⟩
  | _, .nil, _ => ⟨id,action 0,Delta⟩
  | .forest, .node l k, ρ => ⟨id,fun s => Hier (evp l ρ).op (ω^((evp k (ρ++[s])).val 0)) s,Delta⟩
  | .body, .node b k, ρ =>
    ⟨fun s => (evp b ρ).val s + ω^((evp k (ρ++[s])).val 0),action 0,(evp b ρ).stem⟩
  | _, .node i k, ρ => ⟨fun x => (evp i ρ).val x + ω^((evp k ρ).val 0),action 0,Delta⟩
  | _, .unit i l, ρ => ⟨fun x => (evp l ρ).op ((evp i ρ).val x),action 0,Delta⟩
  | _, .mark l b, ρ => ⟨id,fun s => (evp b ρ).act (evp l ρ).op s,Delta⟩
  | _, .copy b k, ρ => ⟨fun _ => 0,action 0,
      fun g s => max (deepStem ((evp k (ρ++[s])).val s - s) (evp b ρ).stem ((evp b ρ).val s) g s)
        (preStem (match k with
          | .node i _ => some (fun x => (evp i (ρ++[x])).val x - x)
          | .req _ i _ => some (fun x => (evp i (ρ++[x])).val x - x)
          | .unit i .nil => some (fun x => (evp i (ρ++[x])).val x - x)
          | _ => none) (evp b ρ).stem (evp b ρ).val g s)⟩
  | .forest, .req c l k, ρ =>
    ⟨id,fun s => Hier (evp l ρ).op (ω^((evp k (ρ++[s])).val (look (ρ++[s]) c))) s,Delta⟩
  | .body, .req c b k, ρ =>
    ⟨fun s => (evp b ρ).val s + ω^((evp k (ρ++[s])).val (look (ρ++[s]) c)),action 0,(evp b ρ).stem⟩
  | _, .req c i k, ρ => ⟨fun x => (evp i ρ).val x + ω^((evp k ρ).val (look ρ c)),action 0,Delta⟩
  | _, .om i, ρ =>
    ⟨fun x => deepStem (ω^((evp i ρ).val x)) Delta 0 (action 0) ((evp i ρ).val x),action 0,Delta⟩
  | _, .kf, _ => ⟨id,fun x => deepStem (ω^x) Delta 0 (action 0) x,Delta⟩

/-! ### Prefixes -/

/-- The syntactic prefix of an Items list. -/
def pfx : Items → Option Items
  | .node i _ => some i
  | .req _ i _ => some i
  | .unit i .nil => some i
  | _ => none

/-- The increment of a list over its base, at the point (`evp` reading). -/
noncomputable def incrp (k : Items) (ρ : List O) : O → O := fun s => (evp k (ρ++[s])).val s - s

/-- The increment of the prefix, if any. -/
noncomputable def preA (k : Items) (ρ : List O) : Option (O → O) := (pfx k).map (fun i => incrp i ρ)

theorem copy_eval (b : Body) (k : Items) (ρ : List O) :
    evp (.copy b k) ρ = ⟨fun _ => 0,action 0,fun g s =>
      max (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val g s)
        (preStem (preA k ρ) (evp b ρ).stem (evp b ρ).val g s)⟩ := by
  cases k with
  | nil => rfl
  | node i L => rfl
  | req r i L => rfl
  | unit i l => cases l <;> rfl
  | om i => rfl

theorem copy_act (b : Body) (k : Items) (ρ : List O) (g : Op) (s : O) :
    (evp (.copy b k) ρ).act g s =
      max (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val g s)
        (preStem (preA k ρ) (evp b ρ).stem (evp b ρ).val g s) := by
  rw [copy_eval, Val.act_zero _ rfl]

theorem copy_act_none (b : Body) {k : Items} (ρ : List O) (h : pfx k = none) (g : Op) (s : O) :
    (evp (.copy b k) ρ).act g s = pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val g s := by
  rw [copy_act, preA, h]
  exact max_eq_left zero_le

/-! ### Expansiveness -/

def Exps : {z : Zone} → Term z → Prop
  | .body, t => ∀ ρ, Raises (evp t ρ).stem
  | .forest, t => ∀ ρ, Exp (evp t ρ).op
  | _, t => ∀ ρ b, b ≤ (evp t ρ).val b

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
  | .body, .copy b k => fun ρ g hg s => by
    have h := deepStem_raises ((evp k (ρ++[s])).val s - s) (exps b ρ) ((evp b ρ).val s) g hg s
    rw [copy_eval]
    exact lt_max_of_lt_left h
  | .forest, .req c l k => fun ρ s => lt_Hier (exps l ρ) _ s
  | .body, .req c b k => fun ρ => exps b ρ
  | .roots, .req c i k | .kids, .req c i k | .items, .req c i k =>
    fun ρ b => (exps i ρ b).trans le_self_add
  | .items, .om i => fun ρ b => (exps i ρ b).trans (om_lt _).le
  | .forest, .kf => fun _ x => om_lt x

theorem copy_raises (b : Body) (k : Items) (ρ : List O) : Raises (evp (.copy b k) ρ).stem :=
  exps (.copy b k) ρ

/-! ### Lift invariance -/

theorem copy_congr {b b' : Body} {k k' : Items} {ρ ρ' : List O} (hb : evp b' ρ' = evp b ρ)
    (hk : ∀ s, evp k' (ρ'++[s]) = evp k (ρ++[s])) (hp : preA k' ρ' = preA k ρ) :
    evp (.copy b' k') ρ' = evp (.copy b k) ρ := by
  rw [copy_eval, copy_eval, hb, hp]
  have e : incrp k' ρ' = incrp k ρ := funext fun s => by simp only [incrp, hk]
  rw [e]

theorem preA_some {i i' : Items} {ρ ρ' : List O} (h : ∀ x, evp i' (ρ'++[x]) = evp i (ρ++[x])) :
    some (incrp i' ρ') = some (incrp i ρ) :=
  congrArg some (funext fun x => by simp only [incrp, h])

/-- **Lift invariance of `evp`.** -/
theorem evp_lift {c δ : ℕ} : ∀ {z} (t : Term z) {ρ ρ' : List O}, FRel c δ ρ ρ' →
    evp (t.lift c δ) ρ' = evp t ρ
  | z, .nil, ρ, ρ', _ => by cases z <;> rfl
  | z, .node i k, ρ, ρ', h => by
    have hk : ∀ s, evp (k.lift c δ) (ρ'++[s]) = evp k (ρ++[s]) := fun s => evp_lift k (h.push s)
    have hi := evp_lift i h
    have hk0 := evp_lift k h
    cases z <;> simp only [Term.lift, evp, hi, hk0, hk]
  | _, .unit i l, ρ, ρ', h => by simp only [Term.lift, evp, evp_lift i h, evp_lift l h]
  | _, .mark l b, ρ, ρ', h => by simp only [Term.lift, evp, evp_lift l h, evp_lift b h]
  | _, .copy b .nil, ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.nil : Items) (h.push s)) rfl
  | _, .copy b (.node i L), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.node i L : Items) (h.push s))
      (preA_some fun x => evp_lift i (h.push x))
  | _, .copy b (.req r i L), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.req r i L : Items) (h.push s))
      (preA_some fun x => evp_lift i (h.push x))
  | _, .copy b (.unit i .nil), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.unit i .nil : Items) (h.push s))
      (preA_some fun x => evp_lift i (h.push x))
  | _, .copy b (.unit i (.node l k)), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.unit i (.node l k) : Items) (h.push s)) rfl
  | _, .copy b (.unit i (.req r l k)), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.unit i (.req r l k) : Items) (h.push s)) rfl
  | _, .copy b (.unit i (.mark l b')), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.unit i (.mark l b') : Items) (h.push s)) rfl
  | _, .copy b (.unit i .kf), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.unit i .kf : Items) (h.push s)) rfl
  | _, .copy b (.om i), ρ, ρ', h =>
    copy_congr (evp_lift b h) (fun s => evp_lift (.om i : Items) (h.push s)) rfl
  | z, .req r i k, ρ, ρ', h => by
    have hk : ∀ s, evp (k.lift c δ) (ρ'++[s]) = evp k (ρ++[s]) := fun s => evp_lift k (h.push s)
    have hl : ∀ s, look (ρ'++[s]) (if r < c then r else r + δ) = look (ρ++[s]) r :=
      fun s => (h.push s).lift r
    have hi := evp_lift i h
    have hk0 := evp_lift k h
    cases z <;> simp only [Term.lift, evp, hi, hk0, hk, hl, h.lift r]
  | _, .om i, ρ, ρ', h => by simp only [Term.lift, evp, evp_lift i h]
  | _, .kf, ρ, ρ', _ => rfl

end LogicUnity.CrossRepo.Gain2PtRankValue
