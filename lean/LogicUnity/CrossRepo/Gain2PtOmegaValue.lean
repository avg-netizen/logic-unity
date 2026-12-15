import LogicUnity.CrossRepo.Gain2PtOmegaDeep

/-! **The valuation `evq`: lists read as transfinite per-point head counts** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

`evq` is A-R994's `ev` with one change, at copy heads. The stem of `copy b k` is the head
map `hd (incq k ρ) (exq k ρ)` applied to the stem and count of `b`: the plain head
`pStem (incq k)` of `ev`, together with the extra reading `exq k ρ` of the list.

`exq` reads a list `k = node i k'` (or `req c i k'`) whose value at the point `s` is
`i + ω^v` (`v` the value of `k'` at base `0`, resp. at the frame `c`) as **`ω^v` trailing
per-point chains** of heads with list `i`:

  exq (node i k') ρ = pv (s ↦ ω^v(s)) (hd (incq i ρ) (exq i ρ)).

The base of the chains is the full reading of a head with list `i` (recursively, its own
extra reading included), and the trailing count `ω^v(s)` is read at the point. Every other
list has no extra reading. This is the valuation A-R1029 suggested ("read a head whose list
has value `i + ω^v` as `ω^v` trailing per-point chains"). For `v = 0` (`node i nil`) it is
`pdeep 1`, A-R1027's per-point copy-leaf reading, now with recursive bases.

`evq` and `exq` are defined by mutual structural recursion. This file: the definition,
expansiveness (`exps`), lift invariance (`evq_lift`, `exq_lift`). -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem pStem_raises om_lt)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.DeepRequestsBound (FRel)
open LogicUnity.CrossRepo.Gain2PtRankValue (mx mx_raises)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep

private abbrev O := Ordinal.{0}

mutual
/-- The valuation with lists read as transfinite per-point head counts. -/
noncomputable def evq : {z : Zone} → Term z → List O → Val
  | .body, .nil, _ => ⟨fun _ => 0,action 0,Delta⟩
  | _, .nil, _ => ⟨id,action 0,Delta⟩
  | .forest, .node l k, ρ => ⟨id,fun s => Hier (evq l ρ).op (ω^((evq k (ρ++[s])).val 0)) s,Delta⟩
  | .body, .node b k, ρ =>
    ⟨fun s => (evq b ρ).val s + ω^((evq k (ρ++[s])).val 0),action 0,(evq b ρ).stem⟩
  | _, .node i k, ρ => ⟨fun x => (evq i ρ).val x + ω^((evq k ρ).val 0),action 0,Delta⟩
  | _, .unit i l, ρ => ⟨fun x => (evq l ρ).op ((evq i ρ).val x),action 0,Delta⟩
  | _, .mark l b, ρ => ⟨id,fun s => (evq b ρ).act (evq l ρ).op s,Delta⟩
  | _, .copy b k, ρ => ⟨fun _ => 0,action 0,
      hd (fun s => (evq k (ρ++[s])).val s - s) (exq k ρ) (evq b ρ).stem (evq b ρ).val⟩
  | .forest, .req c l k, ρ =>
    ⟨id,fun s => Hier (evq l ρ).op (ω^((evq k (ρ++[s])).val (look (ρ++[s]) c))) s,Delta⟩
  | .body, .req c b k, ρ =>
    ⟨fun s => (evq b ρ).val s + ω^((evq k (ρ++[s])).val (look (ρ++[s]) c)),action 0,(evq b ρ).stem⟩
  | _, .req c i k, ρ => ⟨fun x => (evq i ρ).val x + ω^((evq k ρ).val (look ρ c)),action 0,Delta⟩
  | _, .om i, ρ =>
    ⟨fun x => deepStem (ω^((evq i ρ).val x)) Delta 0 (action 0) ((evq i ρ).val x),action 0,Delta⟩
  | _, .kf, _ => ⟨id,fun x => deepStem (ω^x) Delta 0 (action 0) x,Delta⟩

/-- The extra reading of a list under a copy head with outer frames `ρ`. -/
noncomputable def exq : {z : Zone} → Term z → List O → Map
  | .items, .node i k, ρ =>
      pv (fun s => ω^((evq k (ρ++[s])).val 0)) (hd (fun x => (evq i (ρ++[x])).val x - x) (exq i ρ))
  | .items, .req c i k, ρ =>
      pv (fun s => ω^((evq k (ρ++[s])).val (look (ρ++[s]) c)))
        (hd (fun x => (evq i (ρ++[x])).val x - x) (exq i ρ))
  | _, _, _ => fun _ _ _ _ => 0
end

/-- The increment of a list over its base, at the point. -/
noncomputable def incq (k : Items) (ρ : List O) : O → O := fun s => (evq k (ρ++[s])).val s - s

/-- The head map of a copy head with list `k`. -/
noncomputable def hq (k : Items) (ρ : List O) : Map := hd (incq k ρ) (exq k ρ)

theorem copy_eval (b : Body) (k : Items) (ρ : List O) :
    evq (.copy b k) ρ = ⟨fun _ => 0, action 0, hq k ρ (evq b ρ).stem (evq b ρ).val⟩ := rfl

theorem copy_val (b : Body) (k : Items) (ρ : List O) : (evq (.copy b k) ρ).val = fun _ => 0 := rfl

theorem copy_stem (b : Body) (k : Items) (ρ : List O) :
    (evq (.copy b k) ρ).stem = hq k ρ (evq b ρ).stem (evq b ρ).val := rfl

theorem copy_act (b : Body) (k : Items) (ρ : List O) (g : Op) (s : O) :
    (evq (.copy b k) ρ).act g s = hq k ρ (evq b ρ).stem (evq b ρ).val g s :=
  Val.act_zero _ rfl g s

theorem exq_node (i k : Items) (ρ : List O) :
    exq (.node i k) ρ = pv (fun s => ω^((evq k (ρ++[s])).val 0)) (hq i ρ) := rfl

theorem exq_req (c : ℕ) (i k : Items) (ρ : List O) :
    exq (.req c i k) ρ = pv (fun s => ω^((evq k (ρ++[s])).val (look (ρ++[s]) c))) (hq i ρ) := rfl

theorem exq_nil (ρ : List O) : exq (.nil : Items) ρ = fun _ _ _ _ => 0 := rfl
theorem exq_unit (i : Items) (l : Forest) (ρ : List O) : exq (.unit i l) ρ = fun _ _ _ _ => 0 := rfl
theorem exq_om (i : Items) (ρ : List O) : exq (.om i) ρ = fun _ _ _ _ => 0 := rfl

/-! ### Expansiveness -/

def Exps : {z : Zone} → Term z → Prop
  | .body, t => ∀ ρ, Raises (evq t ρ).stem
  | .forest, t => ∀ ρ, Exp (evq t ρ).op
  | _, t => ∀ ρ b, b ≤ (evq t ρ).val b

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
  | .body, .copy b k => fun ρ => mx_raises (pStem_raises _ (exps b ρ) _) _
  | .forest, .req c l k => fun ρ s => lt_Hier (exps l ρ) _ s
  | .body, .req c b k => fun ρ => exps b ρ
  | .roots, .req c i k | .kids, .req c i k | .items, .req c i k =>
    fun ρ b => (exps i ρ b).trans le_self_add
  | .items, .om i => fun ρ b => (exps i ρ b).trans (om_lt _).le
  | .forest, .kf => fun _ x => om_lt x

/-! ### Lift invariance -/

mutual
/-- **Lift invariance of `evq`.** -/
theorem evq_lift {c δ : ℕ} : ∀ {z} (t : Term z) {ρ ρ' : List O}, FRel c δ ρ ρ' →
    evq (t.lift c δ) ρ' = evq t ρ
  | z, .nil, ρ, ρ', _ => by cases z <;> rfl
  | z, .node i k, ρ, ρ', h => by
    have hk : ∀ s, evq (k.lift c δ) (ρ'++[s]) = evq k (ρ++[s]) := fun s => evq_lift k (h.push s)
    have hi := evq_lift i h
    have hk0 := evq_lift k h
    cases z <;> simp only [Term.lift, evq, hi, hk0, hk]
  | _, .unit i l, ρ, ρ', h => by simp only [Term.lift, evq, evq_lift i h, evq_lift l h]
  | _, .mark l b, ρ, ρ', h => by simp only [Term.lift, evq, evq_lift l h, evq_lift b h]
  | _, .copy b k, ρ, ρ', h => by
    have hk : ∀ s, evq (k.lift c δ) (ρ'++[s]) = evq k (ρ++[s]) := fun s => evq_lift k (h.push s)
    simp only [Term.lift, evq, evq_lift b h, exq_lift k h, hk]
  | z, .req r i k, ρ, ρ', h => by
    have hk : ∀ s, evq (k.lift c δ) (ρ'++[s]) = evq k (ρ++[s]) := fun s => evq_lift k (h.push s)
    have hl : ∀ s, look (ρ'++[s]) (if r < c then r else r + δ) = look (ρ++[s]) r :=
      fun s => (h.push s).lift r
    have hi := evq_lift i h
    have hk0 := evq_lift k h
    cases z <;> simp only [Term.lift, evq, hi, hk0, hk, hl, h.lift r]
  | _, .om i, ρ, ρ', h => by simp only [Term.lift, evq, evq_lift i h]
  | _, .kf, ρ, ρ', _ => rfl

/-- **Lift invariance of `exq`.** -/
theorem exq_lift {c δ : ℕ} : ∀ {z} (t : Term z) {ρ ρ' : List O}, FRel c δ ρ ρ' →
    exq (t.lift c δ) ρ' = exq t ρ
  | .items, .nil, _, _, _ => rfl
  | .items, .node i k, ρ, ρ', h => by
    have hk : ∀ s, evq (k.lift c δ) (ρ'++[s]) = evq k (ρ++[s]) := fun s => evq_lift k (h.push s)
    have hi : ∀ s, evq (i.lift c δ) (ρ'++[s]) = evq i (ρ++[s]) := fun s => evq_lift i (h.push s)
    simp only [Term.lift, exq, hk, hi, exq_lift i h]
  | .items, .unit _ _, _, _, _ => rfl
  | .items, .req r i k, ρ, ρ', h => by
    have hk : ∀ s, evq (k.lift c δ) (ρ'++[s]) = evq k (ρ++[s]) := fun s => evq_lift k (h.push s)
    have hi : ∀ s, evq (i.lift c δ) (ρ'++[s]) = evq i (ρ++[s]) := fun s => evq_lift i (h.push s)
    have hl : ∀ s, look (ρ'++[s]) (if r < c then r else r + δ) = look (ρ++[s]) r :=
      fun s => (h.push s).lift r
    simp only [Term.lift, exq, hk, hi, hl, exq_lift i h]
  | .items, .om _, _, _, _ => rfl
  | .roots, t, _, _, _ => by cases t <;> rfl
  | .kids, t, _, _, _ => by cases t <;> rfl
  | .forest, t, _, _, _ => by cases t <;> rfl
  | .body, t, _, _, _ => by cases t <;> rfl
end

theorem incq_lift {c δ : ℕ} (k : Items) {ρ ρ' : List O} (h : FRel c δ ρ ρ') :
    incq (k.lift c δ) ρ' = incq k ρ :=
  funext fun s => by simp only [incq, evq_lift k (h.push s)]

end LogicUnity.CrossRepo.Gain2PtOmegaValue

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.exps
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.evq_lift
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.exq_lift
