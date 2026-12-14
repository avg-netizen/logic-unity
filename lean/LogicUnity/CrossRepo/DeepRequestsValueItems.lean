import LogicUnity.CrossRepo.DeepRequestsValue

/-! The base-indexed valuation `ev` restricts to DeepItems' `Term.eval` on the embedded
DeepItems fragment (every DeepItems term without the foreign atom `omega`), for every
list of frame values. -/
namespace LogicUnity.CrossRepo.DeepRequestsValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer iter_zero iter_one)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)

/-- A list of the `kids` zone read as an Items list (under a copy head). -/
def toItems : Term .kids → Items
  | .nil => .nil
  | .node i k => .node (toItems i) k
  | .req c i k => .req c (toItems i) k

theorem toItems_val : ∀ (u : Term .kids) (ρ : List O) (b : O),
    (ev (toItems u) ρ).val b = b + (ev u ρ).val 0
  | .nil, _, b => by simp [toItems,ev]
  | .node i k, ρ, b => by
    simp only [toItems,ev]
    rw [toItems_val i]; exact add_assoc ..
  | .req c i k, ρ, b => by
    simp only [toItems,ev]
    rw [toItems_val i]; exact add_assoc ..

/-- DeepItems terms in the request grammar. `omega` has no counterpart (it is excluded
by `NoOm`). -/
def emb : {z : Zone} → DeepItems.Term z → Term z
  | _, .nil => .nil
  | _, .node i k => .node (emb i) (emb k)
  | _, .unit i l => .unit (emb i) (emb l)
  | _, .mark l b => .mark (emb l) (emb b)
  | _, .copy b k => .copy (emb b) (toItems (emb k))
  | _, .omega => .nil
  | _, .om i => .om (emb i)
  | _, .kf => .kf

def NoOm : {z : Zone} → DeepItems.Term z → Prop
  | _, .nil => True
  | _, .node i k => NoOm i ∧ NoOm k
  | _, .unit i l => NoOm i ∧ NoOm l
  | _, .mark l b => NoOm l ∧ NoOm b
  | _, .copy b k => NoOm b ∧ NoOm k
  | _, .omega => False
  | _, .om i => NoOm i
  | _, .kf => True

/-- What "agrees with DeepItems" means in each zone. -/
def Red : {z : Zone} → DeepItems.Term z → Prop
  | .body, t => ∀ ρ, (ev (emb t) ρ).val = (fun _ => t.eval.val) ∧ (ev (emb t) ρ).stem = t.eval.stem
  | .forest, t => ∀ ρ, (ev (emb t) ρ).op = t.eval.op
  | _, t => ∀ ρ, (ev (emb t) ρ).val 0 = t.eval.val

open LogicUnity.CrossRepo.DeepItems.Term (eval) in
set_option linter.unusedVariables false in
/-- **Reduction to DeepItems.** On every `omega`-free DeepItems term and for every list of
frame values, `ev` is DeepItems' `Term.eval`: the plain value at base 0, the forest
operator, and the body count and stem. In particular, under a copy head the increment
`val_s k - s` of an embedded list of nodes is its DeepItems value, for every point `s`. -/
theorem red : ∀ {z : Zone} (t : DeepItems.Term z), NoOm t → Red t
  | .body, .nil, _ => fun _ => ⟨by simp [emb,ev,eval],by simp [emb,ev,eval]⟩
  | .forest, .nil, _ => fun _ => by simp [emb,ev,eval]
  | .roots, .nil, _ | .kids, .nil, _ | .items, .nil, _ => fun _ => by simp [emb,ev,eval]
  | .forest, .node l k, h => fun ρ => by
    simp only [NoOm] at h
    funext s
    simp only [emb,ev,eval]
    rw [red l h.1 ρ,red k h.2 (ρ++[s])]
  | .body, .node b k, h => fun ρ => by
    simp only [NoOm] at h
    have hb := red b h.1 ρ
    refine ⟨?_,by simp only [emb,ev,eval]; exact hb.2⟩
    funext s
    simp only [emb,ev,eval]
    rw [hb.1,red k h.2 (ρ++[s])]
  | .roots, .node i k, h | .kids, .node i k, h | .items, .node i k, h => fun ρ => by
    simp only [NoOm] at h
    simp only [emb,ev,eval]
    rw [red i h.1 ρ,red k h.2 ρ]
  | .items, .unit i l, h => fun ρ => by
    simp only [NoOm] at h
    simp only [emb,ev,eval]
    rw [red i h.1 ρ,red l h.2 ρ]
  | .forest, .mark l b, h => fun ρ => by
    simp only [NoOm] at h
    have hb := red b h.2 ρ
    funext s
    simp only [emb,ev,eval,Val.act,LogicUnity.Lanes.AstraA3.Data.act]
    rw [hb.1,hb.2,red l h.1 ρ]
  | .body, .copy b k, h => fun ρ => by
    simp only [NoOm] at h
    have hb := red b h.1 ρ
    refine ⟨by simp [emb,ev,eval],?_⟩
    funext g s
    simp only [emb,ev,eval]
    rw [toItems_val,red k h.2 (ρ++[s]),Ordinal.add_sub_cancel,hb.1,hb.2]
  | .items, .om i, h => fun ρ => by
    simp only [NoOm] at h
    simp only [emb,ev,eval,LogicUnity.Lanes.AstraA3.Data.act,opow_zero,iter_one,zero_add]
    rw [red i h ρ]
  | .forest, .kf, _ => fun _ => by
    funext x
    simp only [emb,ev,eval,LogicUnity.Lanes.AstraA3.Data.act,opow_zero,iter_one,zero_add]
  | .items, .omega, h => h.elim

/-- On the embedded fragment the increment under a copy head is the constant DeepItems
value, so the copy-leaf law of `ev` holds there (`copyLeaf_law_const`). -/
theorem incr_emb (k : DeepItems.Term .kids) (hk : NoOm k) (ρ : List O) :
    incr (toItems (emb k)) ρ = fun _ => k.eval.val := by
  funext s
  simp only [incr]
  rw [toItems_val,red k hk (ρ++[s]),Ordinal.add_sub_cancel]

theorem copyLeaf_law_emb (b : DeepItems.Term .body) (k : DeepItems.Term .kids) (hb : NoOm b)
    (hk : NoOm k) (ρ : List O) {g : Op} (hg : Exp g) (s : O) :
    LogicUnity.Lanes.AstraA3.Approaches
      (fun m => (ev (Term.rep (fun x => .copy x (toItems (emb k))) (2^m) (emb b)) ρ).act g s)
      ((ev (.copy (emb b) (.node (toItems (emb k)) .nil)) ρ).act g s) :=
  copyLeaf_law_const _ _ ρ (incr_emb k hk ρ) (red b hb ρ).1 hg s

end LogicUnity.CrossRepo.DeepRequestsValue

#print axioms LogicUnity.CrossRepo.DeepRequestsValue.red
#print axioms LogicUnity.CrossRepo.DeepRequestsValue.copyLeaf_law_emb
