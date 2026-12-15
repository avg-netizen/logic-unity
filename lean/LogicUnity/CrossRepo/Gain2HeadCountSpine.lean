import LogicUnity.CrossRepo.DeepRequestsValue

/-! **The head count of a stem is syntactic** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-HEADCOUNT-draft.md`).

`spine b` counts the copy heads on the body spine of `b` (through `copy`, and through the
siblings of body `node`/`req`). Laws:

* `stem_isChain`: the A-R994 stem of every body is a chain of exactly `spine b` copy heads
  `pStem A S V` over `Delta`, with point-dependent increments `A` and counts `V` read off
  the lists. Lists enter only through `A` and `V`; they never add a head.
* `move_copy`, `lim_copy`: a copy head's body is inert. A move at a copy head either moves
  inside its list or (empty list) exposes the body as the sibling of a node/request; a limit
  either acts inside the list or is the copy-leaf rule, which stacks `2^m` heads on the body.
* `spine_move_body`, `spine_lim_body`: along the grammar's moves and limits in the body
  zone the spine is unchanged, except the copy move (one head fewer) and the copy-leaf
  limit (child `m` has `2^m - 1` heads more). So the number of heads of every stem in a
  `Step0`-descendant is fixed by the limit indices chosen at the roots.
* `spine_lift`: materialized copies carry the same spines. -/
namespace LogicUnity.CrossRepo.Gain2HeadCountSpine

open Ordinal LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)

/-- The number of copy heads on the body spine. Only the body zone has heads. -/
def spine : {z : Zone} → Term z → ℕ
  | .body, .copy b _ => spine b + 1
  | .body, .node b _ => spine b
  | .body, .req _ b _ => spine b
  | _, _ => 0

@[simp] theorem spine_nil : spine (.nil : Body) = 0 := rfl
@[simp] theorem spine_copy (b : Body) (k : Items) : spine (.copy b k) = spine b + 1 := rfl
@[simp] theorem spine_node (b : Body) (k : Items) : spine (.node b k : Body) = spine b := rfl
@[simp] theorem spine_req (c : ℕ) (b : Body) (k : Items) : spine (.req c b k : Body) = spine b :=
  rfl

/-- A chain of `n` point-dependent copy heads over `Delta`. -/
inductive IsChain : ℕ → Transformer → Prop
  | base : IsChain 0 Delta
  | head {n : ℕ} {S : Transformer} (A V : O → O) : IsChain n S → IsChain (n+1) (pStem A S V)

/-- **The stem of every body is a chain of exactly `spine b` heads.** -/
theorem stem_isChain : ∀ (b : Body) (ρ : List O), IsChain (spine b) (ev b ρ).stem
  | .nil, _ => .base
  | .node b _, ρ => stem_isChain b ρ
  | .req _ b _, ρ => stem_isChain b ρ
  | .copy b k, ρ => by
    rw [spine_copy, copy_stem]
    exact .head _ _ (stem_isChain b ρ)

/-- `rep (copy · k) n b` stacks `n` heads on `b`. -/
theorem spine_rep_copy (k : Items) (b : Body) :
    ∀ n, spine (Term.rep (fun x => .copy x k) n b) = spine b + n
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ, spine_copy, spine_rep_copy k b n]; rfl

theorem spine_rep_node (k : Items) (b : Body) :
    ∀ n, spine (Term.rep (fun x => (.node x k : Body)) n b) = spine b
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ, spine_node, spine_rep_node k b n]

theorem spine_rep_req (c : ℕ) (k : Items) (b : Body) :
    ∀ n, spine (Term.rep (fun x => (.req c x k : Body)) n b) = spine b
  | 0 => rfl
  | n+1 => by rw [Term.rep_succ, spine_req, spine_rep_req c k b n]

/-- Lifting request levels does not change spines. -/
theorem spine_lift (a δ : ℕ) : ∀ {z : Zone} (t : Term z), spine (t.lift a δ) = spine t
  | .body, .nil => rfl
  | .body, .node b _ => by simp only [Term.lift, spine_node]; exact spine_lift a δ b
  | .body, .req _ b _ => by simp only [Term.lift, spine_req]; exact spine_lift a δ b
  | .body, .copy b _ => by simp only [Term.lift, spine_copy]; rw [spine_lift a δ b]
  | .roots, t | .kids, t | .items, t | .forest, t => by cases t <;> rfl

/-- Materializing in the body zone keeps the spine of the siblings. -/
theorem spine_X_body (f : Form) (b : Body) (L : Items) :
    spine (Term.X (z := .body) f b L) = spine b := by
  cases f <;> rfl

/-! ### Copy bodies are inert -/

/-- **A move at a copy head** acts inside its list, or (empty list) exposes the body. -/
theorem move_copy {fs : List Cap} {own : Form} {b : Body} {k : Items} {u : Body}
    (h : Term.Move fs own (.copy b k) u) :
    (∃ k', Term.Move fs (some (fs.length-1)) k k' ∧ u = .copy b k') ∨
      (k = .nil ∧ ∃ (gs : List Cap) (F : Cap), fs = gs ++ [F] ∧
        u = Term.X F.form b (F.list.lift gs.length 1)) := by
  cases h with
  | deep h => exact Or.inl ⟨_, h, rfl⟩
  | copy => exact Or.inr ⟨rfl, _, _, rfl, rfl⟩

/-- **A limit at a copy head** acts inside its list, or is the copy-leaf rule. -/
theorem lim_copy {b : Body} {k : Items} {f : ℕ → Body} (h : Term.Lim (.copy b k) f) :
    (∃ g : ℕ → Items, Term.Lim k g ∧ f = fun m => .copy b (g m)) ∨
      (∃ k0, k = .node k0 .nil ∧ f = fun m => Term.rep (fun x => .copy x k0) (2^m) b) := by
  cases h with
  | deep h => exact Or.inl ⟨_, h, rfl⟩
  | copyLeaf => exact Or.inr ⟨_, rfl, rfl⟩

/-! ### Spines along body moves and limits -/

/-- **Body moves keep the spine, except the copy move, which removes one head.** -/
theorem spine_move_body {fs : List Cap} {own : Form} {t u : Body}
    (h : Term.Move fs own t u) :
    spine u = spine t ∨ (∃ b, t = .copy b .nil ∧ spine u = spine b) := by
  cases h with
  | node _ => exact Or.inl rfl
  | req _ => exact Or.inl rfl
  | deep _ => exact Or.inl rfl
  | copy => exact Or.inr ⟨_, rfl, spine_X_body _ _ _⟩
  | reqLeaf _ => exact Or.inl (spine_X_body _ _ _)

/-- **Body limits keep the spine, except the copy-leaf limit, whose child `m` carries
`2^m - 1` more heads.** -/
theorem spine_lim_body {t : Body} {f : ℕ → Body} (h : Term.Lim t f) :
    (∀ m, spine (f m) = spine t) ∨
      (∃ b k, t = .copy b (.node k .nil) ∧ ∀ m, spine (f m) + 1 = spine t + 2^m) := by
  cases h with
  | node _ => exact Or.inl fun _ => rfl
  | req _ => exact Or.inl fun _ => rfl
  | deep _ => exact Or.inl fun _ => rfl
  | nodeLeaf i k => exact Or.inl fun m => spine_rep_node k i (2^m)
  | reqLeaf c i k => exact Or.inl fun m => spine_rep_req c k i (2^m)
  | copyLeaf b k =>
    refine Or.inr ⟨b, k, rfl, fun m => ?_⟩
    change spine (Term.rep (fun x => .copy x k) (2^m) b) + 1 = spine b + 1 + 2^m
    rw [spine_rep_copy]; omega

end LogicUnity.CrossRepo.Gain2HeadCountSpine

#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.stem_isChain
#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.move_copy
#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.lim_copy
#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.spine_lift
#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.spine_move_body
#print axioms LogicUnity.CrossRepo.Gain2HeadCountSpine.spine_lim_body
