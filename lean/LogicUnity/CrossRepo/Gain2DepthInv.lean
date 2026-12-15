import LogicUnity.CrossRepo.Gain2DepthWitness

/-! **The spine law: point-reading nesting is finite and changes only by replication**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-DEPTH-draft.md`).

`evq` reads a head list `k` through its *spine*, the chain of `node`/`req` constructors in
the sibling slot: `exq (node i k') ρ` and `exq (req c i k') ρ` are one `pv` layer, read at
its own point, over `hq i ρ`, and every other list has no extra reading. So the number of
point-reading layers that `evq` sees at a head is the natural number `sp k`, the same at
every point and every frame (`exq_eq_zero_of_sp`, `exq_spine`).

This file proves how `sp` evolves along the grammar.

* `Lim.rep_form` (every zone): every limit replicates **one** constructor finitely,
  `f m = C (rep g (2^m) x)`.
* `Move.spine` (Items): a move keeps the spine **and its sibling list `i` literally**, except
  `unit0`, which puts one layer over the unit's sibling list (`sp = sp i + 1`).
* `Lim.spine` (Items): a limit keeps the spine and the sibling list, except the two leaf
  limits at the spine top, which replicate the top element `2^m` times with the *same*
  list slot (`sp (f m) = sp i + 2^m`).
* `pointwise_select_le`: any per-point choice `d s` of a finite depth is below the
  pointwise supremum over finite depths.

Consequence (stated in the draft): a single term has a finite, point-independent layer
count at every head; adaptive (per-activation) choice of depth, as in
`Gain2DepthWitness.deferral`, realizes at most the pointwise supremum over finite
depths. A depth `≥ s` at the point `s` (a transfinite `D`-index) is not produced by any
spine. -/
namespace LogicUnity.CrossRepo.Gain2DepthInv

open Ordinal
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq exq hq exq_node exq_req)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (pv)

private abbrev O := Ordinal.{0}

/-- The spine length: `node`/`req` constructors along the sibling slot. -/
def sp : {z : Zone} → Term z → ℕ
  | _, .node i _ => sp i + 1
  | _, .req _ i _ => sp i + 1
  | _, _ => 0

/-- The sibling list under the spine top (the term itself off the spine). -/
def sib : {z : Zone} → Term z → Term z
  | _, .node i _ => i
  | _, .req _ i _ => i
  | _, t => t

theorem sp_X_items (form : Form) (i k : Items) : sp (Term.X form i k) = sp i + 1 := by
  cases form <;> rfl

theorem sib_X_items (form : Form) (i k : Items) : sib (Term.X form i k) = i := by
  cases form <;> rfl

theorem sp_rep_node (k : Items) : ∀ (n : ℕ) (i : Items),
    sp (Term.rep (fun j : Items => (Term.node (z := .items) j k)) n i) = sp i + n
  | 0, i => rfl
  | n+1, i => by rw [Term.rep_succ]; simp only [sp]; rw [sp_rep_node k n i]; rfl

theorem sp_rep_req (c : ℕ) (k : Items) : ∀ (n : ℕ) (i : Items),
    sp (Term.rep (fun j => Term.req c j k) n i) = sp i + n
  | 0, i => rfl
  | n+1, i => by rw [Term.rep_succ]; simp only [sp]; rw [sp_rep_req c k n i]; rfl

/-! ### The extra reading lives on the spine -/

/-- **Off the spine there is no extra reading.** -/
theorem exq_eq_zero_of_sp {k : Items} (h : sp k = 0) (ρ : List O) :
    exq k ρ = fun _ _ _ _ => 0 := by
  cases k with
  | nil => rfl
  | unit i l => rfl
  | om i => rfl
  | node i k' => simp [sp] at h
  | req c i k' => simp [sp] at h

/-- **One layer per spine element**: the extra reading of a spine element is one per-point
layer over the full reading `hq` of its sibling list, whose own extra reading is the rest
of the spine. -/
theorem exq_spine (k : Items) (ρ : List O) (h : 0 < sp k) :
    ∃ c : O → O, exq k ρ = pv c (hq (sib k) ρ) := by
  cases k with
  | nil => simp [sp] at h
  | unit i l => simp [sp] at h
  | om i => simp [sp] at h
  | node i k' => exact ⟨_, exq_node i k' ρ⟩
  | req c i k' => exact ⟨_, exq_req c i k' ρ⟩

/-! ### Every limit is one finite replication -/

/-- **Finite replication law.** Every limit child is a `2^m`-fold repetition of a single
constructor in a fixed one-hole context. -/
theorem Lim.rep_form {z : Zone} {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) :
    ∃ (z' : Zone) (C : Term z' → Term z) (g : Term z' → Term z') (x : Term z'),
      ∀ m, f m = C (Term.rep g (2^m) x) := by
  induction h with
  | @node z i k f _ ih =>
    obtain ⟨z', C, g, x, e⟩ := ih
    exact ⟨z', fun y => .node i (C y), g, x, fun m => by
      show Term.node i (f m) = _; rw [e m]⟩
  | @req z c i k f _ ih =>
    obtain ⟨z', C, g, x, e⟩ := ih
    exact ⟨z', fun y => .req c i (C y), g, x, fun m => by
      show Term.req c i (f m) = _; rw [e m]⟩
  | @unit i l f _ ih =>
    obtain ⟨z', C, g, x, e⟩ := ih
    exact ⟨z', fun y => .unit i (C y), g, x, fun m => by
      show Term.unit i (f m) = _; rw [e m]⟩
  | @mark l b f _ ih =>
    obtain ⟨z', C, g, x, e⟩ := ih
    exact ⟨z', fun y => .mark l (C y), g, x, fun m => by
      show Term.mark l (f m) = _; rw [e m]⟩
  | @deep b k f _ ih =>
    obtain ⟨z', C, g, x, e⟩ := ih
    exact ⟨z', fun y => .copy b (C y), g, x, fun m => by
      show Term.copy b (f m) = _; rw [e m]⟩
  | nodeLeaf i k => exact ⟨_, id, _, i, fun _ => rfl⟩
  | reqLeaf c i k => exact ⟨_, id, _, i, fun _ => rfl⟩
  | unitLeaf i l => exact ⟨_, id, _, i, fun _ => rfl⟩
  | markLeaf l b => exact ⟨_, id, _, l, fun _ => rfl⟩
  | copyLeaf b k => exact ⟨_, id, _, b, fun _ => rfl⟩

/-! ### The spine law for lists -/

/-- **Moves keep the spine and the sibling list**, except `unit0`, which adds one layer
over the unit's sibling list. -/
theorem Move.spine {fs : List Cap} {own : Form} {k k' : Items}
    (h : Term.Move fs own k k') :
    (sp k' = sp k ∧ (0 < sp k → sib k' = sib k)) ∨
      ∃ i, k = .unit i .nil ∧ sp k' = sp i + 1 ∧ sib k' = i := by
  cases h with
  | node _ => exact .inl ⟨rfl, fun _ => rfl⟩
  | req _ => exact .inl ⟨rfl, fun _ => rfl⟩
  | unit _ => exact .inl ⟨rfl, fun h => absurd h (by simp [sp])⟩
  | unit0 => exact .inr ⟨_, rfl, sp_X_items _ _ _, sib_X_items _ _ _⟩
  | reqLeaf hc =>
    exact .inl ⟨by rw [sp_X_items]; rfl, fun _ => by rw [sib_X_items]; rfl⟩
  | om => exact .inl ⟨rfl, fun h => absurd h (by simp [sp])⟩

/-- **Limits keep the spine and the sibling list**, except the leaf limits at the spine
top, which replicate the top element `2^m` times over the same sibling list with the same
list slot. -/
theorem Lim.spine {k : Items} {f : ℕ → Items} (h : Term.Lim k f) :
    (∀ m, sp (f m) = sp k) ∨
      ∃ (i k0 : Items) (g : Items → Items),
        (g = (fun j => .node j k0) ∨ ∃ c, g = (fun j => .req c j k0)) ∧
        sp k = sp i + 1 ∧ ∀ m, f m = Term.rep g (2^m) i ∧ sp (f m) = sp i + 2^m := by
  cases h with
  | node _ => exact .inl fun _ => rfl
  | req _ => exact .inl fun _ => rfl
  | unit _ => exact .inl fun _ => rfl
  | nodeLeaf i k0 =>
    exact .inr ⟨i, k0, _, .inl rfl, rfl, fun m => ⟨rfl, sp_rep_node k0 _ i⟩⟩
  | reqLeaf c i k0 =>
    exact .inr ⟨i, k0, _, .inr ⟨c, rfl⟩, rfl, fun m => ⟨rfl, sp_rep_req c k0 _ i⟩⟩
  | unitLeaf i l =>
    refine .inl fun m => ?_
    show sp (Term.rep (fun j => Term.unit j l) (2^m) i) = 0
    obtain ⟨n, hn⟩ : ∃ n, 2^m = n+1 := ⟨2^m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    rw [hn, Term.rep_succ]; rfl

/-- In the list-slot cases the sibling list is literally unchanged. -/
theorem Lim.sib_of_slot {k : Items} {f : ℕ → Items} (h : Term.Lim k f)
    (hk : ∀ i k0, k ≠ .node i (.node k0 .nil)) (hk' : ∀ c i k0, k ≠ .req c i (.node k0 .nil)) :
    ∀ m, sib (f m) = sib k ∨ sp (f m) = 0 := by
  cases h with
  | node _ => exact fun _ => .inl rfl
  | req _ => exact fun _ => .inl rfl
  | unit _ => exact fun _ => .inr rfl
  | nodeLeaf i k0 => exact absurd rfl (hk i k0)
  | reqLeaf c i k0 => exact absurd rfl (hk' c i k0)
  | unitLeaf i l =>
    intro m
    refine .inr ?_
    obtain ⟨n, hn⟩ : ∃ n, 2^m = n+1 := ⟨2^m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    show sp (Term.rep (fun j => Term.unit j l) (2^m) i) = 0
    rw [hn, Term.rep_succ]; rfl

/-! ### Per-point selection of a finite depth -/

/-- **A per-point choice of finite depth is below the pointwise supremum over finite
depths.** For any family of readings `L n` indexed by finite depth and any selection
`d : O → ℕ`, `L (d s) s ≤ ⨆ n, L n s`. -/
theorem pointwise_select_le (L : ℕ → O → O) (d : O → ℕ) (s : O) :
    L (d s) s ≤ ⨆ n, L n s :=
  Ordinal.le_iSup (fun n => L n s) (d s)

end LogicUnity.CrossRepo.Gain2DepthInv

#print axioms LogicUnity.CrossRepo.Gain2DepthInv.Lim.rep_form
#print axioms LogicUnity.CrossRepo.Gain2DepthInv.Move.spine
#print axioms LogicUnity.CrossRepo.Gain2DepthInv.Lim.spine
#print axioms LogicUnity.CrossRepo.Gain2DepthInv.exq_eq_zero_of_sp
#print axioms LogicUnity.CrossRepo.Gain2DepthInv.pointwise_select_le
