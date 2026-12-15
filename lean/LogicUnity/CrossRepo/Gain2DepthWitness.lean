import LogicUnity.CrossRepo.Gain2PtOmegaWitness

/-! **A deferred spine below `block`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-DEPTH-draft.md`).

`U k` is the unit tower `unit (… (unit nil nil) …) nil` of height `k`; `U 2` is the list of
A-R1008's `c7`. The witness

  `W = wrap (copy (copy nil (U 2)) (U 2))`

is a `Step0`-descendant of `block` (`desc_W`). Both heads carry the *unprocessed* list `U 2`.
When a head with list `U 2` is active, its list reaches the spine-limit-ready request
`req 0 (U 1) (node nil nil)` by moves; the `reqLeaf` limit there replicates the
point-reading request `req 0 · nil` into a spine of depth `2^m` (`nest m`). In `W` the
inner head keeps `U 2` until the outer head is consumed, so its spine depth is chosen
independently and later (`deferral`): for all `m m'`,

  `W ⇝* wrap (copy (copy nil (U 2)) (nest m)) ⇝* wrap (copy nil (nest m'))`.

`evq` gives the deferred head no extra reading at all (`exq_U`), and reads the
spine-limit-ready list as one layer of count `ω^(s+1)` (`exq_ready`), while the child
`nest m` has `2^m` layers of count `ω^s` (`exq_nest_succ`).

General tools: list contexts `LCtx` along the active spine of a head list, and the
reduction `U k ⇝* nil` in any such context (`reduceU`). -/
namespace LogicUnity.CrossRepo.Gain2DepthWitness

open Ordinal Relation
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap)
open LogicUnity.CrossRepo.DeepRequestsBound (wrap)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0 rtg_to0 Step.to0)
open LogicUnity.CrossRepo.Gain2CalibrationChain
open LogicUnity.CrossRepo.Gain2CalibrationStrict (Step)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq exq hq exq_unit exq_req)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (pv)
open LogicUnity.CrossRepo.DeepRequestsValue (look)

private abbrev O := Ordinal.{0}

/-- The frame of `block`'s outer unit. -/
abbrev F0 : Cap := ⟨none, .nil⟩

/-- The unit tower of height `k`. -/
def U : ℕ → Items
  | 0 => .nil
  | k+1 => .unit (U k) .nil

/-- The spine of `2^m` point-reading requests over `U 1`: the `reqLeaf` children. -/
def nest (m : ℕ) : Items := Term.rep (fun j => .req 0 j .nil) (2^m) (U 1)

/-- The deferred-spine witness. -/
def W : Roots := wrap (.copy (.copy .nil (U 2)) (U 2))

/-! ### Steps of a head list below `wrap` -/

theorem wmove {b : Body} {k k' : Items} (h : Term.Move [F0] (some 0) k k') :
    Step0 (wrap (.copy b k)) (wrap (.copy b k')) :=
  .move (.node (.node (.unit (.mark (.deep h)))))

theorem wlim {b : Body} {k : Items} {f : ℕ → Items} (h : Term.Lim k f) (m : ℕ) :
    Step0 (wrap (.copy b k)) (wrap (.copy b (f m))) :=
  Step0.lim (f := fun m => wrap (.copy b (f m))) m (.node (.node (.unit (.mark (.deep h)))))

/-- The copy-leaf children of a head, at the root. -/
theorem wleaf {b : Body} {x : Items} (m : ℕ) :
    Step0 (wrap (.copy b (.node x .nil))) (wrap (Term.rep (fun y => .copy y x) (2^m) b)) :=
  Step0.lim (f := fun m => wrap (Term.rep (fun y => .copy y x) (2^m) b)) m
    (.node (.node (.unit (.mark (.copyLeaf b x)))))

/-- A consumed head: its body becomes material of the empty frame list, and the marker
leaf of index 0 restores `wrap`. -/
theorem wconsume (b : Body) : ReflTransGen Step0 (wrap (.copy b .nil)) (wrap b) := by
  have h1 : Step0 (wrap (.copy b .nil))
      (.node .nil (.node .nil (.unit .nil (.mark .kf (.node b .nil))))) :=
    .move (.node (.node (.unit (.mark (Term.Move.copy (gs := []) (F := F0))))))
  have h2 : Step0 (.node .nil (.node .nil (.unit .nil (.mark .kf (.node b .nil))))) (wrap b) :=
    Step0.lim (f := fun m => .node .nil (.node .nil (.unit .nil
      (Term.rep (fun j => .mark j b) (2^m) .kf)))) 0 (.node (.node (.unit (.markLeaf .kf b))))
  exact (ReflTransGen.single h1).tail h2

/-! ### List contexts along the active spine -/

/-- Contexts of a head list in which the hole is the active list slot: the head list
itself, and the list slot of a level-0 request in an active list slot. -/
inductive LCtx : (Items → Items) → Prop
  | top : LCtx id
  | req {C : Items → Items} (J : Items) : LCtx C → LCtx (fun k => C (.req 0 J k))

theorem LCtx.move {C : Items → Items} (hC : LCtx C) {k k' : Items}
    (h : Term.Move [F0] (some 0) k k') : Term.Move [F0] (some 0) (C k) (C k') := by
  induction hC generalizing k k' with
  | top => exact h
  | req J _ ih => exact ih (.req h)

theorem LCtx.lim {C : Items → Items} (hC : LCtx C) {k : Items} {f : ℕ → Items}
    (h : Term.Lim k f) : Term.Lim (C k) (fun m => C (f m)) := by
  induction hC generalizing k f with
  | top => exact h
  | req J _ ih => exact ih (.req h)

theorem step_move {C : Items → Items} (hC : LCtx C) {b : Body} {k k' : Items}
    (h : Term.Move [F0] (some 0) k k') : Step0 (wrap (.copy b (C k))) (wrap (.copy b (C k'))) :=
  wmove (hC.move h)

theorem step_lim {C : Items → Items} (hC : LCtx C) {b : Body} {k : Items} {f : ℕ → Items}
    (h : Term.Lim k f) (m : ℕ) : Step0 (wrap (.copy b (C k))) (wrap (.copy b (C (f m)))) :=
  wlim (hC.lim h) m

/-- **Peeling**: a leaf `node x nil` in the active slot becomes `x` (limit index 0). -/
theorem peel {C : Items → Items} (hC : LCtx C) (b : Body) (x : Items) :
    Step0 (wrap (.copy b (C (.node x .nil)))) (wrap (.copy b (C x))) := by
  cases hC with
  | top => exact wleaf (b := b) (x := x) 0
  | req J hC' => exact step_lim hC' (Term.Lim.reqLeaf 0 J x) 0

/-- `unit0` in an active slot whose owner is a level-0 request or the head. -/
theorem unit0 {C : Items → Items} (hC : LCtx C) (b : Body) (i : Items) :
    Step0 (wrap (.copy b (C (.unit i .nil)))) (wrap (.copy b (C (.req 0 i i)))) :=
  step_move hC Term.Move.unit0

/-- An exposed level-0 request materializes the empty frame list. -/
theorem reqLeaf0 {C : Items → Items} (hC : LCtx C) (b : Body) (i : Items) :
    Step0 (wrap (.copy b (C (.req 0 i .nil)))) (wrap (.copy b (C (.node i .nil)))) :=
  step_move hC (Term.Move.reqLeaf (fs := [F0]) (c := 0) (i := i) (by decide))

/-- **A unit tower in an active slot reduces to the empty list** (all limit indices 0). -/
theorem reduceU : ∀ (k : ℕ) {C : Items → Items}, LCtx C → ∀ b : Body,
    ReflTransGen Step0 (wrap (.copy b (C (U k)))) (wrap (.copy b (C .nil)))
  | 0, _, _, _ => .refl
  | k+1, C, hC, b => by
    have a := unit0 hC b (U k)
    have r := reduceU k (LCtx.req (U k) hC) b
    have c := reqLeaf0 hC b (U k)
    have d := peel hC b (U k)
    exact (((((ReflTransGen.single a).trans r).tail c).tail d).trans (reduceU k hC b))

/-- One level down: a head with list `U (k+1)` reaches the leaf `node (U k) nil`. -/
theorem downU (k : ℕ) (b : Body) :
    ReflTransGen Step0 (wrap (.copy b (U (k+1)))) (wrap (.copy b (.node (U k) .nil))) := by
  have a := unit0 LCtx.top b (U k)
  have r := reduceU k (LCtx.req (U k) LCtx.top) b
  have c := reqLeaf0 LCtx.top b (U k)
  exact ((ReflTransGen.single a).trans r).tail c

/-! ### The witness -/

theorem c6_eq : c6 = wrap (.copy .nil (.unit .nil (.node .nil .nil))) := rfl

theorem rep_unit_four : Term.rep (fun j => Term.unit j .nil) (2^2) (.nil : Items) = U 4 := rfl

/-- **`W` is a `Step0`-descendant of `block`.** -/
theorem desc_W : ReflTransGen Step0 DeepRequests.Block.blockRoot W := by
  have a : Step0 c0 c1 := l0.2 ▸ Step0.lim 0 l0.1
  have b : Step0 c3 c4 := by
    obtain ⟨f, hf, e⟩ := l3
    exact e ▸ Step0.lim 0 hf
  have to6 : ReflTransGen Step0 DeepRequests.Block.blockRoot c6 :=
    (((ReflTransGen.single a).trans (rtg_to0 chain1)).tail b).trans
      ((ReflTransGen.single (Step.to0 s4)).tail (Step.to0 s5))
  have e4 : Step0 c6 (wrap (.copy .nil (U 4))) := by
    rw [c6_eq, ← rep_unit_four]
    exact wlim (Term.Lim.unitLeaf .nil .nil) 2
  have p3 : ReflTransGen Step0 (wrap (.copy .nil (U 4))) (wrap (.copy .nil (U 3))) :=
    (downU 3 .nil).tail (peel LCtx.top .nil (U 3))
  have p2 : Step0 (wrap (.copy .nil (.node (U 2) .nil))) W := wleaf (b := .nil) (x := U 2) 1
  exact (((to6.tail e4).trans p3).trans (downU 2 .nil)).tail p2

/-- **Unit towers of every height below `block`**: the `unitLeaf` index at `c6` fixes the
height `2^m` of the tower in the head list. -/
theorem desc_tower (m : ℕ) :
    ReflTransGen Step0 DeepRequests.Block.blockRoot (wrap (.copy .nil (U (2^m)))) := by
  have a : Step0 c0 c1 := l0.2 ▸ Step0.lim 0 l0.1
  have b : Step0 c3 c4 := by
    obtain ⟨f, hf, e⟩ := l3
    exact e ▸ Step0.lim 0 hf
  have to6 : ReflTransGen Step0 DeepRequests.Block.blockRoot c6 :=
    (((ReflTransGen.single a).trans (rtg_to0 chain1)).tail b).trans
      ((ReflTransGen.single (Step.to0 s4)).tail (Step.to0 s5))
  have e : ∀ n, Term.rep (fun j => Term.unit j .nil) n (.nil : Items) = U n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Term.rep_succ, ih]; rfl
  have e6 : Step0 c6 (wrap (.copy .nil (U (2^m)))) := by
    rw [c6_eq, ← e]
    exact wlim (Term.Lim.unitLeaf .nil .nil) m
  exact to6.tail e6

/-- **Deferral nesting**: a head with list `U (k+1)` becomes `2^n` heads with list `U k`,
each inert until the heads outside it are consumed. -/
theorem chain_down (k n : ℕ) (b : Body) :
    ReflTransGen Step0 (wrap (.copy b (U (k+1))))
      (wrap (Term.rep (fun y => .copy y (U k)) (2^n) b)) :=
  (downU k b).tail (wleaf n)

/-- The spine-limit-ready list of an active head with list `U 2`. -/
def ready : Items := .req 0 (U 1) (.node .nil .nil)

theorem to_ready (b : Body) :
    ReflTransGen Step0 (wrap (.copy b (U 2))) (wrap (.copy b ready)) := by
  have a := unit0 LCtx.top b (U 1)
  have c := unit0 (LCtx.req (U 1) LCtx.top) b .nil
  have d := reqLeaf0 (LCtx.req (U 1) LCtx.top) b .nil
  exact ((ReflTransGen.single a).tail c).tail d

theorem ready_lim : Term.Lim ready nest := Term.Lim.reqLeaf 0 (U 1) .nil

/-- A head with list `U 2` reaches the spine `nest m`, for every `m`. -/
theorem to_nest (b : Body) (m : ℕ) :
    ReflTransGen Step0 (wrap (.copy b (U 2))) (wrap (.copy b (nest m))) :=
  (to_ready b).tail (wlim ready_lim m)

/-- Every spine `nest m` in an active slot reduces to the empty list. -/
theorem reduce_rep : ∀ (n : ℕ) {C : Items → Items}, LCtx C → ∀ b : Body,
    ReflTransGen Step0 (wrap (.copy b (C (Term.rep (fun j => .req 0 j .nil) n (U 1)))))
      (wrap (.copy b (C .nil)))
  | 0, _, hC, b => reduceU 1 hC b
  | n+1, C, hC, b => by
    rw [Term.rep_succ]
    exact ((ReflTransGen.single (reqLeaf0 hC b _)).tail (peel hC b _)).trans
      (reduce_rep n hC b)

/-- **Deferral.** The outer head of `W` fixes its spine depth `2^m` while the inner head
keeps `U 2`; after the outer head is consumed, the inner head chooses its own depth
`2^m'`, independently of `m`. -/
theorem deferral (m m' : ℕ) :
    ReflTransGen Step0 W (wrap (.copy (.copy .nil (U 2)) (nest m))) ∧
    ReflTransGen Step0 (wrap (.copy (.copy .nil (U 2)) (nest m))) (wrap (.copy .nil (nest m'))) :=
  ⟨to_nest _ m,
    ((reduce_rep (2^m) LCtx.top _).trans (wconsume _)).trans (to_nest .nil m')⟩

/-- Both stages are below `block`. -/
theorem desc_nest_after (m m' : ℕ) :
    ReflTransGen Step0 DeepRequests.Block.blockRoot (wrap (.copy .nil (nest m'))) ∧
    ReflTransGen Step0 DeepRequests.Block.blockRoot
      (wrap (.copy (.copy .nil (U 2)) (nest m))) :=
  ⟨(desc_W.trans (deferral m m').1).trans (deferral m m').2, desc_W.trans (deferral m m').1⟩

/-! ### How `evq` reads the three lists -/

/-- **The deferred list has no extra reading.** -/
theorem exq_U (k : ℕ) (ρ : List O) : exq (U (k+1)) ρ = fun _ _ _ _ => 0 := exq_unit _ _ ρ

/-- The spine-limit-ready list is read as one layer of count `ω^(s+1)`. -/
theorem exq_ready : exq ready [] = pv (fun s => ω^(s+1)) (hq (U 1) []) := by
  rw [ready, exq_req]
  congr 1
  funext s
  show (ω : O)^(look ([]++[s]) 0 + ω^(0 : O)) = ω^(s+1)
  simp [look]

/-- Each layer of `nest m` has count `ω^s` at its own point. -/
theorem exq_nest_succ (i : Items) :
    exq (.req 0 i .nil) [] = pv (fun s => ω^s) (hq i []) := by
  rw [exq_req]
  rfl

/-- **The uniform family**: every spine depth is below gain 2 under `evq`, so the
supremum over the uniform choices is too (existing laws only). -/
theorem gain_two_ge_nest :
    (⨆ m, (evq (wrap (.copy .nil (nest m))) []).val 0) ≤ BOCutSeries.gain 2 :=
  Ordinal.iSup_le fun m =>
    LogicUnity.CrossRepo.Gain2PtOmegaWitness.evq_desc0_le (desc_nest_after 0 m).1

end LogicUnity.CrossRepo.Gain2DepthWitness

#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.desc_W
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.deferral
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.desc_nest_after
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.exq_ready
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.desc_tower
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.chain_down
#print axioms LogicUnity.CrossRepo.Gain2DepthWitness.gain_two_ge_nest
