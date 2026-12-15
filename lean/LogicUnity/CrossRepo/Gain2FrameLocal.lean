import LogicUnity.CrossRepo.Gain2FrameCompose
import LogicUnity.CrossRepo.Gain2DepthInv

/-! **The frame law for `evq`: frames feed counts, not layers** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-FRAME-draft.md`).

In `evq` a frame enters only through `look ρ c`, the base at which a request's list slot
is read. This file proves three things about that.

* **Locality** (`evq_local`, `exq_local`, mutual): the reading of a term depends only on
  the frames it may name (`Agree A`, with `A` its scope). No other frame is read, at any
  depth, through any push.
* **Frozen layers** (`frozen_of_scoped_node`, `frozen_of_scoped_req`): at a copy head
  with outer frames `ρ` and point `s` (the head's own frame, index `ρ.length`), a spine
  layer whose list slot is scoped to the *outer* frames, and whose request level (for
  `req c`) is outer, has a trailing count independent of the point (`FT`). Then the
  layer is `pdeep τ` with one ordinal `τ` (`exq_frozen`).
* **Collapse** (`frozen_collapse`): a run of frozen layers at the top of a spine is at
  most **one** frozen layer, with the sum of the counts, over the first live layer
  (`fz`, `tz`). By `frozen_le_live`, from the threshold `σ` with `τ ≤ ω^σ` on, that one
  layer is at most a single layer of count `ω^s` (the `Ψ` layer of A-R1034).
* **Blind domination** (`exq_le_blind`, `hq_le_blind`, `exb_relevel`): from any threshold
  above the outer frames, a head's reading is at most its *frame-blind* reading, in which
  every outer frame is read as the head's own point; there the level of a request is
  irrelevant (`req c` reads what `req n` reads).

So outer frames can raise the *size* of a count (a value, possibly a large one) but not
the number of layers read at the head's point. Together with A-R1039's spine law
(`Gain2DepthInv`) the point-reading layers of a head are its live spine layers, at most
`sp k`, plus at most one frozen layer per run. -/
namespace LogicUnity.CrossRepo.Gain2FrameLocal

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val look)
open LogicUnity.CrossRepo.DeepRequestsBound (look_left look_snoc look_beyond)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep
open LogicUnity.CrossRepo.Gain2PtOmegaValue
open LogicUnity.CrossRepo.Gain2FrameCompose

private abbrev O := Ordinal.{0}

/-! ### Locality -/

/-- Two frame stacks of the same length that agree on the levels in `A`. -/
def Agree (A : ℕ → Prop) (ρ ρ' : List O) : Prop :=
  ρ.length = ρ'.length ∧ ∀ c, A c → look ρ c = look ρ' c

theorem Agree.push {A : ℕ → Prop} {ρ ρ' : List O} (h : Agree A ρ ρ') (s : O) :
    Agree A (ρ ++ [s]) (ρ' ++ [s]) := by
  refine ⟨by simp [h.1], fun c hc => ?_⟩
  rcases lt_trichotomy c ρ.length with lt | rfl | gt
  · rw [look_left _ lt, look_left _ (h.1 ▸ lt)]; exact h.2 c hc
  · have e := look_snoc ρ' s
    rw [← h.1] at e
    rw [look_snoc, e]
  · have := h.1
    rw [look_beyond (by simp; omega), look_beyond (by simp; omega)]

/-- A marker body also admits the unit's own frame, which lies beyond the stack. -/
theorem Agree.mark {A : ℕ → Prop} {ρ ρ' : List O} {n : ℕ} (h : Agree A ρ ρ')
    (hn : ρ.length + 1 = n) : Agree (fun r => A r ∨ r + 1 = n) ρ ρ' := by
  refine ⟨h.1, fun c hc => ?_⟩
  rcases hc with hc | hc
  · exact h.2 c hc
  · rw [look_beyond (by omega), look_beyond (by rw [← h.1]; omega)]

/-- The stack length in each zone, against the scoping counter `n` of `Term.Ok`: lists
are read at `n` frames, forests and bodies at `n - 1` (their point is frame `n - 1`). -/
def ZL : Zone → ℕ → ℕ → Prop
  | .forest, l, n => l + 1 = n
  | .body, l, n => l + 1 = n
  | _, l, n => l = n

mutual
/-- **Locality of `evq`.** -/
theorem evq_local : ∀ {z : Zone} (t : Term z) {A : ℕ → Prop} {n : ℕ} {ρ ρ' : List O},
    t.Ok A n → ZL z ρ.length n → Agree A ρ ρ' → evq t ρ = evq t ρ'
  | z, .nil, _, _, _, _, _, _, _ => by cases z <;> rfl
  | .forest, .node l k, _, _, ρ, ρ', ht, hz, h => by
    have hl := evq_local l ht.1 hz h
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2 (by simp only [ZL, Zone.under] at hz ⊢; simpa using hz) (h.push s)
    simp only [evq, hl, hk]
  | .body, .node b k, _, _, ρ, ρ', ht, hz, h => by
    have hb := evq_local b ht.1 hz h
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2 (by simp only [ZL, Zone.under] at hz ⊢; simpa using hz) (h.push s)
    simp only [evq, hb, hk]
  | .roots, .node i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.1 hz h, evq_local k ht.2 hz h]
  | .kids, .node i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.1 hz h, evq_local k ht.2 hz h]
  | .items, .node i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.1 hz h, evq_local k ht.2 hz h]
  | .items, .unit i l, _, _, _, _, ht, hz, h => by
    have hl := evq_local l ht.2 (by simp only [ZL] at hz ⊢; omega) h
    simp only [evq, evq_local i ht.1 hz h, hl]
  | .forest, .mark l b, _, n, ρ, _, ht, hz, h => by
    have hb := evq_local b ht.2 hz (h.mark (n := n) hz)
    simp only [evq, evq_local l ht.1 hz h, hb]
  | .body, .copy b k, _, _, ρ, ρ', ht, hz, h => by
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2 (by simp only [ZL] at hz ⊢; simpa using hz) (h.push s)
    simp only [evq, evq_local b ht.1 hz h, exq_local k ht.2 hz h, hk]
  | .forest, .req c l k, _, _, ρ, ρ', ht, hz, h => by
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2.2 (by simp only [ZL] at hz ⊢; simpa using hz) (h.push s)
    have hc : ∀ s, look (ρ++[s]) c = look (ρ'++[s]) c := fun s => (h.push s).2 c ht.1
    simp only [evq, evq_local l ht.2.1 hz h, hk, hc]
  | .body, .req c b k, _, _, ρ, ρ', ht, hz, h => by
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2.2 (by simp only [ZL] at hz ⊢; simpa using hz) (h.push s)
    have hc : ∀ s, look (ρ++[s]) c = look (ρ'++[s]) c := fun s => (h.push s).2 c ht.1
    simp only [evq, evq_local b ht.2.1 hz h, hk, hc]
  | .roots, .req c i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.2.1 hz h, evq_local k ht.2.2 hz h, h.2 c ht.1]
  | .kids, .req c i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.2.1 hz h, evq_local k ht.2.2 hz h, h.2 c ht.1]
  | .items, .req c i k, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht.2.1 hz h, evq_local k ht.2.2 hz h, h.2 c ht.1]
  | .items, .om i, _, _, _, _, ht, hz, h => by
    simp only [evq, evq_local i ht hz h]
  | .forest, .kf, _, _, _, _, _, _, _ => rfl

/-- **Locality of the extra reading** (outer frames `ρ`; the head's point is frame
`ρ.length`). -/
theorem exq_local : ∀ {z : Zone} (t : Term z) {A : ℕ → Prop} {n : ℕ} {ρ ρ' : List O},
    t.Ok A n → ρ.length + 1 = n → Agree A ρ ρ' → exq t ρ = exq t ρ'
  | .items, .nil, _, _, _, _, _, _, _ => rfl
  | .items, .node i k, _, _, ρ, ρ', ht, hn, h => by
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2 (by simp only [ZL, Zone.under]; simpa using hn) (h.push s)
    have hi : ∀ s, evq i (ρ++[s]) = evq i (ρ'++[s]) := fun s =>
      evq_local i ht.1 (by simp only [ZL]; simpa using hn) (h.push s)
    simp only [exq, hk, hi, exq_local i ht.1 hn h]
  | .items, .unit _ _, _, _, _, _, _, _, _ => rfl
  | .items, .req c i k, _, _, ρ, ρ', ht, hn, h => by
    have hk : ∀ s, evq k (ρ++[s]) = evq k (ρ'++[s]) := fun s =>
      evq_local k ht.2.2 (by simp only [ZL]; simpa using hn) (h.push s)
    have hi : ∀ s, evq i (ρ++[s]) = evq i (ρ'++[s]) := fun s =>
      evq_local i ht.2.1 (by simp only [ZL]; simpa using hn) (h.push s)
    have hc : ∀ s, look (ρ++[s]) c = look (ρ'++[s]) c := fun s => (h.push s).2 c ht.1
    simp only [exq, hk, hi, hc, exq_local i ht.2.1 hn h]
  | .items, .om _, _, _, _, _, _, _, _ => rfl
  | .roots, t, _, _, _, _, _, _, _ => by cases t <;> rfl
  | .kids, t, _, _, _, _, _, _, _ => by cases t <;> rfl
  | .forest, t, _, _, _, _, _, _, _ => by cases t <;> rfl
  | .body, t, _, _, _, _, _, _, _ => by cases t <;> rfl
end

/-! ### Frozen layers -/

/-- The top layer of a spine has a trailing count independent of the head's point. -/
def FT : {z : Zone} → Term z → List O → Prop
  | .items, .node _ k, ρ => ∀ s, (evq k (ρ++[s])).val 0 = (evq k (ρ++[0])).val 0
  | .items, .req c _ k, ρ => ∀ s,
      (evq k (ρ++[s])).val (look (ρ++[s]) c) = (evq k (ρ++[0])).val (look (ρ++[0]) c)
  | _, _, _ => False

/-- The value of that frozen count. -/
noncomputable def topc : {z : Zone} → Term z → List O → O
  | .items, .node _ k, ρ => ω^((evq k (ρ++[0])).val 0)
  | .items, .req c _ k, ρ => ω^((evq k (ρ++[0])).val (look (ρ++[0]) c))
  | _, _, _ => 0

/-- The frames the outer stack and the head's point share agree off the point. -/
theorem agree_point {A : ℕ → Prop} {ρ : List O} (hA : ¬ A ρ.length) (s s' : O) :
    Agree A (ρ ++ [s]) (ρ ++ [s']) := by
  refine ⟨by simp, fun c hc => ?_⟩
  rcases lt_trichotomy c ρ.length with lt | rfl | gt
  · rw [look_left _ lt, look_left _ lt]
  · exact absurd hc hA
  · rw [look_beyond (by simp; omega), look_beyond (by simp; omega)]

/-- **A layer whose list slot is scoped to the outer frames is frozen.** -/
theorem frozen_of_scoped_node {i k : Items} {A : ℕ → Prop} {ρ : List O}
    (hk : k.Ok A (ρ.length + 1)) (hA : ¬ A ρ.length) : FT (.node i k) ρ := fun s =>
  congrArg (fun v : Val => v.val 0) (evq_local k hk (by simp [ZL]) (agree_point hA s 0))

/-- The same for a request layer reading an outer frame `c < ρ.length`. -/
theorem frozen_of_scoped_req {c : ℕ} {i k : Items} {A : ℕ → Prop} {ρ : List O}
    (hc : c < ρ.length) (hk : k.Ok A (ρ.length + 1)) (hA : ¬ A ρ.length) :
    FT (.req c i k) ρ := fun s => by
  have e := evq_local k hk (by simp [ZL]) (agree_point hA s 0)
  have l1 : look (ρ++[s]) c = look (ρ++[0]) c := by rw [look_left _ hc, look_left _ hc]
  exact (congrArg (fun v : Val => v.val (look (ρ++[s]) c)) e).trans
    (congrArg (evq k (ρ++[0])).val l1)

/-- **A frozen top layer is `pdeep` with one ordinal count.** -/
theorem exq_frozen {k : Items} {ρ : List O} (hF : FT k ρ) :
    exq k ρ = pdeep (topc k ρ) (hq (Gain2DepthInv.sib k) ρ) := by
  match k, hF with
  | .node i k', hF =>
    have e : (fun s => ω^((evq k' (ρ++[s])).val 0)) = fun _ => ω^((evq k' (ρ++[0])).val 0) :=
      funext fun s => by rw [hF s]
    rw [exq_node]; exact congrArg (fun c => pv c (hq i ρ)) e
  | .req c i k', hF =>
    have e : (fun s => ω^((evq k' (ρ++[s])).val (look (ρ++[s]) c))) =
        fun _ => ω^((evq k' (ρ++[0])).val (look (ρ++[0]) c)) :=
      funext fun s => by rw [hF s]
    rw [exq_req]; exact congrArg (fun c => pv c (hq i ρ)) e

/-! ### Collapse of frozen runs -/

attribute [local instance] Classical.propDecidable

/-- The base of a collapsed frozen run: the plain heads of the run, over the first live
layer's reading (or over nothing). -/
noncomputable def fz : {z : Zone} → Term z → List O → Map
  | .items, .node i _, ρ => hd (incq i ρ) (if FT i ρ then fz i ρ else exq i ρ)
  | .items, .req _ i _, ρ => hd (incq i ρ) (if FT i ρ then fz i ρ else exq i ρ)
  | _, _, _ => fun _ _ _ _ => 0

/-- The summed count of a frozen run. -/
noncomputable def tz : {z : Zone} → Term z → List O → O
  | .items, .node i k, ρ => (if FT i ρ then tz i ρ else 0) + ω^((evq k (ρ++[0])).val 0)
  | .items, .req c i k, ρ =>
      (if FT i ρ then tz i ρ else 0) + ω^((evq k (ρ++[0])).val (look (ρ++[0]) c))
  | _, _, _ => 0

private theorem collapse_step {i : Items} {ρ : List O} {σ τ : O}
    (ih : FT i ρ → MLe σ (exq i ρ) (pdeep (tz i ρ) (fz i ρ)) ∧ RMap (fz i ρ)) :
    MLe σ (pdeep τ (hq i ρ))
      (pdeep ((if FT i ρ then tz i ρ else 0) + τ)
        (hd (incq i ρ) (if FT i ρ then fz i ρ else exq i ρ))) ∧
      RMap (hd (incq i ρ) (if FT i ρ then fz i ρ else exq i ρ)) := by
  by_cases hFi : FT i ρ
  · obtain ⟨hle, hR⟩ := ih hFi
    simp only [if_pos hFi]
    have hP : RMap (hd (incq i ρ) (pdeep (tz i ρ) (fz i ρ))) :=
      hd_rmap (incq_monotone i ρ) (rmap_wmap (pdeep_rmap hR _))
    have s1 : MLe σ (hq i ρ) (hd (incq i ρ) (pdeep (tz i ρ) (fz i ρ))) :=
      hd_le (fun _ => le_rfl) hle
    exact ⟨mle_trans (pdeep_le_same (hq_reg i ρ) hP s1 τ)
      (frozen_two (incq_monotone i ρ) hR τ (tz i ρ) σ),
      hd_rmap (incq_monotone i ρ) (rmap_wmap hR)⟩
  · simp only [if_neg hFi, zero_add]
    exact ⟨(pdeep_rmap (hq_reg i ρ) τ).le σ, hq_reg i ρ⟩

/-- **A run of frozen layers is one frozen layer.** If the top layer of a list is
frozen, its extra reading is at most `pdeep (tz k ρ) (fz k ρ)`: one constant count (the
sum of the run's counts) over a regular head map made of the run's plain heads and the
first live layer below the run. -/
theorem frozen_collapse : ∀ {z : Zone} (k : Term z) (ρ : List O) (σ : O), FT k ρ →
    MLe σ (exq k ρ) (pdeep (tz k ρ) (fz k ρ)) ∧ RMap (fz k ρ)
  | .items, .node i k', ρ, σ, hF => by
    rw [exq_frozen hF]
    exact collapse_step (fun hFi => frozen_collapse i ρ σ hFi)
  | .items, .req c i k', ρ, σ, hF => by
    rw [exq_frozen hF]
    exact collapse_step (fun hFi => frozen_collapse i ρ σ hFi)
  | .items, .nil, _, _, hF => hF.elim
  | .items, .unit _ _, _, _, hF => hF.elim
  | .items, .om _, _, _, hF => hF.elim
  | .roots, t, _, _, hF => by cases t <;> exact hF.elim
  | .kids, t, _, _, hF => by cases t <;> exact hF.elim
  | .forest, t, _, _, hF => by cases t <;> exact hF.elim
  | .body, t, _, _, hF => by cases t <;> exact hF.elim

/-- **From the threshold on, a frozen layer is at most one `ω^s` layer** (the layer of
A-R1034's `Ψ`): if `τ ≤ ω^σ`, then `pdeep τ M ≤ pv (s ↦ ω^s) M` at every point `≥ σ`. -/
theorem frozen_le_live {M : Map} (hM : RMap M) {τ σ : O} (hτ : τ ≤ ω^σ) :
    MLe σ (pdeep τ M) (pv (fun s => ω^s) M) :=
  pdeep_pv_le hM hM (hM.le σ) fun _ hx => hτ.trans (opow_le_opow_right omega0_pos hx)

/-! ### Outer frames are dominated by the head's own point -/

/-- The *frame-blind* extra reading: at the point `x`, every one of the `n` outer frames is
read as `x` itself. -/
noncomputable def exb (k : Items) (n : ℕ) : Map :=
  fun Y V g x => exq k (List.replicate n x) Y V g x

/-- The frame-blind head map. -/
noncomputable def hqb (k : Items) (n : ℕ) : Map :=
  fun Y V g x => hq k (List.replicate n x) Y V g x

theorem fle_replicate : ∀ {ρ : List O} {x : O}, (∀ y ∈ ρ, y ≤ x) →
    DeepRequestsLimit.FLe ρ (List.replicate ρ.length x)
  | [], _, _ => List.Forall₂.nil
  | a :: ρ, x, h => by
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h a (by simp)) (fle_replicate fun y hy => h y (by simp [hy]))

/-- **Outer frames never beat the point.** From any threshold `σ` above every outer
frame, the extra reading of a head is at most its frame-blind reading. -/
theorem exq_le_blind (k : Items) {ρ : List O} {σ : O} (hρ : ∀ y ∈ ρ, y ≤ σ) :
    MLe σ (exq k ρ) (exb k ρ.length) :=
  fun Y Y' V V' hY hY' hV hV' le VV g h hg hh gh x hx =>
    (inv_x k).2 ρ (List.replicate ρ.length x) σ (fle_replicate fun y hy => (hρ y hy).trans hx)
      Y Y' V V' hY hY' hV hV' le VV g h hg hh gh x hx

/-- The same for the whole head map (plain head and extra reading). -/
theorem hq_le_blind (k : Items) {ρ : List O} {σ : O} (hρ : ∀ y ∈ ρ, y ≤ σ) :
    MLe σ (hq k ρ) (hqb k ρ.length) :=
  fun Y Y' V V' hY hY' hV hV' le VV g h hg hh gh x hx =>
    hq_frame (inv_items k) (inv_x k) (fle_replicate fun y hy => (hρ y hy).trans hx) σ
      Y Y' V V' hY hY' hV hV' le VV g h hg hh gh x hx

theorem look_replicate {n c : ℕ} (x : O) (hc : c < n) : look (List.replicate n x) c = x := by
  simp [look, List.getD_eq_getElem?_getD, hc]

/-- **In the frame-blind reading the depth of a request is irrelevant**: a top request
layer reading any outer frame `c ≤ n` reads exactly what a request of the head's own
frame `n` reads. -/
theorem exb_relevel {c n : ℕ} (hc : c ≤ n) (i k : Items) :
    exb (.req c i k) n = exb (.req n i k) n := by
  funext Y V g x
  simp only [exb, exq_req, pv]
  have e : List.replicate n x ++ [x] = List.replicate (n+1) x := by
    rw [List.replicate_succ']
  rw [e, look_replicate x (by omega), look_replicate x (by omega)]

end LogicUnity.CrossRepo.Gain2FrameLocal

#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.evq_local
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.exq_local
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.frozen_of_scoped_node
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.frozen_of_scoped_req
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.exq_frozen
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.frozen_collapse
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.frozen_le_live
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.exq_le_blind
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.hq_le_blind
#print axioms LogicUnity.CrossRepo.Gain2FrameLocal.exb_relevel
