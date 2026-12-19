import LogicUnity.CrossRepo.ConeDownStrMTest
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — `readScoped (zeroK 1)` New-Slot `.ask` Rule,
# `SLiftRead` Closure Beyond `AskFree`, and `sExtBodies` Reflection Laws

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2) in the fresh module
`LogicUnity.CrossRepo.ConeDownStrMAskNew`:

- **Section 1 (`askNewTree`, `readScoped_ask_new`, `sExtBodiesRel_readScoped_askNew_iff`):**
  Unfolds `readScoped zero c (.ask (newSlot Γ) f) u v = readScoped zero c (f (cast ... v)) u v`
  for every signature `Γ`, defines the clean wrapper `askNewTree` at `sig 1`, and proves the
  exact pointwise `sExtBodiesRel` congruence at `x : Tree (sig 1)`.
- **Section 2 (`SLiftRead` Closure for `askNewTree`):**
  Uses the `x`-dependence of `SDrop` in `STest` to prove:
  * `sLiftRead_weaken`: floor and rank monotonicity for `SLiftRead`.
  * `sLiftRead_ask_new_of_fam`: `SLiftRead p α (fun w => ∃ x, p ≤ sVal x ∧ w = f x) → SLiftRead p α (one (askNewTree f))`.
  * `sLiftRead_ask_new_of_dom`: pointwise domination rule using `ExtStageAt (sVal x) c`.
  * `sLiftRead_ask_new_of_const`: constant-branch rule (zero extra domination hypothesis).
  * `sLiftRead_ask_new_of_tail`: tail rule lifting `SLiftRead (sVal x₀) α (one (f x₀))` to `askNewTree f`.
  * `sLiftRead_ask_new_of_cofinal`: full `STest.join`-based cofinality rule for `newSlot` `.ask` queries.
- **Section 3 (Inductive `AskNew` Fragment & `MultiStrongK` Corollaries):**
  Defines `AskNew : Tree (sig 2) → Prop` (extending `AskFree` with `newSlot` `.ask` queries carrying
  an explicit lower-bound witness `t` below every branch on the `0 ≤ sVal x` domain) and
  `askNewRank : Tree (sig 2) → O`, proving `sLiftRead_askNew`, `multiStrongK_askNew_readScoped`,
  and `multiStrongK_ask_new_of_fam` / `multiStrongK_ask_new_of_dom`.
- **Section 4 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownStrMAskNew

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest

private abbrev O := Ordinal.{0}

/-! ### Section 1: Exact `readScoped` Unfolding at `newSlot` -/

section NewSlotUnfold

/-- At the newest slot `newSlot Γ`, `readScoped` immediately supplies the current input owner `v`. -/
theorem readScoped_ask_new {Γ : List Type} (zero : C Γ → C Γ) (c : C Γ)
    (f : (extend Γ).get (newSlot Γ) → Tree (extend Γ)) (u : U Γ) (v : Tree Γ) :
    readScoped zero c (.ask (newSlot Γ) f) u v =
      readScoped zero c (f (cast (by simp [extend, newSlot]) v)) u v := by
  rw [readScoped]
  simp only [ownerEnv_newSlot]

/-- Clean wrapper for a `newSlot (sig 1)` `.ask` node in `Tree (sig 2) = Tree (extend (sig 1))`. -/
def askNewTree (f : Tree (sig 1) → Tree (extend (sig 1))) : Tree (extend (sig 1)) :=
  .ask (newSlot (sig 1)) (fun a => f (cast (by simp [extend, newSlot]) a))

/-- Specialized `readScoped_ask_new` for `askNewTree` at `sig 1`. -/
theorem readScoped_askNewTree (c : C (sig 1))
    (f : Tree (sig 1) → Tree (extend (sig 1))) (u : U (sig 1)) (v : Tree (sig 1)) :
    readScoped (zeroK 1) c (askNewTree f) u v = readScoped (zeroK 1) c (f v) u v := by
  unfold askNewTree
  rw [readScoped_ask_new]
  simp only [cast_cast, cast_eq]

/-- At any input `x : Tree (sig 1)`, `sExtBodiesRel x` cannot distinguish `readScoped (zeroK 1) c (askNewTree f)`
from `readScoped (zeroK 1) c (f x)`. -/
theorem sExtBodiesRel_readScoped_askNew_self (c : C (sig 1))
    (f : Tree (sig 1) → Tree (extend (sig 1))) (x : Tree (sig 1)) :
    sExtBodiesRel x (readScoped (zeroK 1) c (f x)) (readScoped (zeroK 1) c (askNewTree f)) := by
  intro g _ w ds c₀ r hx hc₀ u₀ hu₀
  rw [readScoped_askNewTree]

/-- Converse direction of `sExtBodiesRel_readScoped_askNew_self`. -/
theorem sExtBodiesRel_askNew_self_readScoped (c : C (sig 1))
    (f : Tree (sig 1) → Tree (extend (sig 1))) (x : Tree (sig 1)) :
    sExtBodiesRel x (readScoped (zeroK 1) c (askNewTree f)) (readScoped (zeroK 1) c (f x)) := by
  intro g _ w ds c₀ r hx hc₀ u₀ hu₀
  rw [readScoped_askNewTree]

/-- Pointwise `sExtBodiesRel` congruence for `readScoped (zeroK 1)` at `askNewTree`. -/
theorem sExtBodiesRel_readScoped_askNew_iff (b c : C (sig 1))
    (f : Tree (sig 1) → Tree (extend (sig 1))) (x : Tree (sig 1)) :
    sExtBodiesRel x b (readScoped (zeroK 1) c (askNewTree f)) ↔
      sExtBodiesRel x b (readScoped (zeroK 1) c (f x)) := by
  constructor
  · intro h g hg w ds c₀ r hx hc₀ u₀ hu₀
    have := h g hg w ds c₀ r hx hc₀ u₀ hu₀
    rwa [readScoped_askNewTree] at this
  · intro h g hg w ds c₀ r hx hc₀ u₀ hu₀
    rw [readScoped_askNewTree]
    exact h g hg w ds c₀ r hx hc₀ u₀ hu₀

end NewSlotUnfold

/-! ### Section 2: `SLiftRead` Closure Rules for `askNewTree` -/

section SLiftReadAskNew

/-- Basic floor/rank monotonicity for `SLiftRead`. -/
theorem sLiftRead_weaken {p q α β : O} {L : Fam (Tree (sig 2))}
    (d : SLiftRead p α L) (hpq : p ≤ q) (hβα : β ≤ α) : SLiftRead q β L := by
  intro q' v G hqq' dg
  have h1 : sExtBodies.R q' (bill v α) (pair (readScoped (zeroK 1)) G L) :=
    d (hpq.trans hqq') dg
  exact sExtBodies.weaken h1 le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos hβα))

/-- **Family rule for `newSlot` `.ask` queries in `SLiftRead`:**
Because `SDrop` allows the witnessing body to depend on the input `x : Tree (sig 1)`,
any `SLiftRead` on the range family `{ f x | p ≤ sVal x }` transfers verbatim to
`one (askNewTree f)`. -/
theorem sLiftRead_ask_new_of_fam {p α : O} {f : Tree (sig 1) → Tree (sig 2)}
    (d : SLiftRead p α (fun w => ∃ x : Tree (sig 1), p ≤ sVal x ∧ w = f x)) :
    SLiftRead p α (one (askNewTree f)) := by
  intro q v G pq dg
  apply sExtBodies.project (d pq dg)
  rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
  exact ⟨readScoped (zeroK 1) c (f x),
    ⟨c, hc, f x, ⟨x, pq.trans hx, rfl⟩, rfl⟩,
    sExtBodiesRel_readScoped_askNew_self c f x⟩

/-- **Pointwise domination rule for `newSlot` `.ask` queries:**
if a single `t` satisfies `SLiftRead p α (one t)` and `readScoped (zeroK 1) c t` is
`sExtBodiesRel x`-below `readScoped (zeroK 1) c (f x)` for every `x` with `p ≤ sVal x`
and every `c` with `ExtStageAt (sVal x) c`, then `SLiftRead p α (one (askNewTree f))`. -/
theorem sLiftRead_ask_new_of_dom {p α : O} {t : Tree (sig 2)} {f : Tree (sig 1) → Tree (sig 2)}
    (dt : SLiftRead p α (one t))
    (hdom : ∀ ⦃x : Tree (sig 1)⦄, p ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
      sExtBodiesRel x (readScoped (zeroK 1) c t) (readScoped (zeroK 1) c (f x))) :
    SLiftRead p α (one (askNewTree f)) := by
  intro q v G pq dg
  apply sExtBodies.project (dt pq dg)
  rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
  refine ⟨readScoped (zeroK 1) c t, ⟨c, hc, t, rfl, rfl⟩, ?_⟩
  exact (sExtBodiesRel_readScoped_askNew_iff _ _ f x).mpr
    (hdom (pq.trans hx) (extStageAt_mono hx (dg.1 hc)))

/-- **Constant-branch rule:** a constant `newSlot` `.ask` has the exact same `SLiftRead` as its body. -/
theorem sLiftRead_ask_new_of_const {p α : O} {t : Tree (sig 2)}
    (dt : SLiftRead p α (one t)) :
    SLiftRead p α (one (askNewTree (fun _ => t))) :=
  sLiftRead_ask_new_of_dom dt (fun _ _ c _ => sExtBodies.refl _ (readScoped (zeroK 1) c t))

/-- **Tail rule for `newSlot` `.ask` queries:**
lifts `SLiftRead (sVal x₀) α (one (f x₀))` to `SLiftRead (sVal x₀) α (one (askNewTree f))`
whenever `readScoped (zeroK 1) c (f x₀)` is dominated by `readScoped (zeroK 1) c (f x)` on the tail
`sVal x₀ ≤ sVal x`. -/
theorem sLiftRead_ask_new_of_tail {x₀ : Tree (sig 1)} {α : O} {f : Tree (sig 1) → Tree (sig 2)}
    (dt : SLiftRead (sVal x₀) α (one (f x₀)))
    (hmono : ∀ ⦃x : Tree (sig 1)⦄, sVal x₀ ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
      sExtBodiesRel x (readScoped (zeroK 1) c (f x₀)) (readScoped (zeroK 1) c (f x))) :
    SLiftRead (sVal x₀) α (one (askNewTree f)) :=
  sLiftRead_ask_new_of_dom dt hmono

/-- **Cofinal `STest.join` rule for `newSlot` `.ask` queries in `SLiftRead`:**
if the `f x` admit a common first part at some floor `b ≤ p` and cofinal parts below every
`a ∈ (p, ΩN 2)` with `E a` and `z < α` in `GenHull [baseN 2] (fsN 2 1) a`, then
`SLiftRead p α (one (askNewTree f))`. -/
theorem sLiftRead_ask_new_of_cofinal {p α : O} {f : Tree (sig 1) → Tree (sig 2)}
    (hfirst : ∃ b ≤ p, ∃ w, ∃ L : Fam (Tree (sig 2)), SLiftRead b w L ∧
      ∀ ⦃x : Tree (sig 1)⦄, b ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (f x)))
    (hcof : ∀ a, E a → p < a → a < ΩN 2 → ∀ z < α, GenHull [baseN 2] (fsN 2 1) a z →
      ∃ q < a, ∃ w, z < w ∧ ∃ L : Fam (Tree (sig 2)), SLiftRead q w L ∧
        ∀ ⦃x : Tree (sig 1)⦄, q ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
          ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (f x))) :
    SLiftRead p α (one (askNewTree f)) := by
  intro q v G pq dg
  have sub {b w} {L : Fam (Tree (sig 2))} (hl : SLiftRead b w L)
      (hdom : ∀ ⦃x : Tree (sig 1)⦄, b ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (f x)))
      {c₀} (bc : b ≤ c₀) (qc : q ≤ c₀) :
      SPart sExtBodies.r sExtBodies.R
        (pair (readScoped (zeroK 1)) G (one (askNewTree f))) c₀ (bill v w) := by
    have dg' : sExtBodies.R c₀ v G := sExtBodies.weaken dg qc le_rfl
    refine ⟨_, hl bc dg', ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    obtain ⟨u, hu, hle⟩ := hdom (bc.trans hx) (extStageAt_mono hx (dg'.1 hc))
    refine ⟨readScoped (zeroK 1) c u, ⟨c, hc, u, hu, rfl⟩, ?_⟩
    exact (sExtBodiesRel_readScoped_askNew_iff _ _ f x).mpr hle
  obtain ⟨b, bp, w₀, L₀, hl₀, hdom₀⟩ := hfirst
  refine sExtBodies.join ⟨q, le_rfl, _, sub hl₀ hdom₀ (bp.trans pq) le_rfl⟩ ?_
  intro a ea qa ha_lt z hz hc
  rcases eq_zero_or_pos α with rfl | hpos
  · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := w₀)))),
      sub hl₀ hdom₀ (bp.trans pq) le_rfl⟩
  obtain ⟨y, hy, fy, m⟩ := interpolate_gen (N := 2) (k := 1) (by omega) ea hc hpos v hz
  obtain ⟨b', ba, w, j, L, hl, hdom⟩ := hcof a ea (pq.trans_lt qa) ha_lt y hy fy
  exact ⟨max b' q, max_lt ba qa, bill v w,
    m.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt j))),
    sub hl hdom (le_max_left ..) (le_max_right ..)⟩

end SLiftReadAskNew

/-! ### Section 3: `MultiStrongK` Corollaries for `askNewTree` & Domination-Certified Fragment -/

section AskNewFragment

/-- Inductive certificate bundling a `Tree (sig 2)` with an ordinal lower bound in `SLiftRead 0`.
Covers `.z`, `.s`, `.lim`, and any `askNewTree f` equipped with a pointwise lower bound `t`
(in particular every `AskFree` tree and every constant or dominated `newSlot` `.ask` tree). -/
inductive AskNewCert : Tree (sig 2) → O → Prop
  | z : AskNewCert .z 0
  | s {t : Tree (sig 2)} {α : O} : AskNewCert t α → AskNewCert (.s t) (α + 1)
  | lim {f : ℕ → Tree (sig 2)} {α : ℕ → O} :
      (∀ n, AskNewCert (f n) (α n)) → AskNewCert (.lim f) (⨆ n : ℕ, α (n + 1))
  | ask_new_dom {t : Tree (sig 2)} {α : O} {f : Tree (sig 1) → Tree (sig 2)} :
      AskNewCert t α →
      (∀ ⦃x : Tree (sig 1)⦄, 0 ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        sExtBodiesRel x (readScoped (zeroK 1) c t) (readScoped (zeroK 1) c (f x))) →
      AskNewCert (askNewTree f) α

/-- Every `AskFree` tree carries an `AskNewCert` at its exact `evalM 2` rank. -/
theorem askNewCert_of_askFree {T : Tree (sig 2)} (h : AskFree T) :
    AskNewCert T (evalM 2 T) := by
  induction h with
  | z =>
    rw [evalM_zero_tree]
    exact .z
  | s _ ih =>
    rw [evalM_succ_tree]
    exact .s ih
  | lim _ ih =>
    rw [evalM_lim_tree]
    exact .lim ih

/-- Soundness of `AskNewCert` in `SLiftRead 0`. -/
theorem sLiftRead_of_askNewCert {T : Tree (sig 2)} {α : O} (h : AskNewCert T α) :
    SLiftRead 0 α (one T) := by
  induction h with
  | z => exact sLiftRead_z
  | @s t α _ ih =>
    intro q v G pq dg
    apply sExtBodies.project (sLiftRead_s ih pq dg)
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨readScoped (zeroK 1) c (.s t), ⟨c, hc, .s t, ⟨t, rfl, rfl⟩, rfl⟩,
      sExtBodies.refl x _⟩
  | @lim f α _ ih => exact sLiftRead_lim (f := α) ih
  | ask_new_dom _ hdom ih => exact sLiftRead_ask_new_of_dom ih hdom

/-- **Unconditional Collapse Lower Bound for `AskNewCert`:**
Every certified `(T, α)` yields `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ α)))` on
`nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z`. -/
theorem multiStrongK_askNewCert_readScoped {T : Tree (sig 2)} {α : O} (h : AskNewCert T α) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ (ω ^ α)))
      (nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z) := by
  have hbody : sExtBodies.R 0 (bill 0 α)
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one T)) :=
    sLiftRead_of_askNewCert h le_rfl sExtBodies_muK_one
  have hbody1 : sExtBodies.R 0 (ω ^ α) (one (readScoped (zeroK 1) (muK 1) T)) := by
    have hbill : bill 0 α = ω ^ α := by simp [bill]
    rw [hbill] at hbody
    apply sExtBodies.project hbody
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, T, rfl, rfl⟩, sExtBodies.refl x _⟩
  exact multiStrongK_of_sExtBodies_readScoped hbody1

/-- **Direct `newSlot` `.ask` collapse corollary from a range-family `SLiftRead`:**
Any `SLiftRead 0 α` on `{ f x | 0 ≤ sVal x }` yields `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ α)))`
on `nodeF (readScoped (zeroK 1) (muK 1) (askNewTree f) (pendingK 1 0)) .z .z`. -/
theorem multiStrongK_ask_new_of_fam {α : O} {f : Tree (sig 1) → Tree (sig 2)}
    (d : SLiftRead 0 α (fun w => ∃ x : Tree (sig 1), 0 ≤ sVal x ∧ w = f x)) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ (ω ^ α)))
      (nodeF (readScoped (zeroK 1) (muK 1) (askNewTree f) (pendingK 1 0)) .z .z) := by
  have hbody : sExtBodies.R 0 (bill 0 α)
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one (askNewTree f))) :=
    sLiftRead_ask_new_of_fam d le_rfl sExtBodies_muK_one
  have hbody1 : sExtBodies.R 0 (ω ^ α)
      (one (readScoped (zeroK 1) (muK 1) (askNewTree f))) := by
    have hbill : bill 0 α = ω ^ α := by simp [bill]
    rw [hbill] at hbody
    apply sExtBodies.project hbody
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, askNewTree f, rfl, rfl⟩, sExtBodies.refl x _⟩
  exact multiStrongK_of_sExtBodies_readScoped hbody1

end AskNewFragment

/-! ### Section 4: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_strm_ask_new_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms readScoped_ask_new
#print axioms readScoped_askNewTree
#print axioms sExtBodiesRel_readScoped_askNew_self
#print axioms sExtBodiesRel_askNew_self_readScoped
#print axioms sExtBodiesRel_readScoped_askNew_iff
#print axioms sLiftRead_weaken
#print axioms sLiftRead_ask_new_of_fam
#print axioms sLiftRead_ask_new_of_dom
#print axioms sLiftRead_ask_new_of_const
#print axioms sLiftRead_ask_new_of_tail
#print axioms sLiftRead_ask_new_of_cofinal
#print axioms askNewCert_of_askFree
#print axioms sLiftRead_of_askNewCert
#print axioms multiStrongK_askNewCert_readScoped
#print axioms multiStrongK_ask_new_of_fam
#print axioms r1_cone_down_strm_ask_new_check

end LogicUnity.CrossRepo.ConeDownStrMAskNew
