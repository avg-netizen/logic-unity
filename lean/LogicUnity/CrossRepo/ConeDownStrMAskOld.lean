import LogicUnity.CrossRepo.ConeDownStrMTest
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — `oldSlot` `.ask` Rule, Exact `evalStage` Reduction on `sig 2`,
# and Unified `SLiftRead` Closure Across All `Tree (sig 2)` Constructors

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2) in the fresh module
`LogicUnity.CrossRepo.ConeDownStrMAskOld`, importing only repository modules (`ConeDownStrMTest`,
`R1Calculator`) so it builds standalone:

- **Section 1 (`oldSlotZero`, `askOldTree`, `sig2_slot_cases`, `readScoped_ask_old`):**
  Unfolds `readScoped` at `oldSlot j` for every signature `Γ`, specializes to the unique old slot
  `oldSlotZero : Fin (sig 2).length`, proves the exact `evalStage 0` reduction
  `evalStage_readScoped_askOldTree` via `evalStage_ask_new`, proves the exact `sExtBodiesRel`
  congruence at any uniform family (`sExtBodiesRel_readScoped_askOld_of_dom`,
  `sExtBodiesRel_readScoped_askOld_const_iff`), and proves the complete `sig 2` slot dichotomy
  `sig2_slot_cases`.
- **Section 2 (`SLiftRead` Closure Rules for `askOldTree` and Arbitrary `.ask`):**
  * `sLiftRead_ask_old_of_dom`: pointwise domination across all `w : Tree (sig 0)`, `p ≤ sVal x`,
    and `ExtStageAt (sVal x) c`.
  * `sLiftRead_ask_old_of_const`: constant-branch rule (zero extra domination hypothesis).
  * `sLiftRead_ask_old_of_fam_at`: if a single `w₀ : Tree (sig 0)` suffices for every `w`.
  * `sLiftRead_ask_old_of_cofinal`: full `STest.join`-based cofinality rule for `oldSlot` queries.
  * `sLiftRead_ask_cases`: unified dispatcher for an arbitrary `i : Fin (sig 2).length`.
- **Section 3 (Unified `AskAllCert` Fragment Covering All Four `Tree (sig 2)` Constructors):**
  Inductive certificate covering `.z`, `.s`, `.lim`, `oldSlot` `.ask`, and `newSlot` `.ask`,
  proving soundness `sLiftRead_of_askAllCert` and `multiStrongK_askAllCert_readScoped`.
- **Section 4 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownStrMAskOld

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

/-! ### Section 1: Exact `oldSlot` Unfolding, `sig 2` Slot Dichotomy, and `evalStage` Reduction -/

section OldSlotUnfold

/-- At any old slot `oldSlot j`, `readScoped` preserves the `.ask j` query into `Tree Γ`. -/
theorem readScoped_ask_old {Γ : List Type} (zero : C Γ → C Γ) (c : C Γ)
    (j : Fin Γ.length) (f : (extend Γ).get (oldSlot j) → Tree (extend Γ))
    (u : U Γ) (v : Tree Γ) :
    readScoped zero c (.ask (oldSlot j) f) u v =
      .ask j (fun z => readScoped zero c (f (cast (oldSlot_get j).symm z)) u v) := by
  rw [DotConeOwnerComposition.readScoped.eq_def]
  dsimp only
  rw [ownerEnv_oldSlot]

/-- The unique old slot in `sig 2 = extend (sig 1)`, corresponding to `Tree (sig 0)`. -/
def oldSlotZero : Fin (extend (sig 1)).length :=
  oldSlot ⟨0, by simp [sig, extend]⟩

/-- Every slot in `sig 2` is either `oldSlotZero` or `newSlot (sig 1)`. -/
theorem sig2_slot_cases (i : Fin (extend (sig 1)).length) :
    i = oldSlotZero ∨ i = newSlot (sig 1) := by
  by_cases h : i.val < (sig 1).length
  · left
    apply Fin.ext
    have h1 : (sig 1).length = 1 := sig_length 1
    have h0 : i.val = 0 := by omega
    simp [oldSlotZero, oldSlot, h0]
  · right
    exact eq_newSlot_of_not_old i h

/-- At any new slot `newSlot Γ`, `readScoped` supplies the current owner `v`. -/
theorem readScoped_ask_new {Γ : List Type} (zero : C Γ → C Γ) (c : C Γ)
    (f : (extend Γ).get (newSlot Γ) → Tree (extend Γ)) (u : U Γ) (v : Tree Γ) :
    readScoped zero c (.ask (newSlot Γ) f) u v =
      readScoped zero c (f (cast (newSlot_get Γ).symm v)) u v := by
  rw [DotConeOwnerComposition.readScoped.eq_def]
  dsimp only
  rw [ownerEnv_newSlot]

/-- Clean wrapper for an `oldSlotZero` `.ask` node in `Tree (extend (sig 1))`. -/
def askOldTree (f : Tree (sig 0) → Tree (extend (sig 1))) : Tree (extend (sig 1)) :=
  .ask oldSlotZero (fun a => f (cast ((oldSlot_get ⟨0, by simp [sig, extend]⟩).trans
    (sig_get_eq 1 ⟨0, by simp [sig, extend]⟩)) a))

/-- `readScoped (zeroK 1)` on `askOldTree` produces a `newSlot (sig 0)` `.ask` in `Tree (sig 1)`. -/
theorem readScoped_askOldTree (c : C (sig 1))
    (f : Tree (sig 0) → Tree (extend (sig 1))) (u : U (sig 1)) (v : Tree (sig 1)) :
    readScoped (zeroK 1) c (askOldTree f) u v =
      .ask (newSlot (sig 0)) (fun y =>
        readScoped (zeroK 1) c (f (cast (sig_get_eq 1 (newSlot (sig 0))) y)) u v) := by
  unfold askOldTree oldSlotZero
  rw [readScoped_ask_old]
  have hslot : (⟨0, by simp [sig, extend]⟩ : Fin (sig 1).length) = newSlot (sig 0) := by
    apply Fin.ext; simp [newSlot, sig]
  cases hslot
  congr 1

/-- Under `evalStage 0`, `readScoped (zeroK 1) c (askOldTree f) u v` at input `w : Tree (sig 0)`
reduces directly to `readScoped (zeroK 1) c (f w) u v` at input `w`. -/
theorem evalStage_readScoped_askOldTree (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0))
    (c : C (sig 1)) (f : Tree (sig 0) → Tree (sig 2))
    (u : U (sig 1)) (v : Tree (sig 1)) (w : Tree (sig 0)) :
    evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (askOldTree f) u v) w =
      evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w) u v) w := by
  rw [readScoped_askOldTree, evalStage_ask_new]
  simp only [cast_cast, cast_eq]

/-- Pointwise `sExtBodiesRel` domination law for `askOldTree`:
if `evalM 0 (evalStage 0 ... (readScoped (zeroK 1) c t u x) w)` is bounded by
`evalM 0 (evalStage 0 ... (readScoped (zeroK 1) c (f w) u x) w)` for every `w : Tree (sig 0)`,
then `sExtBodiesRel x (readScoped (zeroK 1) c t) (readScoped (zeroK 1) c (askOldTree f))`. -/
theorem sExtBodiesRel_readScoped_askOld_of_pointwise {x : Tree (sig 1)} {c : C (sig 1)}
    {t : Tree (sig 2)} {f : Tree (sig 0) → Tree (sig 2)}
    (h : ∀ (g : U (sig 1)), IncStageAt (sVal x) g → ∀ (w : Tree (sig 0))
      (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O),
      r ≤ evalM 0 w → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c t g x) w) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w) g x) w)) :
    sExtBodiesRel x (readScoped (zeroK 1) c t) (readScoped (zeroK 1) c (askOldTree f)) := by
  intro g hg w ds c₀ r hw hc₀ u₀ hu₀
  rw [evalStage_readScoped_askOldTree]
  exact h g hg w ds c₀ r hw hc₀ u₀ hu₀

/-- Exact `sExtBodiesRel` congruence for a constant `oldSlotZero` `.ask`. -/
theorem sExtBodiesRel_readScoped_askOld_const_iff (b c : C (sig 1))
    (t : Tree (sig 2)) (x : Tree (sig 1)) :
    sExtBodiesRel x b (readScoped (zeroK 1) c (askOldTree (fun _ => t))) ↔
      sExtBodiesRel x b (readScoped (zeroK 1) c t) := by
  constructor
  · intro h g hg w ds c₀ r hw hc₀ u₀ hu₀
    have := h g hg w ds c₀ r hw hc₀ u₀ hu₀
    rwa [evalStage_readScoped_askOldTree] at this
  · intro h g hg w ds c₀ r hw hc₀ u₀ hu₀
    rw [evalStage_readScoped_askOldTree]
    exact h g hg w ds c₀ r hw hc₀ u₀ hu₀

/-- Exact `sExtBodiesRel` equivalence on the left for a constant `oldSlotZero` `.ask`. -/
theorem sExtBodiesRel_askOld_const_readScoped_iff (b c : C (sig 1))
    (t : Tree (sig 2)) (x : Tree (sig 1)) :
    sExtBodiesRel x (readScoped (zeroK 1) c (askOldTree (fun _ => t))) b ↔
      sExtBodiesRel x (readScoped (zeroK 1) c t) b := by
  constructor
  · intro h g hg w ds c₀ r hw hc₀ u₀ hu₀
    have := h g hg w ds c₀ r hw hc₀ u₀ hu₀
    rwa [evalStage_readScoped_askOldTree] at this
  · intro h g hg w ds c₀ r hw hc₀ u₀ hu₀
    rw [evalStage_readScoped_askOldTree]
    exact h g hg w ds c₀ r hw hc₀ u₀ hu₀

end OldSlotUnfold

/-! ### Section 2: `SLiftRead` Closure Rules for `askOldTree` and Unified `.ask` Dispatch -/

section SLiftReadAskOld

/-- Local floor/rank monotonicity for `SLiftRead`. -/
theorem sLiftRead_mono {p q α β : O} {L : Fam (Tree (sig 2))}
    (d : SLiftRead p α L) (hpq : p ≤ q) (hβα : β ≤ α) : SLiftRead q β L := by
  intro q' v G hqq' dg
  have h1 : sExtBodies.R q' (bill v α) (pair (readScoped (zeroK 1)) G L) :=
    d (hpq.trans hqq') dg
  exact sExtBodies.weaken h1 le_rfl (add_le_add le_rfl (opow_le_opow_right omega0_pos hβα))

/-- **Pointwise domination rule for `oldSlotZero` `.ask` queries in `SLiftRead`:**
if a single `t : Tree (sig 2)` satisfies `SLiftRead p α (one t)` and for every
`x` with `p ≤ sVal x`, every `ExtStageAt (sVal x) c`, and every `w : Tree (sig 0)`,
`readScoped (zeroK 1) c t` is `evalM 0 ∘ evalStage 0 ... w`-below `readScoped (zeroK 1) c (f w)`,
then `SLiftRead p α (one (askOldTree f))`. -/
theorem sLiftRead_ask_old_of_dom {p α : O} {t : Tree (sig 2)} {f : Tree (sig 0) → Tree (sig 2)}
    (dt : SLiftRead p α (one t))
    (hdom : ∀ ⦃x : Tree (sig 1)⦄, p ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
      ∀ (g : U (sig 1)), IncStageAt (sVal x) g → ∀ (w : Tree (sig 0))
        (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O),
        r ≤ evalM 0 w → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
          evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c t g x) w) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w) g x) w)) :
    SLiftRead p α (one (askOldTree f)) := by
  intro q v G pq dg
  apply sExtBodies.project (dt pq dg)
  rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
  refine ⟨readScoped (zeroK 1) c t, ⟨c, hc, t, rfl, rfl⟩, ?_⟩
  exact sExtBodiesRel_readScoped_askOld_of_pointwise
    (hdom (pq.trans hx) (extStageAt_mono hx (dg.1 hc)))

/-- **Constant-branch rule:** a constant `oldSlotZero` `.ask` has the exact same `SLiftRead`
as its body. -/
theorem sLiftRead_ask_old_of_const {p α : O} {t : Tree (sig 2)}
    (dt : SLiftRead p α (one t)) :
    SLiftRead p α (one (askOldTree (fun _ => t))) :=
  sLiftRead_ask_old_of_dom dt (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl)

/-- **Uniform-witness specialization:** if a single `w₀ : Tree (sig 0)` realizes a lower bound
across all `w : Tree (sig 0)` in `evalStage 0`, then `SLiftRead p α (one (f w₀))` lifts to
`SLiftRead p α (one (askOldTree f))`. -/
theorem sLiftRead_ask_old_of_witness {p α : O} {w₀ : Tree (sig 0)}
    {f : Tree (sig 0) → Tree (sig 2)}
    (dt : SLiftRead p α (one (f w₀)))
    (hdom : ∀ ⦃x : Tree (sig 1)⦄, p ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
      ∀ (g : U (sig 1)), IncStageAt (sVal x) g → ∀ (w : Tree (sig 0))
        (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O),
        r ≤ evalM 0 w → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
          evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w₀) g x) w) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w) g x) w)) :
    SLiftRead p α (one (askOldTree f)) :=
  sLiftRead_ask_old_of_dom dt hdom

/-- **Cofinal `STest.join` rule for `oldSlotZero` `.ask` queries in `SLiftRead`:**
if the `f w` admit a common first part at some floor `b ≤ p` and cofinal parts below every
`a ∈ (p, ΩN 2)` with `E a` and `z < α` in `GenHull [baseN 2] (fsN 2 1) a`, then
`SLiftRead p α (one (askOldTree f))`. -/
theorem sLiftRead_ask_old_of_cofinal {p α : O} {f : Tree (sig 0) → Tree (sig 2)}
    (hfirst : ∃ b ≤ p, ∃ w, ∃ L : Fam (Tree (sig 2)), SLiftRead b w L ∧
      ∀ ⦃x : Tree (sig 1)⦄, b ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (askOldTree f)))
    (hcof : ∀ a, E a → p < a → a < ΩN 2 → ∀ z < α, GenHull [baseN 2] (fsN 2 1) a z →
      ∃ q < a, ∃ w, z < w ∧ ∃ L : Fam (Tree (sig 2)), SLiftRead q w L ∧
        ∀ ⦃x : Tree (sig 1)⦄, q ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
          ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (askOldTree f))) :
    SLiftRead p α (one (askOldTree f)) := by
  intro q v G pq dg
  have sub {b w} {L : Fam (Tree (sig 2))} (hl : SLiftRead b w L)
      (hdom : ∀ ⦃x : Tree (sig 1)⦄, b ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        ∃ u, L u ∧ sExtBodiesRel x (readScoped (zeroK 1) c u) (readScoped (zeroK 1) c (askOldTree f)))
      {c₀} (bc : b ≤ c₀) (qc : q ≤ c₀) :
      SPart sExtBodies.r sExtBodies.R
        (pair (readScoped (zeroK 1)) G (one (askOldTree f))) c₀ (bill v w) := by
    have dg' : sExtBodies.R c₀ v G := sExtBodies.weaken dg qc le_rfl
    refine ⟨_, hl bc dg', ?_⟩
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    obtain ⟨u, hu, hle⟩ := hdom (bc.trans hx) (extStageAt_mono hx (dg'.1 hc))
    exact ⟨readScoped (zeroK 1) c u, ⟨c, hc, u, hu, rfl⟩, hle⟩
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

/-- Unified `.ask` dispatcher for an arbitrary slot `i : Fin (extend (sig 1)).length`:
splits into `oldSlotZero` vs `newSlot (sig 1)` via `sig2_slot_cases`. -/
theorem sLiftRead_ask_any {p α : O} (i : Fin (extend (sig 1)).length)
    (f : (extend (sig 1)).get i → Tree (extend (sig 1)))
    (hold : ∀ (h : i = oldSlotZero),
      SLiftRead p α (one (askOldTree (fun w => f (cast (by subst h; exact (sig_get_eq 2 oldSlotZero).symm) w)))))
    (hnew : ∀ (h : i = newSlot (sig 1)),
      SLiftRead p α (fun t => ∃ x : Tree (sig 1), p ≤ sVal x ∧
        t = f (cast (by subst h; exact (newSlot_get (sig 1)).symm) x))) :
    SLiftRead p α (one (.ask i f)) := by
  rcases sig2_slot_cases i with rfl | rfl
  · convert hold rfl using 2
    unfold askOldTree
    congr 1
  · intro q v G pq dg
    apply sExtBodies.project (hnew rfl pq dg)
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨readScoped (zeroK 1) c (f (cast (newSlot_get (sig 1)).symm x)),
      ⟨c, hc, _, ⟨x, pq.trans hx, rfl⟩, rfl⟩, ?_⟩
    intro g _ w ds c₀ r hw hc₀ u₀ hu₀
    exact (congrArg (fun y => evalM 0 (evalStage 0 ds c₀ u₀ y w))
      (readScoped_ask_new (zeroK 1) c f g x)).symm.le

end SLiftReadAskOld

/-! ### Section 3: Unified `AskAllCert` Fragment & `MultiStrongK` Corollary -/

section AskAllFragment

/-- Unified inductive certificate for `Tree (sig 2)` covering **all four** constructors:
`.z`, `.s`, `.lim`, `oldSlotZero` `.ask` (pointwise dominated across `w : Tree (sig 0)`), and
`newSlot (sig 1)` `.ask` (pointwise dominated across `x : Tree (sig 1)`). -/
inductive AskAllCert : Tree (sig 2) → O → Prop
  | z : AskAllCert .z 0
  | s {t : Tree (sig 2)} {α : O} : AskAllCert t α → AskAllCert (.s t) (α + 1)
  | lim {f : ℕ → Tree (sig 2)} {α : ℕ → O} :
      (∀ n, AskAllCert (f n) (α n)) → AskAllCert (.lim f) (⨆ n : ℕ, α (n + 1))
  | ask_old_dom {t : Tree (sig 2)} {α : O} {f : Tree (sig 0) → Tree (sig 2)} :
      AskAllCert t α →
      (∀ ⦃x : Tree (sig 1)⦄, 0 ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        ∀ (g : U (sig 1)), IncStageAt (sVal x) g → ∀ (w : Tree (sig 0))
          (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (r : O),
          r ≤ evalM 0 w → ExtC 0 r c₀ → ∀ (u₀ : U (sig 0)), IncK 0 r u₀ →
            evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c t g x) w) ≤
              evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (f w) g x) w)) →
      AskAllCert (askOldTree f) α
  | ask_new_dom {t : Tree (extend (sig 1))} {α : O} {f : Tree (sig 1) → Tree (extend (sig 1))} :
      AskAllCert t α →
      (∀ ⦃x : Tree (sig 1)⦄, 0 ≤ sVal x → ∀ ⦃c : C (sig 1)⦄, ExtStageAt (sVal x) c →
        sExtBodiesRel x (readScoped (zeroK 1) c t) (readScoped (zeroK 1) c (f x))) →
      AskAllCert (.ask (newSlot (sig 1)) (fun a => f (cast (newSlot_get (sig 1)) a))) α

/-- Every `AskFree` tree carries an `AskAllCert` at its exact `evalM 2` rank. -/
theorem askAllCert_of_askFree {T : Tree (sig 2)} (h : AskFree T) :
    AskAllCert T (evalM 2 T) := by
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

/-- Soundness of `AskAllCert` in `SLiftRead 0`. -/
theorem sLiftRead_of_askAllCert {T : Tree (sig 2)} {α : O} (h : AskAllCert T α) :
    SLiftRead 0 α (one T) := by
  induction h with
  | z => exact sLiftRead_z
  | @s t α _ ih =>
    intro q v G pq dg
    apply sExtBodies.project (sLiftRead_s ih pq dg)
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    exact ⟨readScoped (zeroK 1) c (.s t), ⟨c, hc, .s t, ⟨t, rfl, rfl⟩, rfl⟩, sExtBodies.refl x _⟩
  | lim _ ih => exact sLiftRead_lim ih
  | ask_old_dom _ hdom ih => exact sLiftRead_ask_old_of_dom ih hdom
  | @ask_new_dom t α f _ hdom ih =>
    intro q v G pq dg
    apply sExtBodies.project (ih pq dg)
    rintro x hx _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨readScoped (zeroK 1) c t, ⟨c, hc, t, rfl, rfl⟩, ?_⟩
    intro g hg w ds c₀ r hw hc₀ u₀ hu₀
    have hEq := readScoped_ask_new (zeroK 1) c (fun a => f (cast (newSlot_get (sig 1)) a)) g x
    simp only [cast_cast, cast_eq] at hEq
    refine (hdom (zero_le (a := sVal x)) (extStageAt_mono hx (dg.1 hc)) g hg w ds c₀ r hw hc₀ u₀ hu₀).trans_eq ?_
    exact (congrArg (fun y => evalM 0 (evalStage 0 ds c₀ u₀ y w)) hEq).symm

/-- Any `AskAllCert T α` yields `MultiStrongK 2 0 _ (psiN 2 1 (ω ^ (ω ^ α)))` on
`nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z`. -/
theorem multiStrongK_askAllCert_readScoped {T : Tree (sig 2)} {α : O} (h : AskAllCert T α) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (ω ^ (ω ^ α)))
      (nodeF (readScoped (zeroK 1) (muK 1) T (pendingK 1 0)) .z .z) := by
  have hbody : sExtBodies.R 0 (bill 0 α)
      (pair (readScoped (zeroK 1)) (one (muK 1)) (one T)) :=
    sLiftRead_of_askAllCert h le_rfl sExtBodies_muK_one
  have hbody1 : sExtBodies.R 0 (ω ^ α) (one (readScoped (zeroK 1) (muK 1) T)) := by
    have hbill : bill 0 α = ω ^ α := by simp [bill]
    rw [hbill] at hbody
    apply sExtBodies.project hbody
    rintro x _ _ rfl
    exact ⟨_, ⟨muK 1, rfl, T, rfl, rfl⟩, sExtBodies.refl x _⟩
  exact multiStrongK_of_sExtBodies_readScoped hbody1

end AskAllFragment

/-! ### Section 4: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_strm_ask_old_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 0) (NONote.ofNat 0) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true ∧
    R1Calculator.intervalCheck (NONote.ofNat 2) (NONote.ofNat 2) = true := by
  decide

end SanityAndAxioms

#print axioms readScoped_ask_old
#print axioms sig2_slot_cases
#print axioms readScoped_askOldTree
#print axioms evalStage_readScoped_askOldTree
#print axioms sExtBodiesRel_readScoped_askOld_of_pointwise
#print axioms sExtBodiesRel_readScoped_askOld_const_iff
#print axioms sExtBodiesRel_askOld_const_readScoped_iff
#print axioms sLiftRead_mono
#print axioms sLiftRead_ask_old_of_dom
#print axioms sLiftRead_ask_old_of_const
#print axioms sLiftRead_ask_old_of_witness
#print axioms sLiftRead_ask_old_of_cofinal
#print axioms sLiftRead_ask_any
#print axioms askAllCert_of_askFree
#print axioms sLiftRead_of_askAllCert
#print axioms multiStrongK_askAllCert_readScoped
#print axioms r1_cone_down_strm_ask_old_check

end LogicUnity.CrossRepo.ConeDownStrMAskOld
