import LogicUnity.CrossRepo.Gain2Strict

/-! All limit children, index 0 included, below `block`
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-STRICT-draft.md`).

`Gain2CalibrationStrict.Step` admits only root moves and limit children `f (m+1)`. Here
`Step0` admits every limit child `f m`. Validity and completeness of the rows propagate
along both kinds of step (literal raw calls, and the prefix `E(p,0) = p.dropLast`), so
`Gain2StrictPrefix.prefix_rank_le` applies at every index-0 child.

* `desc0_inv`: every `Step0`-descendant of a scoped root term with valid complete ranked
  rows is scoped, has valid complete rows, and has rank at most the start's.
* `ev_desc0_le`: every `Step0`-descendant of `block` has `ev` value at most gain 2.
* `gain_two_gt_of_desc0`: a nested copy head with increment at least the point anywhere
  below `block` (any limit indices) gives `D S F₀ 0 < gain 2`; re-proves
  `Gain2Strict.gain_two_gt_D` along the 13-step chain without `h0`, `h3`. -/
namespace LogicUnity.CrossRepo.Gain2StrictDesc

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier RawCallOrder
open LogicUnity.CrossRepo.DeepRequestsValue LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Top Cursor)
open LogicUnity.CrossRepo DepthHierarchy Gain2Calibration Gain2CalibrationStrict
  Gain2CalibrationChain Gain2StrictPrefix

private abbrev O := Ordinal.{0}
private noncomputable abbrev S := LogicUnity.Lanes.AstraA6.smallVeblenOrdinal

/-- One root step: a move, or a limit child of any index. -/
inductive Step0 : Roots → Roots → Prop
  | move {t u : Roots} : Term.Move [] none t u → Step0 t u
  | lim {t : Roots} {f : ℕ → Roots} (m : ℕ) : Term.Lim t f → Step0 t (f m)

/-- Literal M calls keep rows valid and complete. -/
theorem moves_good : ∀ (n : ℕ) {p q : Pat}, Valid p → Stable p → moves n p = some q →
    Valid q ∧ Stable q
  | 0, p, q, v, s, h => by obtain rfl := Option.some.inj h; exact ⟨v, s⟩
  | n+1, p, q, v, s, h => by
    simp only [moves] at h
    split at h
    · rename_i c
      obtain ⟨r, hr, hq⟩ := Option.bind_eq_some_iff.mp h
      have step : rawStep p 0 = some r := by simp [rawStep, c, hr]
      exact moves_good n (raw_call_valid v step) (raw_stable v s ⟨0, step⟩) hq
    · cases h

private theorem root_setup :
    Cursor.root.Bounded ∧ DeepRequests.Placed .roots [] none Top Cursor.root := by
  have hb : Cursor.root.Bounded := by
    have h3 := Cursor.root.start_ge
    refine ⟨?_,by simp [Cursor.root]⟩
    change 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧
      0 < Cursor.root.start
    omega
  exact ⟨hb,⟨⟨hb,by simp [Cursor.root],by simp,fun _ => rfl,by simp,by simp,by simp⟩,rfl,
      fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩⟩

/-- The invariant along `Step0`. -/
theorem desc0_inv {t u : Roots} (h : Relation.ReflTransGen Step0 t u) (ht : t.Ok Top 0)
    (v : Valid t.rows) (s : Stable t.rows) {α : O} (hr : HasRankRaw t.rows α) :
    u.Ok Top 0 ∧ Valid u.rows ∧ Stable u.rows ∧ ∃ β ≤ α, HasRankRaw u.rows β := by
  induction h with
  | refl => exact ⟨ht, v, s, α, le_rfl, hr⟩
  | @tail w x _ hs ih =>
    obtain ⟨hok, vw, sw, β, hβ, hrw⟩ := ih
    cases hs with
    | move hm =>
      have hs' : Stable Cursor.root.front := stable_of_local (by decide)
      obtain ⟨n, _, hM⟩ := hm.raw root_setup.2 hok hs'
      rw [← DeepRequests.Block.rows_eq, ← DeepRequests.Block.rows_eq] at hM
      obtain ⟨vx, sx⟩ := moves_good n vw sw hM
      exact ⟨hm.ok DeepRequests.Ctx.root hok, vx, sx, β, hβ, DeepRequests.rank_moves hM hrw⟩
    | @lim f m hl =>
      have hb : Cursor.root.Bounded := root_setup.1
      obtain ⟨hk, hE⟩ := hl.raw Cursor.root hb
      rw [← DeepRequests.Block.rows_eq] at hk
      have e : ∀ k, E w.rows k = some (f k).rows := fun k => by
        rw [DeepRequests.Block.rows_eq, DeepRequests.Block.rows_eq]; exact hE k
      refine ⟨hl.ok hok m, ?_⟩
      cases m with
      | zero =>
        have size : 2 < w.rows.length := case_nonzero_size vw (by rw [hk]; decide)
        have q0 : (f 0).rows = w.rows.dropLast := by
          have := e 0
          rw [Gain2StrictPrefix.E_zero] at this
          obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp this
          exact h.symm
        have pre : (f 0).rows <+: w.rows := q0 ▸ List.dropLast_prefix _
        have two : 2 ≤ (f 0).rows.length := by rw [q0, List.length_dropLast]; omega
        obtain ⟨γ, hγ, hrg⟩ := prefix_rank_le vw sw hrw pre two
        exact ⟨vw.prefix (List.prefix_of_prefix_length_le vw.starts pre
          (by simp [base]; omega)) pre, stable_prefix vw sw pre, γ, hγ.trans hβ, hrg⟩
      | succ k =>
        have step : rawStep w.rows k = some (f (k+1)).rows := by simp [rawStep, hk, e]
        obtain ⟨γ, hγ, hrg⟩ := rank_lim hl hrw k
        exact ⟨raw_call_valid vw step, raw_stable vw sw ⟨k, step⟩, γ, hγ.trans hβ, hrg⟩

/-- Every `Step0`-descendant of `block` has `ev` value at most gain 2. -/
theorem ev_desc0_le {u : Roots}
    (h : Relation.ReflTransGen Step0 DeepRequests.Block.blockRoot u) :
    (ev u []).val 0 ≤ BOCutSeries.gain 2 := by
  obtain ⟨hok, _, _, β, hβ, hr⟩ := desc0_inv h DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact (ev_le_rank u hok hr).trans hβ

/-- **Strictness from one descendant, any limit indices.** -/
theorem gain_two_gt_of_desc0 (k : Items) (hk : ∀ y, y ≤ incr k [] y)
    (h : Relation.ReflTransGen Step0 DeepRequests.Block.blockRoot
      (wrap (.copy (.copy .nil k) k))) :
    D S F0 0 < BOCutSeries.gain 2 := by
  rw [← ev_blockRoot_D]
  exact (ev_nested_gt k hk).trans_le (ev_desc0_le h)

theorem Step.to0 {t u : Roots} (h : Step t u) : Step0 t u := by
  cases h with
  | move hm => exact .move hm
  | lim m hl => exact .lim (m+1) hl

theorem rtg_to0 {t u : Roots} (h : Relation.ReflTransGen Step t u) :
    Relation.ReflTransGen Step0 t u :=
  Relation.ReflTransGen.mono (fun _ _ => Step.to0) h

/-- The 13-step chain, index-0 children included, is a `Step0`-path from `block`. -/
theorem chain0 : Relation.ReflTransGen Step0 DeepRequests.Block.blockRoot c13 := by
  have a : Step0 c0 c1 := l0.2 ▸ Step0.lim 0 l0.1
  have b : Step0 c3 c4 := by
    obtain ⟨f, hf, e⟩ := l3
    exact e ▸ Step0.lim 0 hf
  exact ((Relation.ReflTransGen.single a).trans (rtg_to0 chain1)).trans
    ((Relation.ReflTransGen.single b).trans (rtg_to0 chain2))

/-- **`D_S(F₀)(0) < gain 2`**, second proof (through `Step0`). -/
theorem gain_two_gt_D' : D S F0 0 < BOCutSeries.gain 2 :=
  gain_two_gt_of_desc0 k' (incr_req _ _) chain0

end LogicUnity.CrossRepo.Gain2StrictDesc

#print axioms LogicUnity.CrossRepo.Gain2StrictDesc.moves_good
#print axioms LogicUnity.CrossRepo.Gain2StrictDesc.desc0_inv
#print axioms LogicUnity.CrossRepo.Gain2StrictDesc.ev_desc0_le
#print axioms LogicUnity.CrossRepo.Gain2StrictDesc.gain_two_gt_of_desc0
#print axioms LogicUnity.CrossRepo.Gain2StrictDesc.gain_two_gt_D'
