import LogicUnity.CrossRepo.DeepRequestsLimit
import LogicUnity.CrossRepo.Gain2Calibration

/-! Strictness of the A-R1005 bound: tools (draft `I1-GAIN2-CALIBRATION-draft.md`).

* `gain_two_ge_D`: A-R1005's bound in closed form, `D S F₀ 0 ≤ gain 2`.
* `rank_move`, `rank_lim`, `Desc`, `rank_desc`: the raw rank does not increase along root
  moves and along the limit children `f (m+1)` used by `HasRankRaw.lim`.
* `ev_nested_gt`: if `k` is an Items list whose increment over the point is at least the
  point, the nested copy head `wrap (copy (copy nil k) k)` has `ev` value strictly above
  `ev blockRoot = D S F₀ 0`.
* `gain_two_gt_of_desc`: hence gain 2 is strictly above the bound as soon as such a term
  descends from `block` by root moves and limit children `f (m+1)`. -/
namespace LogicUnity.CrossRepo.Gain2CalibrationStrict

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer iter_zero iter_one iter_succ emptyRegs)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Top Cursor)
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.DeepForestPointer (OM lt_OM)
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4

private abbrev O := Ordinal.{0}
private noncomputable abbrev S := smallVeblenOrdinal

/-- **A-R1005's lower bound in closed form.** -/
theorem gain_two_ge_D : D S F0 0 ≤ BOCutSeries.gain 2 := bound_eq ▸ gain_two_ge

theorem ev_blockRoot_D : (ev DeepRequests.Block.blockRoot []).val 0 = D S F0 0 := by
  rw [ev_blockRoot,bound_eq]

/-! ### The raw rank along root steps -/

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

theorem rank_move {t u : Roots} (hm : Term.Move [] none t u) (ht : t.Ok Top 0) {α : O}
    (h : HasRankRaw t.rows α) : HasRankRaw u.rows α := by
  obtain ⟨_,hc⟩ := root_setup
  have hs : LogicUnity.Lanes.AstraA2.Stable Cursor.root.front :=
    LogicUnity.Lanes.AstraA2.stable_of_local (by decide)
  obtain ⟨n,_,hM⟩ := hm.raw hc ht hs
  rw [DeepRequests.Block.rows_eq] at h ⊢
  exact DeepRequests.rank_moves hM h

theorem rank_lim {t : Roots} {f : ℕ → Roots} (hl : Term.Lim t f) {α : O}
    (h : HasRankRaw t.rows α) (m : ℕ) : ∃ β ≤ α, HasRankRaw (f (m+1)).rows β := by
  obtain ⟨hb,_⟩ := root_setup
  obtain ⟨hk,hE⟩ := hl.raw Cursor.root hb
  rw [DeepRequests.Block.rows_eq] at h
  cases h with
  | zero h' => rw [hk] at h'; cases h'
  | del h' _ => rw [hk] at h'; cases h'
  | succ h' _ => rw [hk] at h'; cases h'
  | trans h' _ _ => rw [hk] at h'; cases h'
  | lim F q _ hq hr =>
    have qm : q m = (f (m+1)).rows := by
      have e := hq m
      rw [hE (m+1),← DeepRequests.Block.rows_eq] at e
      exact (Option.some.inj e).symm
    exact ⟨F m,Ordinal.le_iSup F m,qm ▸ hr m⟩

/-- One root step that the raw rank sees: a move, or a limit child of index at least one. -/
inductive Step : Roots → Roots → Prop
  | move {t u : Roots} : Term.Move [] none t u → Step t u
  | lim {t : Roots} {f : ℕ → Roots} (m : ℕ) : Term.Lim t f → Step t (f (m+1))

theorem Step.ok {t u : Roots} (h : Step t u) (ht : t.Ok Top 0) : u.Ok Top 0 := by
  cases h with
  | move hm => exact hm.ok DeepRequests.Ctx.root ht
  | lim m hl => exact hl.ok ht (m+1)

theorem rank_desc {t u : Roots} (h : Relation.ReflTransGen Step t u) (ht : t.Ok Top 0)
    {α : O} (hr : HasRankRaw t.rows α) : u.Ok Top 0 ∧ ∃ β ≤ α, HasRankRaw u.rows β := by
  induction h with
  | refl => exact ⟨ht,α,le_rfl,hr⟩
  | tail _ hs ih =>
    obtain ⟨hok,β,hβ,hrb⟩ := ih
    refine ⟨hs.ok hok,?_⟩
    cases hs with
    | move hm => exact ⟨β,hβ,rank_move hm hok hrb⟩
    | lim m hl =>
      obtain ⟨γ,hγ,hrg⟩ := rank_lim hl hrb m
      exact ⟨γ,hγ.trans hβ,hrg⟩

/-- Every descendant of `block` has `ev` value at most gain 2. -/
theorem ev_desc_le {u : Roots} (h : Relation.ReflTransGen Step DeepRequests.Block.blockRoot u) :
    (ev u []).val 0 ≤ BOCutSeries.gain 2 := by
  obtain ⟨hok,β,hβ,hr⟩ := rank_desc h DeepRequests.Block.blockRoot_ok
    DeepRequests.Block.blockRoot_rank
  exact (ev_le_rank u hok hr).trans hβ

/-! ### The nested copy head overshoots -/

theorem OM_zero' : kfop 0 = S := by rw [kfop_eq]; exact OM_zero

/-- **Overshoot.** With an increment at least the point, the nested copy head is strictly
above `block`'s value. -/
theorem ev_nested_gt (k : Items) (hk : ∀ y, y ≤ incr k [] y) :
    (ev DeepRequests.Block.blockRoot []).val 0 <
      (ev (wrap (.copy (.copy .nil k) k)) []).val 0 := by
  rw [ev_blockRoot,wrap_val,Val.act_zero _ rfl]
  apply tower_strict
  have hD : Raises Delta := raises_B 0
  have hg := kfop_good
  set X : Transformer := (ev (Term.copy .nil k : Body) []).stem with hXdef
  have Xe : ∀ h s, X h s = deepStem (incr k [] s) Delta 0 h s := fun _ _ => rfl
  have hX : Raises X := exps (Term.copy .nil k : Body) []
  have hXg : Exp (X kfop) := fun x => (hg.1 x).trans (hX kfop hg.1 x)
  -- the value of the nested head applies `X` twice
  have top : (ev (Term.copy (.copy .nil k) k : Body) []).stem kfop 0 =
      deepStem (incr k [] 0) X 0 kfop 0 := rfl
  rw [top]
  have c1 : X (X kfop) 0 ≤ deepStem (incr k [] 0) X 0 kfop 0 :=
    twice_le _ hX 0 hg.1 0
  have c2 : X kfop (X kfop 0) ≤ X (X kfop) 0 := by
    have d := Delta_twice hXg 0
    have e : Delta (X kfop) 0 ≤ X (X kfop) 0 := by
      rw [Xe]
      have h0 := stem_mono hD 0 hXg 0 (incr k [] 0) zero_le
      rw [deepStem_zero] at h0
      refine le_trans ?_ h0
      change Delta (X kfop) 0 ≤ it Delta (ω^(0+ω^(0:O))) (X kfop) 0
      have h1 := (it_strict hD hXg 0).monotone
        (Order.one_le_iff_pos.2 (opow_pos (0+ω^(0:O)) omega0_pos))
      rwa [iter_one] at h1
    exact d.trans e
  set y := X kfop 0 with hy
  have Sy : S < y := by
    rw [hy,Xe,← OM_zero']
    exact deepStem_raises _ hD 0 kfop hg.1 0
  have c3 : deepStem S Delta 0 kfop y < X kfop y := by
    rw [Xe]; exact stem_strict hD 0 hg.1 y (Sy.trans_le (hk y))
  have c4 : deepStem S Delta 0 kfop 0 ≤ deepStem S Delta 0 kfop y :=
    (deepStem_good S Delta_good hD 0 kfop hg).2 zero_le
  rw [kfop_eq] at c4 c3 c2 c1 ⊢
  exact (c4.trans_lt c3).trans_le (c2.trans c1)

/-- **Strictness from one descendant.** -/
theorem gain_two_gt_of_desc (k : Items) (hk : ∀ y, y ≤ incr k [] y)
    (h : Relation.ReflTransGen Step DeepRequests.Block.blockRoot (wrap (.copy (.copy .nil k) k))) :
    D S F0 0 < BOCutSeries.gain 2 := by
  rw [← ev_blockRoot_D]
  exact (ev_nested_gt k hk).trans_le (ev_desc_le h)

/-- A request of the point's own frame has increment at least the point. -/
theorem incr_req (i j : Items) (y : O) : y ≤ incr (.req 0 i j) [] y := by
  change y ≤ ((ev i [y]).val y + ω^((ev j [y]).val (look [y] 0))) - y
  have hi := exps i [y] y
  have hj : y ≤ (ev j [y]).val y := exps j [y] y
  have l0 : look [y] 0 = y := rfl
  rw [l0,← Ordinal.add_sub_cancel_of_le hi,add_assoc,Ordinal.add_sub_cancel]
  exact (hj.trans (right_le_opow _ one_lt_omega0)).trans le_add_self

end LogicUnity.CrossRepo.Gain2CalibrationStrict

#print axioms LogicUnity.CrossRepo.Gain2CalibrationStrict.gain_two_ge_D
#print axioms LogicUnity.CrossRepo.Gain2CalibrationStrict.rank_desc
#print axioms LogicUnity.CrossRepo.Gain2CalibrationStrict.ev_nested_gt
#print axioms LogicUnity.CrossRepo.Gain2CalibrationStrict.gain_two_gt_of_desc
#print axioms LogicUnity.CrossRepo.Gain2CalibrationStrict.incr_req
