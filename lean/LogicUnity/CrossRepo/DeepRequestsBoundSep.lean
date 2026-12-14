import LogicUnity.CrossRepo.DeepRequestsBoundMono
import LogicUnity.CrossRepo.DeepRequestsBoundRank
import LogicUnity.CrossRepo.DeepRequestsValue
import LogicUnity.CrossRepo.DeepForestPointer
import LogicUnity.CrossRepo.DeepRequestsBoundMove
import LogicUnity.CrossRepo.DeepRequestsBoundLaw

/-! The A-R994 valuation `ev` is not lawful: a strict separation at a copy-leaf limit,
and the value of `block` (note `I1-GAIN2-BOUND-draft.md`).

* `sep_body`: for every monotone expansive `g`, with the point-dependent increment
  `x ↦ ω^x` of the list `unit nil nil` under a copy head,
  `deepStem 2 Delta 0 g 0 < pchain (ω^·) Delta 0 1 g 0`. The right side is the stem of
  the second child of `copy nil (node (unit nil nil) nil)`; the left is the stem of that
  term itself under `ev`.
* `ev_not_lawful`: on the root term `t0` (that copy head inside a marker over `kf`, in a
  unit under two root nodes) the second child has a strictly larger `ev` value than
  `t0`. So `fun t => (ev t []).val 0` violates `Lawful.lim`; `Block.gain_two` cannot be
  instantiated with it.
* `ev_blockRoot`: `ev` gives `block` the value `ω^ω^(deepStem S Delta 0 OM 0)`, with
  `S` the small Veblen ordinal and `OM` the operator of the pair (A-R994's formula).
* `long_lt_ev_blockRoot`: that value is strictly above `longMinimum 1`.
* `gain_two_ge_ev`: if `ev` is sub-lawful on a class containing `block`, then
  `ev blockRoot ≤ gain 2`.
* `gain_two_ge_of_lim`: with the move law (`DeepRequestsBoundMove`) and the empty and
  leaf laws proved, the only missing hypothesis is the limit inequality
  `ev t ≤ ⨆ ev (f (m+1))` on scoped root limits.
* `ev_not_supLawful`: the reverse inequality fails at `t0`, so `ev` is no upper bound.
* `sep_mark`, `ev_not_lawful'`: a second separation, at a marker leaf whose body requests
  the unit's own frame (Gemini memo of 2026-12-14, claim 1, in a form that types).
* `formula_lit`: `deepStem S Delta 0 OM 0 = lit S OM 0` (memo claim 3, first step). -/
namespace LogicUnity.CrossRepo.DeepRequestsBound

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer Approaches iter_zero iter_one iter_succ)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Lawful Top SubLawful)
open LogicUnity.CrossRepo DepthLimits DeepCalibration DeepPairs DeepPairsExact DeepForestPointer
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts

/-! ### Two elementary lower bounds for copy-head stems -/

theorem two_le_omega_opow {v s : O} : (2 : O) ≤ ω^(v+ω^s) := by
  have one : (1 : O) ≤ v+ω^s :=
    (Order.one_le_iff_pos.2 (opow_pos s omega0_pos)).trans le_add_self
  have two : (2 : O) ≤ ω := (show (2 : O) < ω by exact_mod_cast natCast_lt_omega0 2).le
  exact two.trans ((opow_one (ω:O)).symm.le.trans (opow_le_opow_right omega0_pos one))

/-- A copy-head stem applies its base transformer at least twice. -/
theorem twice_le (a : O) {S : Transformer} (hS : Raises S) (v : O) {g : Op} (hg : Exp g)
    (s : O) : S (S g) s ≤ deepStem a S v g s := by
  have h0 : deepStem 0 S v g s ≤ deepStem a S v g s := stem_mono hS v hg s a zero_le
  rw [deepStem_zero] at h0
  refine le_trans ?_ h0
  change S (S g) s ≤ it S (ω^(v+ω^s)) g s
  have it2 : it S 2 g = S (S g) := by
    rw [show (2 : O) = 1+1 by norm_num,iter_succ,iter_one]
  rw [← it2]
  exact (it_strict hS hg s).monotone two_le_omega_opow

/-- The marker applies its operator at least twice. -/
theorem Delta_twice {h : Op} (hh : Exp h) (s : O) : h (h s) ≤ Delta h s := by
  change h (h s) ≤ Hier h (ω^s) s
  have one : Hier h 1 s ≤ Hier h (ω^s) s :=
    Hier_idx_mono hh s (Order.one_le_iff_pos.2 (opow_pos s omega0_pos))
  refine le_trans ?_ one
  rw [Hier_one]
  exact Ordinal.le_iSup (fun n : ℕ => h^[n] s) 2

/-! ### The separation at the level of stems -/

/-- **Separation.** The second child of the copy-leaf instance exceeds the parent. -/
theorem sep_body {g : Op} (hg : Good g) :
    deepStem 2 Delta 0 g 0 < pchain (fun x => ω^x) Delta (fun _ => 0) 1 g 0 := by
  set A : O → O := fun x => ω^x with hA
  set X : Transformer := pStem A Delta (fun _ => 0) with hXdef
  have hD : Raises Delta := raises_B 0
  have hX : Raises X := pStem_raises A hD _
  have hXg : Exp (X g) := fun x => (hg.1 x).trans (hX g hg.1 x)
  -- the child is `deepStem 1 X 0 g 0`, which applies `X` twice
  have c1 : X (X g) 0 ≤ pchain A Delta (fun _ => 0) 1 g 0 := by
    rw [pchain_succ,pchain_zero]
    exact twice_le (A 0) hX 0 hg.1 0
  -- `X h 0` applies the marker, which applies `h` twice
  have c2 : X g (X g 0) ≤ X (X g) 0 := by
    have d := Delta_twice hXg 0
    have e : Delta (X g) 0 ≤ X (X g) 0 := by
      change Delta (X g) 0 ≤ deepStem (A 0) Delta 0 (X g) 0
      have h0 := stem_mono hD 0 hXg 0 (A 0) zero_le
      rw [deepStem_zero] at h0
      refine le_trans ?_ h0
      change Delta (X g) 0 ≤ it Delta (ω^(0+ω^(0:O))) (X g) 0
      have h1 := (it_strict hD hXg 0).monotone
        (Order.one_le_iff_pos.2 (opow_pos (0+ω^(0:O)) omega0_pos))
      rwa [iter_one] at h1
    exact d.trans e
  -- at the inner point `t = X g 0 > 0` the increment is `ω^t > 2`
  set t := X g 0 with ht
  have tpos : 0 < t := zero_le.trans_lt ((hg.1 0).trans (hX g hg.1 0))
  have two : (2 : O) < A t := by
    have h2 : (2 : O) < ω := by exact_mod_cast natCast_lt_omega0 2
    exact h2.trans_le (left_le_opow ω tpos)
  have c3 : deepStem 2 Delta 0 g t < X g t :=
    stem_strict hD 0 hg.1 t two
  have c4 : deepStem 2 Delta 0 g 0 ≤ deepStem 2 Delta 0 g t :=
    (deepStem_good 2 Delta_good hD 0 g hg).2 zero_le
  exact (c4.trans_lt c3).trans_le (c2.trans c1)

/-! ### The root instance -/

/-- A body inside a marker over the pair, in a unit under two root nodes. -/
def wrap (b : Body) : Roots := .node .nil (.node .nil (.unit .nil (.mark .kf b)))

/-- The copy-leaf instance `copy nil (node (unit nil nil) nil)`. -/
def inst : Body := .copy .nil (.node (.unit .nil .nil) .nil)

def t0 : Roots := wrap inst

/-- The literal children of `t0`: the head repeated `2^m` times over `unit nil nil`. -/
def kid (m : ℕ) : Roots := wrap (Term.rep (fun x => .copy x (.unit .nil .nil)) (2^m) .nil)

theorem t0_lim : Term.Lim t0 kid :=
  .node (.node (.unit (.mark (.copyLeaf .nil (.unit .nil .nil)))))

theorem t0_ok : t0.Ok Top 0 := by simp [t0,wrap,inst,Term.Ok]

/-- The operator of the pair under `ev`. -/
noncomputable def kfop : Op := fun x => deepStem (ω^x) Delta 0 (action 0) x

theorem kfop_good : Good kfop := by
  refine ⟨fun x => om_lt x,fun x y hxy => ?_⟩
  change deepStem (ω^x) Delta 0 (action 0) x ≤ deepStem (ω^y) Delta 0 (action 0) y
  exact (stem_mono (raises_B 0) 0 (calibrates 0).expansive x (ω^y)
    (opow_le_opow_right omega0_pos hxy)).trans
    ((deepStem_good _ Delta_good (raises_B 0) 0 _ action_good).2 hxy)

theorem kfop_eq : kfop = OM := by
  funext x
  have lim : IsSuccLimit ((ω:O)^(ω^x)) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  change deepStem (ω^x) Delta 0 (action 0) x = _
  rw [deepStem_limit_depth (calibrates 0) lim]
  rfl

theorem wrap_val (b : Body) : (ev (wrap b) []).val 0 = ω^ω^((ev b []).act kfop 0) := by
  change 0 + ω^(0 + ω^((ev b []).act kfop 0)) = _
  simp only [zero_add]

theorem incr_unit : incr (.unit .nil .nil) [] = fun x => ω^x := by
  funext x
  change (x + ω^x) - x = ω^x
  exact Ordinal.add_sub_cancel x _

theorem t0_val : (ev t0 []).val 0 = ω^ω^(deepStem 2 Delta 0 kfop 0) := by
  rw [t0,wrap_val,Val.act_zero _ rfl]
  change ω^ω^(deepStem (incr (.node (.unit .nil .nil) .nil) [] 0) Delta 0 kfop 0) = _
  rw [incr_leaf,incr_unit]
  simp only [opow_zero,one_add_one_eq_two]

theorem kid_val (m : ℕ) : (ev (kid m) []).val 0 =
    ω^ω^(pchain (fun x => ω^x) Delta (fun _ => 0) (2^m-1) kfop 0) := by
  obtain ⟨n,hn⟩ : ∃ n, 2^m = n+1 := ⟨2^m-1,by have := Nat.one_le_two_pow (n:=m); omega⟩
  have hn' : 2^m-1 = n := by omega
  rw [kid,wrap_val,hn',hn,Val.act_zero _ (rep_copy .nil (.unit .nil .nil) [] n).1,
    (rep_copy .nil (.unit .nil .nil) [] n).2,incr_unit]
  rfl

theorem tower_strict : StrictMono (fun x : O => ω^ω^x) :=
  ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono

/-- **The second literal child of `t0` has a strictly larger `ev` value than `t0`.** -/
theorem kid_one_gt : (ev t0 []).val 0 < (ev (kid 1) []).val 0 := by
  rw [t0_val,kid_val]
  exact tower_strict (sep_body kfop_good)

/-- **The A-R994 valuation is not lawful.** -/
theorem ev_not_lawful : ¬ Lawful (fun t : Roots => (ev t []).val 0) := fun hV =>
  lt_asymm kid_one_gt ((hV.lim t0 kid t0_lim t0_ok).1 1)

/-- At `t0` the A-R994 limit inequality holds, strictly (the children overshoot). -/
theorem t0_sub : (ev t0 []).val 0 < ⨆ m : ℕ, (ev (kid (m+1)) []).val 0 :=
  kid_one_gt.trans_le (Ordinal.le_iSup (fun m : ℕ => (ev (kid (m+1)) []).val 0) 0)

/-- If `ev` is sub-lawful on a class containing `t0`, the A-R994 value of `t0` is strictly
below its rank: the formula is not exact there. -/
theorem t0_rank_gt {P : Roots → Prop} (hV : SubLawful P (fun t => (ev t []).val 0))
    (hP : P t0) {α : O} (h : HasRankRaw t0.rows α) : (ev t0 []).val 0 < α := by
  have hb : DeepRequests.Cursor.root.Bounded := by
    refine ⟨?_,by simp [DeepRequests.Cursor.root]⟩
    simp [LogicUnity.Lanes.AstraA3.Regs.All,DeepRequests.Cursor.root,
      LogicUnity.Lanes.AstraA3.emptyRegs,DeepRequests.Cursor.start,DeepRequests.Cursor.front,base]
  obtain ⟨hk,hE⟩ := t0_lim.raw DeepRequests.Cursor.root hb
  rw [DeepRequests.Block.rows_eq] at h
  cases h with
  | zero h' => rw [hk] at h'; cases h'
  | del h' _ => rw [hk] at h'; cases h'
  | succ h' _ => rw [hk] at h'; cases h'
  | trans h' _ _ => rw [hk] at h'; cases h'
  | lim F q _ hq hr =>
    have q0 : q 0 = (kid 1).rows := by
      have e := hq 0
      rw [hE 1,← DeepRequests.Block.rows_eq] at e
      exact (Option.some.inj e).symm
    have r0 := hr 0
    rw [q0] at r0
    have lower := (kid 1).rank_ge hV (t0_lim.ok t0_ok 1) (hV.lim_mem t0 kid hP t0_lim t0_ok 1) r0
    exact kid_one_gt.trans_le (lower.trans (Ordinal.le_iSup F 0))

/-! ### The value of `block` under `ev` -/

theorem blockRoot_eq : DeepRequests.Block.blockRoot = wrap (.copy .nil DeepRequests.Checks.K') := rfl

theorem incr_K' : incr DeepRequests.Checks.K' [] 0 = smallVeblenOrdinal := by
  have e0 : incr DeepRequests.Checks.K' [] 0 =
      (ev (Term.copy .nil (.node .nil .nil) : Body) [0]).act (action 0) 0 - 0 := rfl
  rw [e0,Val.act_zero _ rfl]
  change deepStem (incr (.node .nil .nil) [0] 0) Delta 0 (action 0) 0 - 0 = _
  have e1 : incr (.node .nil .nil) [0] 0 = 1 := by
    change (0 + ω^(0:O)) - 0 = 1
    simp
  have lim1 : IsSuccLimit ((ω:O)^(1:O)) := by rw [opow_one]; exact isSuccLimit_omega0
  rw [e1,Ordinal.sub_zero,deepStem_limit_depth (calibrates 0) lim1,opow_one,supE_omega (calibrates 0)]
  exact ForeignItemValue.supB_zero

/-- **A-R994's formula is the `ev` value of `block`.** -/
theorem ev_blockRoot : (ev DeepRequests.Block.blockRoot []).val 0 =
    ω^ω^(deepStem smallVeblenOrdinal Delta 0 OM 0) := by
  rw [blockRoot_eq,wrap_val,Val.act_zero _ rfl,← kfop_eq]
  change ω^ω^(deepStem (incr DeepRequests.Checks.K' [] 0) Delta 0 kfop 0) = _
  rw [incr_K']

/-- `longMinimum 1` is the marker over the pair's operator at 0. -/
theorem Delta_OM_zero : Delta OM 0 = longMinimum 1 := by
  have big : (⨆ n : ℕ,OM^[n] 0) = longMinimum 1 := by
    simp only [OM_iterate]
    apply le_antisymm (Ordinal.iSup_le fun n => (v_lt_long n).le)
    have cl := closed_of_dominates (g:=OM) (fun _ => le_rfl)
    simp only [OM_iterate] at cl
    exact longMinimum_one_depths.2 cl
  change Hier OM (ω^(0:O)) 0 = _
  rw [opow_zero,Hier_one,big]

/-- **`longMinimum 1` is strictly below A-R994's value of `block`.** -/
theorem long_lt_ev_blockRoot : longMinimum 1 < (ev DeepRequests.Block.blockRoot []).val 0 := by
  rw [ev_blockRoot,← Delta_OM_zero]
  have hD : Raises Delta := raises_B 0
  have lt : Delta OM 0 < deepStem smallVeblenOrdinal Delta 0 OM 0 := by
    have h0 := stem_mono hD 0 lt_OM 0 smallVeblenOrdinal zero_le
    rw [deepStem_zero] at h0
    refine lt_of_lt_of_le ?_ h0
    change Delta OM 0 < it Delta (ω^(0+ω^(0:O))) OM 0
    have h1 := it_strict hD lt_OM 0 (lt_of_lt_of_le one_lt_two (two_le_omega_opow (v := 0) (s := 0)))
    dsimp only at h1; rwa [iter_one] at h1
  have tower : ∀ x : O, x ≤ ω^ω^x := fun x =>
    (right_le_opow _ one_lt_omega0).trans
      ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))
  exact lt.trans_le (tower _)

/-- **Conditional lower bound.** If `ev` is sub-lawful on a class containing `block`, then
A-R994's formula is a lower bound for gain 2. -/
theorem gain_two_ge_ev {P : Roots → Prop} (hV : SubLawful P (fun t => (ev t []).val 0))
    (hP : P DeepRequests.Block.blockRoot) :
    ω^ω^(deepStem smallVeblenOrdinal Delta 0 OM 0) ≤ BOCutSeries.gain 2 :=
  ev_blockRoot.symm.le.trans (DeepRequests.Block.ge_of_subLawful hV hP)

/-! ### Reduction of the lower bound to the limit inequality -/

/-- With the move law (`ev_move_root`) and the empty and leaf laws proved, `ev` is
sub-lawful on all scoped root terms as soon as its limit law holds as an inequality. -/
theorem ev_subLawful_of_lim (hlim : ∀ (t : Roots) (f : ℕ → Roots), t.Ok Top 0 → Term.Lim t f →
    (ev t []).val 0 ≤ ⨆ m : ℕ, (ev (f (m+1)) []).val 0) :
    SubLawful (fun t => t.Ok Top 0) (fun t => (ev t []).val 0) where
  move_mem _ _ ht h _ := h.ok DeepRequests.Ctx.root ht
  lim_mem _ _ ht h _ m := h.ok ht m
  leaf_mem _ h := h.1
  nil := rfl
  leaf i _ _ := (ev_leaf i).le
  move _ _ _ h ht := (ev_move_root h ht).le
  lim t f _ h ht := hlim t f ht h

/-- **Gain 2 is at least A-R994's formula, given only the limit inequality for `ev`.** -/
theorem gain_two_ge_of_lim (hlim : ∀ (t : Roots) (f : ℕ → Roots), t.Ok Top 0 → Term.Lim t f →
    (ev t []).val 0 ≤ ⨆ m : ℕ, (ev (f (m+1)) []).val 0) :
    ω^ω^(deepStem smallVeblenOrdinal Delta 0 OM 0) ≤ BOCutSeries.gain 2 :=
  gain_two_ge_ev (ev_subLawful_of_lim hlim) DeepRequests.Block.blockRoot_ok

/-- `ev` is not sup-lawful on any class containing `t0`: there the children overshoot. -/
theorem ev_not_supLawful {P : Roots → Prop} (hP : P t0) :
    ¬ DeepRequests.SupLawful P (fun t => (ev t []).val 0) := fun hV =>
  (not_le.2 t0_sub) (hV.lim t0 kid hP t0_lim t0_ok)

/-! ### A second separation, at a marker leaf (Gemini memo 2026-12-14, claim 1)

A body `req 0 nil nil` under a marker reads the unit's own frame, so its count `ω^s`
depends on the point. The memo's term, with a second root node so that it types. -/

def bq : Body := .req 0 .nil .nil

def T2 : Roots := .node .nil (.node .nil (.unit (.node .nil .nil) (.mark .nil (.node bq .nil))))

def kid2 (m : ℕ) : Roots :=
  .node .nil (.node .nil (.unit (.node .nil .nil) (Term.rep (fun j => .mark j bq) (2^m) .nil)))

theorem T2_lim : Term.Lim T2 kid2 := .node (.node (.unit (.markLeaf .nil bq)))

theorem T2_ok : T2.Ok Top 0 := by simp [T2,bq,Term.Ok]

theorem bq_val (s : O) : (ev bq []).val s = ω^s := by
  change 0 + ω^(look [s] 0) = _
  simp [look]

theorem wrap1_val (i : Items) (l : Forest) :
    (ev (.node .nil (.node .nil (.unit i l)) : Roots) []).val 0 = ω^ω^((ev l []).op ((ev i []).val 0)) := by
  change 0 + ω^(0 + ω^((ev l []).op ((ev i []).val 0))) = _
  simp only [zero_add]

theorem one_val : (ev (.node .nil .nil : Items) []).val 0 = 1 := by
  change 0 + ω^(0:O) = 1
  simp

theorem T2_val : (ev T2 []).val 0 = ω^ω^(it Delta (ω^(ω+1)) (action 0) 1) := by
  rw [T2,wrap1_val,one_val]
  have e : (ev (.node bq .nil : Body) []).val 1 = ω + 1 := by
    change (ev bq []).val 1 + ω^(0:O) = _
    rw [bq_val,opow_zero,opow_one]
  change ω^ω^(it Delta (ω^((ev (.node bq .nil : Body) []).val 1)) (action 0) 1) = _
  rw [e]

theorem kid2_val : (ev (kid2 1) []).val 0 =
    ω^ω^(it Delta (ω^ω) (fun t => it Delta (ω^(ω^t)) (action 0) t) 1) := by
  rw [kid2,wrap1_val,one_val]
  change ω^ω^(it Delta (ω^((ev bq []).val 1))
    (fun t => it Delta (ω^((ev bq []).val t)) (action 0) t) 1) = _
  simp only [bq_val,opow_one]

/-- **Memo claim 1, checked.** The marker-leaf child exceeds the parent. -/
theorem sep_mark : it Delta (ω^(ω+1)) (action 0) 1 <
    it Delta (ω^ω) (fun t => it Delta (ω^(ω^t)) (action 0) t) 1 := by
  have hD : Raises Delta := raises_B 0
  have ha := action_good
  set h : Op := fun t => it Delta (ω^(ω^t)) (action 0) t with hh
  have hexp : Exp h := fun t => it_exp hD ha.1 (ω^(ω^t)) t
  have c1 : h (h 1) ≤ it Delta (ω^ω) h 1 := by
    have d := Delta_twice hexp 1
    have m := (it_strict hD hexp 1).monotone
      (Order.one_le_iff_pos.2 (opow_pos (ω:O) omega0_pos))
    rw [iter_one] at m
    exact d.trans m
  set t := h 1 with ht
  have t1 : (1 : O) < t := hexp 1
  have small : (ω:O) + 1 < ω^t := by
    have two : (2 : O) ≤ t := by
      have := Order.add_one_le_of_lt t1
      rwa [one_add_one_eq_two] at this
    have w2 : (ω:O) < ω^(2:O) := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 (one_lt_two : (1:O) < 2)
      rwa [opow_one] at this
    have one2 : (1:O) < ω^(2:O) := one_lt_omega0.trans w2
    exact ((isPrincipal_add_omega0_opow 2) w2 one2).trans_le
      (opow_le_opow_right omega0_pos two)
  have c2 : it Delta (ω^(ω+1)) (action 0) 1 < it Delta (ω^(ω^t)) (action 0) 1 :=
    it_strict hD ha.1 1 ((opow_lt_opow_iff_right one_lt_omega0).2 small)
  have c3 : it Delta (ω^(ω^t)) (action 0) 1 ≤ h t :=
    (it_good Delta_good hD ha _).2 t1.le
  exact (c2.trans_le c3).trans_le c1

theorem T2_kid_gt : (ev T2 []).val 0 < (ev (kid2 1) []).val 0 := by
  rw [T2_val,kid2_val]
  exact tower_strict sep_mark

/-- The A-R994 valuation also fails the limit law at `T2`. -/
theorem ev_not_lawful' : ¬ Lawful (fun t : Roots => (ev t []).val 0) := fun hV =>
  lt_asymm T2_kid_gt ((hV.lim T2 kid2 T2_lim T2_ok).1 1)

/-! ### Memo claim 3, the first step -/

/-- A-R994's exponent is the literal depth `S` of the pair's operator. -/
theorem formula_lit : deepStem smallVeblenOrdinal Delta 0 OM 0 = lit smallVeblenOrdinal OM 0 := by
  have h := deepStem_lit smallVeblenOrdinal 0 (g := OM) lt_OM
  rw [lit_zero,zero_add,DeepSecondValue.svo_eps] at h
  rw [h]

end LogicUnity.CrossRepo.DeepRequestsBound

#print axioms LogicUnity.CrossRepo.DeepRequestsBound.sep_body
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_not_lawful
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.t0_rank_gt
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_blockRoot
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.long_lt_ev_blockRoot
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.gain_two_ge_ev
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.gain_two_ge_of_lim
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_not_supLawful
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.sep_mark
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_not_lawful'
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.formula_lit
